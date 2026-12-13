#!/usr/bin/env sage
"""Solve and certify the original m4 problem over exact number fields.

Run from this file's directory with ``sage solve-m4.sage``, or load
this file in Sage and call ``solve_m4()``. For verification only, use
``solve_m4(verify_path='m4_solutions.json')`` with the supplied solution in
the same directory. By default, a new solve writes only its nonzero
relation coefficients and two single-sum coefficients to m4_solutions.json.
Existing solutions are preserved; different solutions are appended to a
JSON list, with the original solution first.
Set ``output_path=None`` to solve without writing a file.
Keyword arguments also work when a Sage launcher consumes script flags.

To reconstruct the original coefficient table from the differential
equation in Section 3.4 of note_new.tex, load this file and call
``derive_target_coefficients()``. The command ``sage solve-m4.sage
--derive-target`` runs only this reconstruction and prints its result.
It solves for orbit averages on E[6], retaining mathcal L_2 and mathcal L_3
in the full source equation, verifies the graph completion, and checks
the table below without reading any
saved solution. The usual CM reduction uses the verified table in its
fixed order so existing solution indices remain reproducible.

Use ``solve_m4(minimal=True)`` for the minimum-support search in note.tex.
Launchers that forward script arguments also accept ``--minimal``.
This search has no coefficient
bound and, by default, no search limit. A finite ``time_limit`` or
``max_nodes`` returns the best verified solution so far and reports whether
minimality was proved. ``solution_index=1`` verifies the second saved
solution, and index 0 denotes the preserved original.

Use ``solve_m4(over_K=True)`` to count original substitutions with
coefficients in K=QQ(beta), instead of counting their projected rows
separately. Each contribution is Pi((a+b*beta)*I), where Pi=Re Av_U.
The two rational coordinates a and b are unrestricted and cost one
identity together. ``minimal=True, over_K=True`` additionally runs exact
branch-and-bound for this grouped objective. Saved K solutions list their
original sources and coefficients [a,b], meaning a+b*beta. Verification
recognizes both formats automatically. Scalar identities already used
to form the coordinate quotient are not included in either support count.

Reading order
    derive_target_coefficients
                           recover C_{x,y} by matching the raising derivative
    configure_catalog       complete multipliers on the 48-point group A
    SingleQuotient          scalar parity and sum identities
    rational_packet        full four-line kernels modulo local reflection
    build_system           projected rational equation c*R + d*S = P
    rank_certificate       exact ranks and uniqueness of the single sums
    minimum_support        fewest nonzero coefficients among the rows of R
    KIdentitySystem        original substitutions with one coefficient in K
    improve_K_support      search for fewer original substitutions
    reconstruct_certificate, theta_and_normalization
                           exact formal proof and final L-value

The file is self-contained. It uses the original target table below and
generates every admissible point substitution, including singular limits.
It does not use divisor tables or numerical graph values. A saved solution
may initialize the support search only after an exact equation check.
Completeness and minimum support concern this fixed finite collection of
rows, not arbitrary torsion groups, row combinations or graph types. The
companion solve_m4_l1.sage uses different sparsity objectives, and
solve-m4.tex explains the mathematics.

Character summation, reflection, finite parts, even-lattice transfer and
harmonic theta modularity are analytic inputs. Assertions certify the
rational kernels, omitted lines, singular cancellation, scalar lifts,
every original formal column and the theta identity through its Sturm
bound. The final Mellin parameter is 4.

The companion search uses the same identity-building functions. Generator,
label and substitution order are deliberate so solutions remain reproducible.
The verifier also accepts the older full certificates with schema 1.
"""

import argparse
import builtins
from collections import Counter, defaultdict
from copy import copy
from functools import lru_cache
import hashlib
import itertools
import json
from math import isqrt
from pathlib import Path
import sys
import time

from sage.all import (
    QQ,
    ZZ,
    GF,
    NumberField,
    PolynomialRing,
    PowerSeriesRing,
    matrix,
    vector,
    prod,
    Gamma0,
    kronecker_symbol,
)
from sage.version import version as sage_version

if not __debug__:
    raise RuntimeError("Assertions must be enabled for exact certification.")


# ---------------------------------------------------------------------------
# 1. Field, elliptic parameters and complete multiplier catalogue
# ---------------------------------------------------------------------------


R0 = PolynomialRing(QQ, "z")
z = R0.gen()
K = NumberField(z**2 - z + 4, "beta")
beta = K.gen()

# (i,j) represents i*rho/24 + (i+2*j)/24 modulo Z + Z*(1+rho)/2.
ZERO = (0, 0)
A = tuple((i, j) for i in (0, 3, 6, 9) for j in range(12))
ASET = frozenset(A)
S = (6, 6)  # rho/4 + 3/4
ELL = (0, 6)  # 1/2
T = (0, 2)  # 1/6
# Historical API name. These permute A and are not elliptic-curve units.
UNITS = (K(1), K(5), 3 + 2 * beta, 5 * (3 + 2 * beta))
MULTIPLIERS = ()  # Computed exhaustively by configure_catalog().
SCALAR_WEIGHTS = ((3, 1), (1, 1), (2, 1), (4, 2))
LOG_TAGS = ("L2", "L3")
MIXED_PRODUCT_TAGS = ("A",) + LOG_TAGS
DEFAULT_CERTIFICATE = "m4_solutions.json"


def progress(message):
    print(message, flush=True)


def conjugate(c):
    c = K(c)
    return c[0] + c[1] * (1 - beta)


def norm(c):
    return ZZ(K(c) * conjugate(c))


def point(i, j):
    return (int(i % 12), int(j % 12))


def addpoint(x, y):
    return point(x[0] + y[0], x[1] + y[1])


def negpoint(x):
    return point(-x[0], -x[1])


def subpoint(x, y):
    return addpoint(x, negpoint(y))


@lru_cache(maxsize=None)
def multiply(c, x):
    c = K(c)
    a, b = ZZ(c[0]), ZZ(c[1])
    i, j = x
    return point(a * i + b * (8 * i + 15 * j), a * j + b * (-4 * i - 7 * j))


def conjugate_point(x):
    i, j = x
    return point(-i, i + j)


@lru_cache(maxsize=None)
def kernel(c):
    answer = tuple(x for x in A if multiply(c, x) == ZERO)
    # Equality with the degree proves these are the FULL torus kernel.
    assert len(answer) == norm(c), ("incomplete kernel", c, answer)
    return answer


@lru_cache(maxsize=None)
def preimages(c, x):
    answer = tuple(y for y in A if multiply(c, y) == x)
    # Never silently replace a full inverse image by its intersection with A.
    assert len(answer) == norm(c), ("inverse images leave A", c, x)
    return answer


def verify_point_coordinates():
    """Check the integer-index formulas against multiplication in K."""
    rho = (2 * beta - 1) / 15

    def complex_point(x):
        i, j = x
        return QQ(i) / 24 * rho + QQ(i + 2 * j) / 24

    def indices(c):
        c = K(c)
        return point(ZZ(180 * c[1]), ZZ(12 * c[0] - 84 * c[1]))

    assert rho**2 == -QQ(1) / 15
    assert indices(K(1)) == ZERO and indices((1 + rho) / 2) == ZERO
    assert complex_point(S) == rho / 4 + QQ(3) / 4
    assert complex_point(ELL) == QQ(1) / 2 and complex_point(T) == QQ(1) / 6
    for x in A:
        assert indices(complex_point(x)) == x
        assert conjugate_point(x) == indices(conjugate(complex_point(x)))
        for lam in MULTIPLIERS + UNITS:
            assert multiply(lam, x) == indices(lam * complex_point(x))


def configure_catalog():
    """An exhaustive bound follows from #ker(lambda)=N(lambda)<=#A.

    N(a+b*beta)=(a+b/2)^2+15*b^2/4. Thus the integer rectangle
    enumerated here contains EVERY possible full-kernel multiplier.
    No guessed list of small isogenies is used.
    """
    global MULTIPLIERS
    size = len(A)
    bound_b = isqrt((4 * size) // 15)
    bound_a = isqrt(size) + 1 + (bound_b + 1) // 2
    candidates = []
    for b in range(-bound_b, bound_b + 1):
        for a in range(-bound_a, bound_a + 1):
            lam = K(a + b * beta)
            degree = norm(lam)
            if 0 < degree <= size:
                ker = tuple(x for x in A if multiply(lam, x) == ZERO)
                if len(ker) == degree:
                    candidates.append(lam)
    MULTIPLIERS = tuple(sorted(candidates, key=lambda c: (norm(c), c[1], c[0])))
    alphas = tuple(c for c in MULTIPLIERS if c not in (0, 1) and 1 - c in MULTIPLIERS)
    assert all(conjugate(c) in MULTIPLIERS for c in MULTIPLIERS)
    verify_point_coordinates()
    for lam in MULTIPLIERS:
        kernel(lam)
    assert K(-1) in alphas and beta - 1 in alphas
    for u in UNITS:
        assert {multiply(u, x) for x in A} == ASET
    # The four averaging maps form a group on A modulo simultaneous sign.
    actions = {tuple(multiply(u, x) for x in A) for u in UNITS}
    actions |= {tuple(negpoint(multiply(u, x)) for x in A) for u in UNITS}
    for u, v in itertools.product(UNITS, repeat=2):
        assert tuple(multiply(u * v, x) for x in A) in actions
    progress(
        "Complete catalog on A: %s points, %s full-kernel multipliers, %s four-line parameters."
        % (len(A), len(MULTIPLIERS), len(alphas))
    )
    return alphas


# ---------------------------------------------------------------------------
# 2. Formal expressions and the target P
# ---------------------------------------------------------------------------


# Coefficients of orbit averages, reconstructed by derive_target_coefficients.
# A row (x,y,c) contributes c/|orbit(x,y)| to each distinct translated pair.
# Coordinates here denote (a*tau+b)/6 on E, before the even-lattice transfer.
N_COEFFICIENT_TABLE = (
    ((0, 0), (0, 1), 4),
    ((0, 1), (3, 4), -40),
    ((0, 0), (0, 2), 9),
    ((0, 1), (3, 5), -24),
    ((0, 0), (0, 3), 8),
    ((0, 2), (0, 0), 9),
    ((0, 0), (3, 1), -2),
    ((0, 2), (0, 1), 4),
    ((0, 1), (0, 0), 44),
    ((0, 2), (0, 2), 9),
    ((0, 1), (0, 1), -24),
    ((0, 2), (0, 3), 24),
    ((0, 1), (0, 2), -12),
    ((0, 2), (3, 1), 2),
    ((0, 1), (3, 0), -24),
    ((0, 3), (0, 0), 8),
    ((0, 1), (3, 2), 8),
    ((0, 3), (3, 0), -8),
    ((0, 1), (3, 3), 48),
    ((0, 3), (3, 1), -24),
)


def derive_target_coefficients():
    """Recover the Section 3.4 table by exact differential source matching.

    The raising derivative of v^2*widehat W(x,y), divided by v^2, is
      3*(C40(x-y)-C40(x))*C11(y) + 2*C30(x-y)*C21(y)
        + C20(x-y)*(C31(y)-C31(x)).
    Match its orbit averages to
      3*G40*(C11(3,1)+C11(3,3)-mathcal L_2),
    with mathcal L_n=-2*pi*log(n)/v for n=2,3. Here G40 has coefficients
    7,24,21,8 at (0,0),(3,1),(0,2),(3,3), in sixths coordinates.

    The C11 quotient retains mathcal L_2 and mathcal L_3 as formal
    generators in every distribution relation, including the singular
    cases. Its 13 coordinates give 444 product coordinates in the full
    source equation. The 169 nonzero orbit columns have rank 80, and
    exact elimination recovers the 20 stored orbit coefficients while
    matching all logarithmic terms.
    A separate check verifies that the completion cancels the raw
    graph's C51 terms.

    The stored table is used only for the final equality check. No CM
    identity generation, numerical graph evaluation or file write occurs.
    """
    points = list(itertools.product(range(6), repeat=2))
    zero = (0, 0)

    def add(x, y):
        return ((x[0] + y[0]) % 6, (x[1] + y[1]) % 6)

    def scale(n, x):
        return (n * x[0] % 6, n * x[1] % 6)

    def sub(x, y):
        return add(x, scale(-1, y))

    class LetterSpace:
        """Formal single sums of total weight k modulo scalar identities."""

        def __init__(self, k):
            self.k = k
            self.reps = [x for x in points if x <= scale(-1, x)
                         and (k % 2 == 0 or x != scale(-1, x))]
            self.index = {x: i for i, x in enumerate(self.reps)}
            relations = []
            for n in (2, 3):
                shifts = [(6 // n * i, 6 // n * j)
                          for i in range(n) for j in range(n)]
                for x in points:
                    row = sum((self.raw(add(x, t)) for t in shifts),
                              vector(QQ, len(self.reps)))
                    row -= QQ(n) ** (2 - k) * self.raw(scale(n, x))
                    relations.append(row)
            self.rows = matrix(QQ, relations).row_space().basis_matrix().echelon_form()
            self.pivots = self.rows.pivots()
            self.free = [j for j in range(len(self.reps)) if j not in self.pivots]
            self.dimension = len(self.free)
            self.values = {x: self.reduce(self.raw(x)) for x in points}

        def raw(self, x):
            out = vector(QQ, len(self.reps))
            nx = scale(-1, x)
            if self.k % 2 and x == nx:
                return out
            out[self.index[min(x, nx)]] = 1 if x <= nx or self.k % 2 == 0 else -1
            return out

        def reduce(self, value):
            value = vector(QQ, value)
            for pivot, row in zip(self.pivots, self.rows):
                value -= value[pivot] * row
            return vector(QQ, [value[j] for j in self.free])

    s2, s3, s4, s6 = [LetterSpace(k) for k in (2, 3, 4, 6)]
    assert [s.dimension for s in (s2, s3, s4)] == [12, 12, 12]
    # Keep mathcal L_2 and mathcal L_3 in the C11 quotient from the start.
    greps = [x for x in s2.reps if x != zero]
    gindex = {x: i for i, x in enumerate(greps)}
    grows = []
    for axis, n in enumerate((2, 3)):
        shifts = [(6 // n * i, 6 // n * j) for i in range(n) for j in range(n)]
        for x in points:
            row = vector(QQ, len(greps) + 2)
            for t in shifts:
                u = add(x, t)
                if u != zero:
                    row[gindex[min(u, scale(-1, u))]] += 1
            nx = scale(n, x)
            if nx != zero:
                row[gindex[min(nx, scale(-1, nx))]] -= 1
            else:
                row[len(greps) + axis] -= 1
            grows.append(row)
    grows = matrix(QQ, grows).row_space().basis_matrix().echelon_form()
    gpivots = grows.pivots()
    assert all(j < len(greps) for j in gpivots)
    gfree = [j for j in range(len(greps) + 2) if j not in gpivots]
    green_values = {}
    for x in points:
        if x == zero:
            continue
        row = vector(QQ, len(greps) + 2)
        row[gindex[min(x, scale(-1, x))]] = 1
        for pivot, relation in zip(gpivots, grows):
            row -= row[pivot] * relation
        green_values[x] = vector(QQ, [row[j] for j in gfree])

    assert len(gfree) == 13 and gfree[-2:] == [len(greps), len(greps) + 1]
    for axis, name in enumerate(("mathcal L_2", "mathcal L_3")):
        row = vector(QQ, len(gfree))
        row[len(gfree) - 2 + axis] = 1
        green_values[name] = row

    def product_vectors(greens, include_single=False):
        """Keep the three bidegree types in separate tensor-product blocks."""
        green_dimension = len(next(iter(greens.values())))
        offsets = (0, s4.dimension * green_dimension,
                   s4.dimension * green_dimension + s3.dimension ** 2)
        size = offsets[2] + s2.dimension * s4.dimension
        if include_single:
            size += s6.dimension

        def product(kind, x, y):
            left, right = ((s4.values[x], greens[y]) if kind == 0 else
                           (s3.values[x], s3.values[y]) if kind == 1 else
                           (s2.values[x], s4.values[y]))
            out = vector(QQ, size)
            for i, a in enumerate(left):
                for j, b in enumerate(right):
                    if a and b:
                        out[offsets[kind] + i * len(right) + j] = a * b
            return out

        def derivative(x, y):
            h = sub(x, y)
            out = 2 * product(1, h, y) + product(2, h, y) - product(2, h, x)
            if y != zero:
                out += 3 * (product(0, h, y) - product(0, x, y))
            # At y=0 the vanishing difference times C11(y) has limit zero.
            if include_single:
                lower = -6 * s6.values[x] + s6.values[y] + 3 * s6.values[h]
                out[size - s6.dimension:] = lower
            return out

        return size, product, derivative

    eisenstein = ((zero, 7), ((3, 1), 24), ((0, 2), 21), ((3, 3), 8))

    def source(size, product):
        return sum((3 * c * (product(0, x, (3, 1)) + product(0, x, (3, 3))
                            - product(0, x, "mathcal L_2"))
                    for x, c in eisenstein), vector(QQ, size))

    size, product, derivative = product_vectors(green_values)
    target = source(size, product)
    group = [(a, b, c, d) for a, b, c, d in itertools.product(range(6), repeat=4)
             if (a * d - b * c) % 6 == 1 and c % 3 == 0
             and (a % 2, b % 2, c % 2, d % 2) in ((1, 0, 0, 1), (0, 1, 1, 0))]
    assert len(group) == 12

    def act(x, g):
        a, b, c, d = g
        return ((x[0] * a + x[1] * c) % 6, (x[0] * b + x[1] * d) % 6)

    seen, orbits, columns = set(), [], []
    for x, y in itertools.product(points, repeat=2):
        if (x, y) in seen:
            continue
        orbit = sorted({(act(x, g), act(y, g)) for g in group})
        seen.update(orbit)
        column = sum((derivative(u, w) for u, w in orbit), vector(QQ, size)) / len(orbit)
        if column:
            orbits.append(orbit)
            columns.append(column)
    D = matrix(QQ, columns).transpose()
    coefficients = D.solve_right(target)
    assert D * coefficients == target
    rank = D.rank()
    assert D.dimensions() == (444, 169) and rank == 80
    entries = [(orbit[0][0], orbit[0][1], c)
               for orbit, c in zip(orbits, coefficients) if c]
    expanded = {pair: c / len(orbit)
                for orbit, c in zip(orbits, coefficients) if c for pair in orbit}
    assert len(entries) == 20 and len(expanded) == 64

    full_size, full_product, raw_derivative = product_vectors(green_values, True)
    residual = -source(full_size, full_product)
    completion = vector(QQ, s6.dimension)
    for (x, y), c in expanded.items():
        residual += c * raw_derivative(x, y)
        completion += c * (6 * s6.values[x] - s6.values[y] - 3 * s6.values[sub(x, y)])
    raw_single = vector(QQ, residual[-s6.dimension:])
    assert raw_single == -sum((c * s6.values[x] for x, c in
                              ((zero, 188), ((3, 1), 240), ((0, 2), 363), ((3, 3), 192))),
                             vector(QQ, s6.dimension))
    residual[-s6.dimension:] = raw_single + completion
    assert residual.is_zero(), "The completed derivative differs from the full source"
    assert {(x, y): c for x, y, c in entries} == {
        (x, y): QQ(c) for x, y, c in N_COEFFICIENT_TABLE
    }, "The reconstructed table differs: shape=%s, rank=%s, support=%s" % (D.dimensions(), rank, len(entries))
    return {
        "source_dimension": int(size), "orbit_columns": int(D.ncols()), "rank": int(rank),
        "orbit_table": [[list(map(int, x)), list(map(int, y)), str(c)] for x, y, c in entries],
        "expanded_coefficients": [[list(map(int, x)), list(map(int, y)), str(c)]
                                  for (x, y), c in sorted(expanded.items())],
        "logarithmic_generators": ["mathcal L_2=-2*pi*log(2)/v", "mathcal L_3=-2*pi*log(3)/v"],
        "logarithmic_source": "-3*G40*mathcal L_2; mathcal L_3 coefficient is zero",
        "logarithmic_terms_matched_in_system": True,
        "completion_checked": True, "full_source_checked": True, "stored_table_checked": True,
    }


@lru_cache(maxsize=None)
def parity_point(x, odd=False):
    nx = negpoint(x)
    if odd and nx == x:
        return (ZERO, 0)
    return (nx, -1 if odd else 1) if nx < x else (x, 1)


@lru_cache(maxsize=None)
def graph_key(x, y):
    # W(-x,-y)=W(x,y), W(x,x-y)=-W(x,y).
    z = subpoint(x, y)
    choices = (
        (x, y, 1),
        (negpoint(x), negpoint(y), 1),
        (x, z, -1),
        (negpoint(x), negpoint(z), -1),
    )
    key = min((a, b) for a, b, sign in choices)
    signs = {sign for a, b, sign in choices if (a, b) == key}
    return (key, 0 if len(signs) == 2 else signs.pop())


def put(expression, key, coefficient=1):
    """Add a formal term, collecting parity and graph-reflection equivalents.

    Expressions are dictionaries from term keys to coefficients in K.
    The keys encode W(x,y), A(x,y)=C31(x)*C11(y), B(x,y)=C21(x)*C21(y),
    C(x)=C42(x), and L2(x),L3(x)=C31(x)*L_2,C31(x)*L_3, all with +.
    Here L_p=(pi/(2*Im(rho)))*log(p). No scalar sum identity is used here.
    """
    coefficient = K(coefficient)
    if not coefficient:
        return
    tag = key[0]
    if tag == "W":
        (x, y), sign = graph_key(key[1], key[2])
        key = (tag, x, y)
        coefficient *= sign
    elif tag == "A":  # C31(x) C11(y)
        assert key[2] != ZERO, "undefined C11(0) must be cancelled before expansion"
        key = (tag, parity_point(key[1])[0], parity_point(key[2])[0])
    elif tag == "B":  # C21(x) C21(y), a symmetric product
        x, sx = parity_point(key[1], True)
        y, sy = parity_point(key[2], True)
        coefficient *= sx * sy
        x, y = sorted((x, y))
        key = (tag, x, y)
    elif tag in ("C", "L2", "L3"):
        key = (tag, parity_point(key[1])[0])
    else:
        raise ValueError(key)
    if coefficient:
        value = expression.get(key, K(0)) + coefficient
        if value:
            expression[key] = value
        else:
            expression.pop(key, None)


def combine(destination, source, coefficient=1):
    for key, value in source.items():
        put(destination, key, coefficient * value)


def put_mixed_product(expression, x, y, coefficient):
    if isinstance(y, str):
        put(expression, (y, x), coefficient)
    else:
        put(expression, ("A", x, y), coefficient)


def product_difference(expression, x, z, y, coefficient=1):
    if y == ZERO:
        # The vanishing C31 difference times its logarithmic singularity
        # has limit zero, as specified in the reflection/four-line lemmas.
        assert parity_point(x)[0] == parity_point(z)[0]
        return
    put(expression, ("A", x, y), coefficient)
    put(expression, ("A", z, y), -coefficient)


def log_product(expression, x, n, coefficient=1):
    for p, exponent in ZZ(n).factor():
        assert p in (2, 3)
        put(expression, ("L" + str(p), x), coefficient * exponent)


@lru_cache(maxsize=None)
def completed_graph(x, y):
    """widehat W^+ = W^+ + half the displayed reflection product."""
    out = {}
    z = subpoint(x, y)
    put(out, ("W", x, y))
    product_difference(out, z, x, y, QQ(1) / 2)
    product_difference(out, y, x, z, QQ(1) / 2)
    put(out, ("B", z, y), QQ(1) / 2)
    return out


def average_and_real(expression):
    """Apply Re Av_U, including conjugation of both points and coefficients."""
    out = {}
    for key, coefficient in expression.items():
        for unit in UNITS:
            args = tuple(multiply(unit, x) for x in key[1:])
            put(out, (key[0],) + args, coefficient / 8)
            conjugates = tuple(conjugate_point(x) for x in args)
            put(out, (key[0],) + conjugates, conjugate(coefficient) / 8)
    return out


def target_graph(n_table):
    """Build P by the group action and all four half-period translations."""
    # Construct the actual group in SL_2(Z/6), not its asserted action size.
    group = []
    for a, b, c, d in itertools.product(range(6), repeat=4):
        if (
            (a * d - b * c) % 6 == 1
            and c % 3 == 0
            and (a % 2, b % 2, c % 2, d % 2) in ((1, 0, 0, 1), (0, 1, 1, 0))
        ):
            group.append((a, b, c, d))
    assert len(group) == 12

    def half_transformed(x, g):
        a, b, c, d = g
        u, v = (x[0] * a + x[1] * c) % 6, (x[0] * b + x[1] * d) % 6
        # (u/12,v/12) = x_{2u,v-u} on E^+.
        answer = point(2 * u, v - u)
        assert answer in ASET
        return answer

    out = {}
    for x, y, coefficient in n_table:
        for g in group:
            xx, yy = half_transformed(x, g), half_transformed(y, g)
            for e, f in itertools.product((ZERO, ELL), repeat=2):
                put(out, ("W", addpoint(xx, e), addpoint(yy, f)), coefficient / QQ(12))
    return out


def _single_sum_targets():
    """Build S0 and S1 from the pairs at 0,1/2 and 1/6,2/3."""
    singles = []
    for x in (ZERO, T):
        row = {}
        put(row, ("C", x))
        put(row, ("C", addpoint(x, ELL)))
        assert average_and_real(row) == row
        singles.append(row)
    return singles


# ---------------------------------------------------------------------------
# 3. Scalar sum identities and formal coordinates
# ---------------------------------------------------------------------------


class SingleQuotient:
    """Scalar coordinates modulo parity and all admissible sum identities.

    Rows of ``reduction`` express the original generators in the free
    basis. Rows of ``differences`` are the original generator minus its
    reduction, ready for lifting products without additional setup.
    """

    def __init__(self, r, s):
        self.weight = (r, s)
        self.generators = [x for x in A if self.weight != (1, 1) or x != ZERO]
        if self.weight == (1, 1):
            self.generators.extend(LOG_TAGS)
        self.index = {x: i for i, x in enumerate(self.generators)}
        # Preserve parity rows first, then multiplier and point order.
        self.relations = matrix(K, list(self._parity_rows()) + list(self._sum_rows()))
        self.echelon = self.relations.echelon_form()
        self._build_reduction()

    def _parity_rows(self):
        parity = (-1) ** sum(self.weight)
        for x in A:
            if x not in self.index:
                continue
            row = vector(K, len(self.generators))
            row[self.index[negpoint(x)]] += 1
            row[self.index[x]] -= parity
            yield row

    def _sum_rows(self):
        r, s = self.weight
        for lam in MULTIPLIERS:
            ker = kernel(lam)
            coefficient = K(norm(lam)) / (conjugate(lam) ** r * lam**s)
            for x in A:
                row = vector(K, len(self.generators))
                image = multiply(lam, x)
                if self.weight == (1, 1) and image == ZERO:
                    # Finite part at the logarithmic singularity.
                    for e in ker:
                        if e != ZERO:
                            row[self.index[e]] += 1
                    for prime, exponent in norm(lam).factor():
                        row[self.index["L" + str(prime)]] += exponent
                else:
                    for e in ker:
                        row[self.index[addpoint(x, e)]] += 1
                    row[self.index[image]] -= coefficient
                yield row

    def _build_reduction(self):
        n = len(self.generators)
        pivots = self.echelon.pivots()
        free = tuple(i for i in range(n) if i not in pivots)
        self.dimension = len(free)
        self.free_generators = [self.generators[i] for i in free]
        self.reduction = matrix(K, n, self.dimension)
        for k, j in enumerate(free):
            self.reduction[j, k] = 1
        for i, pivot in enumerate(pivots):
            for k, j in enumerate(free):
                self.reduction[pivot, k] = -self.echelon[i, j]
        assert self.relations * self.reduction == 0

        self.differences = matrix.identity(K, n)
        for i in range(n):
            for k, j in enumerate(free):
                self.differences[i, j] -= self.reduction[i, k]

    def value(self, x):
        """Return the free coordinates of a point or logarithmic constant."""
        return self.reduction[self.index[x]]

    def describe(self):
        return {
            "weight": list(map(int, self.weight)),
            "generators": len(self.generators),
            "relations": int(self.relations.nrows()),
            "rank": int(self.relations.rank()),
            "quotient_dimension": self.dimension,
            "free_generators": [
                list(map(int, x)) if isinstance(x, tuple) else x for x in self.free_generators
            ],
        }


def _tensor_entries(left, right):
    """Yield nonzero entries of a tensor product in generator order."""
    for i, x in enumerate(left):
        if x:
            for j, y in enumerate(right):
                if y:
                    yield i, j, x * y


def reduce_products(expression, quotients):
    """Reduce product and single terms, omitting graph terms."""
    q31, q11, q21, q42 = (quotients[w] for w in SCALAR_WEIGHTS)
    ab = matrix(K, q31.dimension, q11.dimension)
    dd = {}  # symmetric square of the (2,1) quotient
    single = vector(K, q42.dimension)
    for key, coefficient in expression.items():
        tag = key[0]
        if tag in MIXED_PRODUCT_TAGS:
            u = q31.value(key[1])
            v = q11.value(key[2] if tag == "A" else tag)
            for i, j, value in _tensor_entries(u, v):
                ab[i, j] += coefficient * value
        elif tag == "B":
            u, v = q21.value(key[1]), q21.value(key[2])
            for i, j, value in _tensor_entries(u, v):
                pair = (min(i, j), max(i, j))
                dd[pair] = dd.get(pair, K(0)) + coefficient * value
        elif tag == "C":
            single += coefficient * q42.value(key[1])
    return ab, {k: v for k, v in dd.items() if v}, single


class Coordinates:
    """Formal W, C31 tensor C11, Sym^2 C21 and C42 coordinates.

    Single identities are eliminated exactly, keeping the whole quotient;
    no product coordinate is discarded. K coefficients are subsequently
    written in the rational basis (1,beta).
    """

    def __init__(self, quotients):
        self.quotients = quotients
        pairs = sorted(
            {
                key
                for x, y in itertools.product(A, repeat=2)
                for key, sign in [graph_key(x, y)]
                if sign
            }
        )
        self.labels = [("W",) + pair for pair in pairs]
        q31, q11, q21, q42 = (quotients[w] for w in SCALAR_WEIGHTS)
        self.labels += [("A", i, j) for i in range(q31.dimension) for j in range(q11.dimension)]
        self.labels += [
            ("B", i, j) for i in range(q21.dimension) for j in range(i, q21.dimension)
        ]
        self.labels += [("C", i) for i in range(q42.dimension)]
        self.index = {key: i for i, key in enumerate(self.labels)}
        self.dimension = len(self.labels)
        self.project_cache = {}

    @lru_cache(maxsize=None)
    def monomial(self, key):
        q31, q11, q21, q42 = (self.quotients[w] for w in SCALAR_WEIGHTS)
        output = defaultdict(K)
        tag = key[0]
        if tag == "W":
            output[self.index[key]] = K(1)
        elif tag in MIXED_PRODUCT_TAGS:
            u, v = q31.value(key[1]), q11.value(key[2] if tag == "A" else tag)
            for i, j, value in _tensor_entries(u, v):
                output[self.index["A", i, j]] += value
        elif tag == "B":
            for i, j, value in _tensor_entries(q21.value(key[1]), q21.value(key[2])):
                output[self.index["B", min(i, j), max(i, j)]] += value
        elif tag == "C":
            for i, x in enumerate(q42.value(key[1])):
                if x:
                    output[self.index["C", i]] += x
        else:
            raise ValueError(key)
        return tuple((i, c) for i, c in output.items() if c)

    def encode(self, expression):
        """Encode K coefficients as the constant block followed by the beta block."""
        out = defaultdict(K)
        for key, c in expression.items():
            for i, a in self.monomial(key):
                out[i] += c * a
        rational = {}
        for i, c in out.items():
            for h in (0, 1):
                if c[h]:
                    rational[i + h * self.dimension] = c[h]
        return rational

    def projections(self, expression):
        """Return Re Av(r) and Re Av(beta*r), using cached monomials."""
        output = [defaultdict(QQ), defaultdict(QQ)]
        for key, c in expression.items():
            if key not in self.project_cache:
                self.project_cache[key] = [
                    self.encode(average_and_real({key: coefficient}))
                    for coefficient in (K(1), beta)
                ]
            first, second = self.project_cache[key]
            # beta*(a+b*beta) = -4*b + (a+b)*beta.
            a, b = c[0], c[1]
            for i, value in first.items():
                output[0][i] += a * value
                output[1][i] -= 4 * b * value
            for i, value in second.items():
                output[0][i] += b * value
                output[1][i] += (a + b) * value
        return tuple({i: c for i, c in row.items() if c} for row in output)


# ---------------------------------------------------------------------------
# 4. Four-line rational kernels and character summation
# ---------------------------------------------------------------------------


def lines_and_frames(alpha):
    delta = 1 - alpha
    lines = [vector(K, e) for e in ((1, 0), (0, 1), (1, 1), (1, alpha))]
    frames = [
        (lines[0], lines[1], -lines[2]),
        (lines[0], alpha * lines[1], -lines[3]),
        (delta * lines[0], alpha * lines[2], -lines[3]),
        (lines[2], -delta * lines[1], -lines[3]),
    ]
    assert all(sum(frame) == 0 for frame in frames)
    return lines, frames


def _kernel_polynomials(lines, frames):
    """Clear denominators of the 24 Q, 12 A and 6 B kernels."""
    P = PolynomialRing(K, names=("p", "q", "pb", "qb"))
    p, q, pb, qb = P.gens()

    def hol(e):
        return e[0] * p + e[1] * q

    def anti(e):
        return conjugate(e[0]) * pb + conjugate(e[1]) * qb

    denominator = prod(hol(e) ** 3 * anti(e) for e in lines)
    labels, polynomials = [], []
    for f, frame in enumerate(frames):
        for i, j, k in itertools.permutations(range(3)):
            labels.append(("Q", f, i, j, k))
            polynomials.append(
                P(
                    denominator
                    / (hol(frame[i]) ** 3 * hol(frame[j]) * anti(frame[j]) * anti(frame[k]))
                )
            )
    for i, j in itertools.permutations(range(4), int(2)):
        labels.append(("A", i, j))
        polynomials.append(
            P(
                denominator
                / (hol(lines[i]) ** 3 * anti(lines[i]) * hol(lines[j]) * anti(lines[j]))
            )
        )
    for i, j in itertools.combinations(range(4), int(2)):
        labels.append(("B", i, j))
        polynomials.append(
            P(
                denominator
                / (hol(lines[i]) ** 2 * anti(lines[i]) * hol(lines[j]) ** 2 * anti(lines[j]))
            )
        )
    return labels, polynomials


def _local_reflections(M, labels):
    """Recover the twelve local reflection rows, including their products."""
    graph_count = sum(label[0] == "Q" for label in labels)
    local = []
    for f in range(4):
        for j in range(3):
            i, k = [a for a in range(3) if a != j]
            graph = vector(K, graph_count)
            graph[labels.index(("Q", f, i, j, k))] = 1
            graph[labels.index(("Q", f, k, j, i))] = 1
            product = M[:, graph_count:].solve_right(-M[:, :graph_count] * graph)
            row = vector(K, list(graph) + list(product))
            assert M * row == 0
            local.append(row)
    return local


def rational_packet(alpha):
    """Compute the ENTIRE rational kernel, then quotient by local reflection."""
    lines, frames = lines_and_frames(alpha)
    labels, polynomials = _kernel_polynomials(lines, frames)
    monomials = sorted({m for poly in polynomials for m in poly.monomials()})
    M = matrix(K, [[poly.monomial_coefficient(m) for poly in polynomials] for m in monomials])
    full_kernel = M.right_kernel()
    local = _local_reflections(M, labels)
    span = matrix(K, local).row_space()
    extras = []
    for row in full_kernel.basis():
        if row not in span:
            extras.append(row)
            span = span + span.ambient_vector_space().subspace([row])
    assert span == full_kernel, "Incomplete rational identity catalog"
    assert all(
        sum(c * poly for c, poly in zip(row, polynomials)) == 0 for row in local + extras
    )
    relations = [{label: c for label, c in zip(labels, row) if c} for row in extras]
    boundaries = [boundary_coefficients(alpha, rel) for rel in relations]
    progress(
        "alpha=%s: %s kernels, rank %s, %s local reflections + %s further identities."
        % (alpha, len(labels), M.rank(), len(local), len(extras))
    )
    return {
        "alpha": alpha,
        "labels": labels,
        "matrix": M,
        "local": local,
        "extras": extras,
        "relations": relations,
        "boundaries": boundaries,
        "lines": lines,
        "frames": frames,
    }


@lru_cache(maxsize=None)
def trace_index(entries):
    """Full inverse images of conjugate(M)^T on (E+)^2.

    Equality of EVERY fiber size with N(det M) proves completeness.
    A phase absent from this index needs points outside A and is not an
    admissible substitution in the declared finite ansatz.
    """
    M = matrix(K, 2, 2, entries)
    degree = norm(M.det())
    assert degree > 0
    a, b, c, d = (conjugate(M[i, j]) for i, j in ((0, 0), (1, 0), (0, 1), (1, 1)))
    acts = [{x: multiply(lam, x) for x in A} for lam in (a, b, c, d)]
    fibers = defaultdict(list)
    for x, y in itertools.product(A, repeat=2):
        phase = (addpoint(acts[0][x], acts[1][y]), addpoint(acts[2][x], acts[3][y]))
        fibers[phase].append((x, y))
    assert all(len(fiber) == degree for fiber in fibers.values()), (
        "An isogeny inverse image leaves A",
        M,
        degree,
    )
    return degree, {p: tuple(fiber) for p, fiber in fibers.items()}


def term_trace(lines, frames, label):
    if label[0] == "Q":
        _, f, i, j, k = label
        rows = (frames[f][i], frames[f][j])
    else:
        _, i, j = label
        rows = (lines[i], lines[j])
    return trace_index(tuple(rows[0]) + tuple(rows[1]))


def boundary_coefficients(alpha, relation):
    """Restore omitted lines and the Q -> widehat W completion, separately."""
    lines, frames = lines_and_frames(alpha)
    axes = [vector(K, e) for e in ((0, 1), (1, 0), (1, -1), (-alpha, 1))]
    omitted, completion, residues = (vector(K, 4) for _ in range(3))
    for label, c in relation.items():
        if label[0] == "Q":
            _, f, i, j, k = label
            for ell, axis in enumerate(axes):
                values = [v.dot_product(axis) for v in frames[f]]
                a, b, h = values[i], values[j], values[k]
                if a and b and h:
                    omitted[ell] += c / (a**3 * b * conjugate(b) * conjugate(h))
                elif not b:
                    completion[ell] += c * QQ(6) / 4 / (a**4 * conjugate(a) ** 2)
                elif not a:
                    completion[ell] -= c * QQ(1) / 4 / (b**4 * conjugate(b) ** 2)
                else:
                    completion[ell] -= c * QQ(3) / 4 / (a**4 * conjugate(a) ** 2)
        else:
            tag, i, j = label
            det = matrix(K, [lines[i], lines[j]]).det()
            if tag == "A":
                residues[i] += c / norm(det)
            for ell, axis in enumerate(axes):
                a, b = lines[i].dot_product(axis), lines[j].dot_product(axis)
                if a and b:
                    denominator = (
                        a**3 * conjugate(a) * b * conjugate(b)
                        if tag == "A"
                        else a**2 * conjugate(a) * b**2 * conjugate(b)
                    )
                    omitted[ell] += c / denominator
    # For each singular character h_i, the divergent Green coefficient
    # cancels independently, not just after combining different directions.
    assert residues == 0, ("Uncancelled logarithmic residue", alpha, residues)
    return omitted, completion


def admissible_phases(packet, relation):
    indices = [term_trace(packet["lines"], packet["frames"], label)[1] for label in relation]
    return sorted(set.intersection(*(set(index) for index in indices)))


def expand_rational(packet, relation, boundary, phase):
    """Character summation, including finite parts at ALL singular phases.

    For A_ij, a zero Green preimage has coordinate h_i/conjugate(det M).
    Its finite scale term is sum_p v_p(N(det M))*L_p. The common divergent
    part cancels for each i separately; this is checked again in each row.
    """
    x, y = phase
    expression, singular = {}, defaultdict(K)
    for label, c in relation.items():
        degree, index = term_trace(packet["lines"], packet["frames"], label)
        assert phase in index and len(index[phase]) == degree
        coefficient = c / degree
        for u, v in index[phase]:
            if label[0] == "Q":
                combine(expression, completed_graph(u, v), coefficient)
            elif label[0] == "B":
                put(expression, ("B", u, v), coefficient)
            elif v != ZERO:
                put(expression, ("A", u, v), coefficient)
            else:
                singular[label[1], parity_point(u)[0]] += coefficient
                log_product(expression, u, degree, coefficient)
    assert not any(singular.values()), ("Singular coefficients failed to cancel", phase)
    alpha = packet["alpha"]
    arguments = (y, x, subpoint(x, y), subpoint(y, multiply(conjugate(alpha), x)))
    for h, c in zip(arguments, boundary):
        put(expression, ("C", h), -c)
    return expression


def norm_expression(lam, x, y):
    """Build the graph sum identity over both complete inverse images."""
    expression = {}
    for u, v in itertools.product(preimages(lam, x), preimages(lam, y)):
        put(expression, ("W", u, v))
    put(expression, ("W", x, y), -conjugate(lam) ** (-2))
    return expression


# ---------------------------------------------------------------------------
# 5. Projected rows and the substitution catalogue
# ---------------------------------------------------------------------------


class RelationSystem:
    """Record every substitution; share only exactly proportional rows."""

    def __init__(self, coordinates, packets):
        self.coordinates = coordinates
        self.packets = {packet["alpha"]: packet for packet in packets}
        self.rows, self.row_sources, self.catalog = [], [], []
        self.seen = {}
        self.counts = Counter()

    def expand_source(self, source):
        if source[0] == "norm":
            _, lam, x, y = source
            return norm_expression(lam, x, y)
        if source[0] != "four_line":
            raise ValueError("Unknown identity source %r" % (source,))
        _, alpha, number, x, y = source
        packet = self.packets[alpha]
        omitted, completion = packet["boundaries"][number]
        return expand_rational(
            packet, packet["relations"][number], omitted + completion, (x, y)
        )

    def append(self, source):
        """Keep both projected rows and record zero or proportional cases."""
        expression = self.expand_source(source)
        refs = []
        for projection, row in enumerate(self.coordinates.projections(expression)):
            if not row:
                refs.append(None)
                self.counts["zero_projected_rows"] += 1
                continue
            factor = row[min(row)]
            normalized = tuple(sorted((i, c / factor) for i, c in row.items()))
            if normalized not in self.seen:
                self.seen[normalized] = len(self.rows)
                self.rows.append(dict(normalized))
                self.row_sources.append((source, projection, factor))
            else:
                self.counts["proportional_projected_rows"] += 1
            refs.append((self.seen[normalized], factor))
        self.catalog.append((source, refs))
        self.counts[source[0]] += 1

    def generate(self):
        """Enumerate every substitution and return the distinct rational rows."""
        for lam in MULTIPLIERS:
            image = sorted({multiply(lam, x) for x in A})
            for x, y in itertools.product(image, repeat=2):
                self.append(("norm", lam, x, y))
            progress(
                "Sum identity lambda=%s: %s substitutions, %s distinct projected rows so far."
                % (lam, len(image) ** 2, len(self.rows))
            )
        for alpha, packet in self.packets.items():
            for number, relation in enumerate(packet["relations"]):
                phases = admissible_phases(packet, relation)
                for x, y in phases:
                    self.append(("four_line", alpha, number, x, y))
                progress(
                    "Four-line alpha=%s, identity %s: all %s admissible phases; %s distinct rows."
                    % (alpha, number, len(phases), len(self.rows))
                )
        n = 2 * self.coordinates.dimension
        entries = {(i, j): c for i, row in enumerate(self.rows) for j, c in row.items()}
        self.R = matrix(QQ, len(self.rows), n, entries, sparse=True)
        return self.R

    def original_row(self, i):
        source, projection, factor = self.row_sources[i]
        expression = self.expand_source(source)
        coefficient = (K(1) if projection == 0 else beta) / factor
        return average_and_real({key: coefficient * c for key, c in expression.items()})


# ---------------------------------------------------------------------------
# 6. Exact certificate serialization and lifting to original terms
# ---------------------------------------------------------------------------


def sparse_vector_json(v):
    return [[int(i), str(c)] for i, c in enumerate(v) if c]


def k_json(c):
    c = K(c)
    return [str(c[0]), str(c[1])]


def json_native(value):
    if isinstance(value, dict):
        return {str(k): json_native(v) for k, v in value.items()}
    if isinstance(value, (tuple, list)):
        return [json_native(v) for v in value]
    if isinstance(value, (str, int, float, bool)) or value is None:
        return value
    if value in ZZ:
        return int(value)
    return k_json(value)


def matrix_json(M):
    return {
        "shape": [int(M.nrows()), int(M.ncols())],
        "field": "QQ" if M.base_ring() is QQ else "Q(beta)",
        "entries": [
            [int(i), int(j), str(c) if M.base_ring() is QQ else k_json(c)]
            for (i, j), c in sorted(M.dict().items())
            if c
        ],
    }


def packet_json(packet):
    return {
        "alpha": k_json(packet["alpha"]),
        "kernel_labels": json_native(packet["labels"]),
        "cleared_polynomial_matrix": matrix_json(packet["matrix"]),
        "local_reflection_basis": [[k_json(c) for c in row] for row in packet["local"]],
        "complementary_basis": [[k_json(c) for c in row] for row in packet["extras"]],
        "rational_kernel_dimension": len(packet["local"]) + len(packet["extras"]),
        "full_nullspace_verified": True,
        "boundaries": [
            {
                "omitted": list(map(k_json, omitted)),
                "completion": list(map(k_json, completion)),
                "total": list(map(k_json, omitted + completion)),
            }
            for omitted, completion in packet["boundaries"]
        ],
    }


def _problem_json(registry, packets, single_certificates, S_matrix, target):
    """Serialize the complete ordered ansatz in certificate schema 1."""
    coordinates, R = registry.coordinates, registry.R
    return {
        "point_group": json_native(A),
        "multipliers": list(map(k_json, MULTIPLIERS)),
        "original_target_table": json_native(N_COEFFICIENT_TABLE),
        "coordinate_labels_over_K": json_native(coordinates.labels),
        "rational_embedding": "first constant coefficients, then beta coefficients",
        "R": matrix_json(R),
        "S": matrix_json(S_matrix),
        "target": sparse_vector_json(target),
        "row_sources": [
            {"source": json_native(source), "projection": int(h), "normalization": str(factor)}
            for source, h, factor in registry.row_sources
        ],
        "substitution_catalog": [
            {
                "source": json_native(source),
                "projections": [
                    None if ref is None else [int(ref[0]), str(ref[1])] for ref in refs
                ],
            }
            for source, refs in registry.catalog
        ],
        "rational_packets": [packet_json(packet) for packet in packets],
        "single_identities": single_certificates,
    }


def single_identity_certificate(quotient):
    """Express EVERY eliminated scalar coordinate in the original relations."""
    differences = quotient.differences
    selected = quotient.relations.transpose().pivots()
    basis = quotient.relations.matrix_from_rows(selected)
    lifts = basis.transpose().solve_right(differences.transpose()).transpose()
    assert lifts * basis == differences
    return {
        "weight": list(map(int, quotient.weight)),
        "generators": json_native(quotient.generators),
        "free_generators": json_native(quotient.free_generators),
        "relations": matrix_json(quotient.relations),
        "reduction": matrix_json(quotient.reduction),
        "difference_basis_rows": list(map(int, selected)),
        "difference_lifts": matrix_json(lifts),
        "difference_lifts_verified": True,
    }


def lift_remaining_products(residual, quotients):
    """Lift the quotient certificate to EVERY original formal column.

    Write D_w(x)=C_w(x)-its free-coordinate expansion. The scalar
    certificates prove D_w(x)=0 as exact combinations of sum
    and parity identities. For products use
        X*Y-Xred*Yred = (X-Xred)*Y+Xred*(Y-Yred).
    This also includes the log constants as C11 coordinates.
    """
    q31, q11, q21, q42 = (quotients[w] for w in SCALAR_WEIGHTS)
    weights = defaultdict(K)
    for key, c in residual.items():
        tag = key[0]
        if tag == "W":
            raise AssertionError("A graph coefficient survived reconstruction")
        if tag in MIXED_PRODUCT_TAGS:
            x, y = key[1], key[2] if tag == "A" else tag
            weights["A31", x, y] += c
            for f, value in zip(q31.free_generators, q31.value(x)):
                if value:
                    weights["A11", y, f] += c * value
        elif tag == "B":
            x, y = key[1:]
            weights["B21", x, y] += c
            for f, value in zip(q21.free_generators, q21.value(x)):
                if value:
                    weights["B21", y, f] += c * value
        elif tag == "C":
            weights["C42", key[1]] += c
        else:
            raise ValueError(key)
    reconstructed = {}
    active = []
    for key, c in sorted(weights.items(), key=lambda item: repr(item[0])):
        if not c:
            continue
        tag, x = key[:2]
        quotient = {"A31": q31, "A11": q11, "B21": q21, "C42": q42}[tag]
        identity = {}
        for y, value in zip(quotient.generators, quotient.differences[quotient.index[x]]):
            if not value:
                continue
            if tag == "A31":
                put_mixed_product(identity, y, key[2], value)
            elif tag == "A11":
                put_mixed_product(identity, key[2], y, value)
            elif tag == "B21":
                put(identity, ("B", y, key[2]), value)
            else:
                put(identity, ("C", y), value)
        combine(reconstructed, identity, c)
        if identity:
            active.append({"identity": json_native(key), "coefficient": k_json(c)})
    assert (
        reconstructed == residual
    ), "The lifted certificate failed in an original formal column"
    return active


def reconstruct_certificate(
    registry, quotients, singles, original_target, S_matrix, target, c, d
):
    R = registry.R
    assert len(c) == R.nrows() and len(d) == S_matrix.nrows()
    assert c * R + d * S_matrix == target, "Nonzero residual in the rational linear system"
    residual = dict(original_target)
    for coefficient, row in zip(d, singles):
        combine(residual, row, -coefficient)
    active = [(i, value) for i, value in enumerate(c) if value]
    for count, (i, value) in enumerate(active, 1):
        row = registry.original_row(i)
        encoded = vector(QQ, R.ncols(), registry.coordinates.encode(row))
        assert encoded == R[i], ("Reconstructed row differs from matrix", i)
        combine(residual, row, -value)
        if count % 50 == 0:
            progress(
                "Reconstructed %s/%s active rows directly from the identities."
                % (count, len(active))
            )
    assert not any(key[0] == "W" for key in residual), "Nonzero original W coefficient"
    assert not registry.coordinates.encode(residual), "Product or single-sum remainder survived"
    lower = lift_remaining_products(residual, quotients)
    # Removing the explicitly lifted lower identities now gives zero in
    # every canonical ORIGINAL graph/product/single/log column.
    progress(
        "Exact reconstruction passed in every original formal column; %s relation coefficients, %s lower-identity terms."
        % (len(active), len(lower))
    )
    return {
        "active_relation_coefficients": len(active),
        "single_identity_lift": lower,
        "residual_before_single_identities": [
            {"monomial": json_native(key), "coefficient": k_json(value)}
            for key, value in sorted(residual.items(), key=lambda item: repr(item[0]))
        ],
        "all_original_columns_verified": True,
    }


# ---------------------------------------------------------------------------
# 7. System assembly and exact rational elimination
# ---------------------------------------------------------------------------


def build_system():
    """Generate all identities and assemble c*R + d*S = P over QQ.

    Return (registry, quotients, singles, original_target, S_matrix, target,
    problem). The companion integer search uses this same ordered data.
    """
    alphas = configure_catalog()
    packets = [rational_packet(alpha) for alpha in alphas]
    quotients = {w: SingleQuotient(*w) for w in SCALAR_WEIGHTS}
    progress(
        "Single-sum quotient dimensions: " + str({w: q.dimension for w, q in quotients.items()})
    )
    single_certificates = [single_identity_certificate(q) for q in quotients.values()]
    coordinates = Coordinates(quotients)
    original_target = target_graph(N_COEFFICIENT_TABLE)
    assert (
        average_and_real(original_target) == original_target
    ), "The original P is not fixed by the explicit projection"
    singles = _single_sum_targets()
    registry = RelationSystem(coordinates, packets)
    R = registry.generate()
    n = 2 * coordinates.dimension
    S_matrix = matrix(
        QQ, [vector(QQ, n, coordinates.encode(row)) for row in singles], sparse=True
    )
    target = vector(QQ, n, coordinates.encode(original_target))
    progress(
        "Complete projected system: R=%s x %s; S=%s x %s."
        % (R.nrows(), R.ncols(), S_matrix.nrows(), S_matrix.ncols())
    )
    problem = _problem_json(registry, packets, single_certificates, S_matrix, target)
    return registry, quotients, singles, original_target, S_matrix, target, problem


def exact_solve(R, S, target, exact_only=False):
    """Solve the full selected span. Pivot selection is not support minimization.

    A modular pivot set is only an acceleration. Failure on it triggers
    exact elimination of the complete system, never a nonmembership claim
    based on a finite-field rank test.
    """
    M = R.stack(S)
    if not exact_only:
        try:
            modular = M.change_ring(GF(601))
            selected = modular.transpose().pivots()
            basis = M.matrix_from_rows(selected).dense_matrix()
            progress(
                "Solving over QQ using %s independent rows of the full %s x %s system."
                % (len(selected), M.nrows(), M.ncols())
            )
            coefficients = basis.transpose().solve_right(target)
            answer = vector(QQ, M.nrows())
            for i, c in zip(selected, coefficients):
                answer[i] = c
            if answer * M == target:
                return (
                    answer[: R.nrows()],
                    answer[R.nrows() :],
                    {
                        "method": "modular pivot acceleration followed by exact QQ solve",
                        "pivot_prime": 601,
                        "pivot_rows": list(map(int, selected)),
                        "minimality_assumed": False,
                        "minimality_claimed": False,
                    },
                )
        except (ValueError, ZeroDivisionError, ArithmeticError):
            progress(
                "The modular pivot solve did not certify the target; solving ALL rows exactly."
            )
    try:
        answer = M.transpose().solve_right(target)
    except ValueError as error:
        raise ValueError(
            "The target is unresolved in the declared finite ansatz (exact full-system test)."
        ) from error
    assert answer * M == target
    return (
        answer[: R.nrows()],
        answer[R.nrows() :],
        {
            "method": "exact QQ elimination on the complete system",
            "minimality_assumed": False,
            "minimality_claimed": False,
        },
    )


def rank_certificate(R, S, target):
    """Prove solvability and the forced single coefficients over QQ.

    An invertible minor proves independence of the selected rows. An exact
    factorization of every augmented row proves the matching upper bound.
    The first 203 basis rows belong to R and the final two are the rows of S.
    No finite-field rank is used for this certificate.
    """
    assert R.base_ring() is QQ and S.base_ring() is QQ and target.base_ring() is QQ
    assert S.nrows() == 2
    M = R.stack(S)
    augmented = M.stack(matrix(QQ, [target]))
    row_indices = list(M.transpose().pivots())
    basis = M.matrix_from_rows(row_indices).dense_matrix()
    column_indices = list(basis.pivots())
    size = len(row_indices)
    assert len(column_indices) == size

    progress("Certifying the rank with an exact %s x %s rational minor." % (size, size))
    minor = basis.matrix_from_columns(column_indices)
    inverse = minor.inverse()
    assert minor * inverse == matrix.identity(QQ, size)
    assert inverse * minor == matrix.identity(QQ, size)
    coefficients = augmented.matrix_from_columns(column_indices).dense_matrix() * inverse
    assert coefficients * basis == augmented, "The augmented rows leave the proposed row span"

    relation_positions = [i for i, row in enumerate(row_indices) if row < R.nrows()]
    single_positions = [i for i, row in enumerate(row_indices) if row >= R.nrows()]
    assert [row_indices[i] for i in single_positions] == [R.nrows(), R.nrows() + 1]
    relation_coefficients = coefficients.matrix_from_rows(range(R.nrows()))
    assert relation_coefficients.matrix_from_columns(single_positions) == 0

    # The independent relation rows span R. The two rows of S give two
    # independent classes modulo that span, so every solution has this d.
    rank_R = len(relation_positions)
    assert (rank_R, size) == (203, 205)
    assert relation_positions == list(range(rank_R))
    forced_d = vector(QQ, [coefficients[M.nrows(), j] for j in single_positions])
    assert forced_d == vector(QQ, [QQ(40) / 31, QQ(90) / 31])
    assert forced_d != 0  # P adds exactly one dimension to rowspace(R).
    c = vector(QQ, R.nrows())
    for j in relation_positions:
        c[row_indices[j]] = coefficients[M.nrows(), j]
    assert c * R + forced_d * S == target

    progress("Exact ranks R, [R;S], [R;S;P], [R;P] = 203, 205, 205, 204.")
    return {
        "field": "QQ",
        "rank_R": int(rank_R),
        "rank_R_S": int(size),
        "rank_R_S_P": int(size),
        "rank_R_P": int(rank_R + 1),
        "basis_row_indices_in_R_S": list(map(int, row_indices)),
        "minor_column_indices": list(map(int, column_indices)),
        "minor_inverse_verified_over_QQ": True,
        "full_augmented_factorization_verified_over_QQ": True,
        "R_uses_only_its_own_basis_rows": True,
        "single_coefficients_are_unique": True,
        "single_coefficients": list(map(str, forced_d)),
    }


# ---------------------------------------------------------------------------
# 8. Minimum support, as in note.tex
# ---------------------------------------------------------------------------


def _support_size(c):
    return sum(bool(value) for value in c)


class SupportSystem:
    """The same support problem after quotienting by the free rows of S.

    Every row of R costs one identity, regardless of its family. All
    coefficients are unrestricted rationals. Since R, S and P are rational,
    allowing coefficients in QQ(beta) cannot improve the minimum: taking
    the rational component of a solution only removes support entries.
    Exact pivot columns give an injective coordinate map on this row span.
    """

    def __init__(self, R, S, target, c, d):
        assert c * R + d * S == target
        self.R, self.S, self.target = R, S, target
        singles = S.row_space().basis_matrix()
        pivots = list(singles.pivots())
        quotient = R - R.matrix_from_columns(pivots) * singles
        residual = target - vector(QQ, [target[j] for j in pivots]) * singles
        self.columns = list(quotient.pivots())
        self.V = quotient.matrix_from_columns(self.columns).dense_matrix()
        self.u = vector(QQ, [residual[j] for j in self.columns])
        assert c * self.V == self.u
        self.c, self.d = self.solve(c.nonzero_positions())
        self.lower_bound = self.short_support_bound()

    @property
    def active(self):
        return tuple(self.c.nonzero_positions())

    @property
    def identity_variables(self):
        return tuple((i,) for i in range(self.V.nrows()))

    objective = "number of nonzero relation-row coefficients, with S free"
    coefficient_field = "QQ, equivalently QQ(beta) for these rational rows"

    def solve(self, support):
        """Recover coefficients on this support and verify all original columns."""
        support = list(map(int, support))
        values = self.V.matrix_from_rows(support).transpose().solve_right(self.u)
        c = vector(QQ, self.R.nrows(), dict(zip(support, values)))
        d = self.S.transpose().solve_right(self.target - c * self.R)
        assert c * self.R + d * self.S == self.target
        return c, d

    def accept(self, support):
        """A proposed support is never accepted on numerical evidence alone."""
        if len(support) >= _support_size(self.c):
            return False
        try:
            c, d = self.solve(support)
        except (ValueError, ArithmeticError):
            return False
        if _support_size(c) >= _support_size(self.c):
            return False
        self.c, self.d = c, d
        progress("Verified reduction using %s identities." % _support_size(c))
        return True

    def short_support_bound(self):
        """Exactly test every support of size at most two without enumerating pairs.

        Modulo the target line, two rows can produce the target only if
        their images are proportional. Normalize these images and group
        them by their exact rational coordinates. Equal images with
        different target components give a two-row solution; otherwise no
        pair works. This supplies a rigorous initial lower bound up to 3.
        """
        if not self.u:
            return 0
        pivot = self.u.nonzero_positions()[0]
        images = self.V - self.V.matrix_from_columns([pivot]) * matrix(
            QQ, [self.u / self.u[pivot]]
        )
        groups = {}
        pair = None
        for i in range(self.V.nrows()):
            row = images.row(i)
            positions = row.nonzero_positions()
            if not positions:
                if self.V[i, pivot]:
                    self.accept([i])
                    return 1
                continue
            factor = row[positions[0]]
            key = tuple(row / factor)
            coefficient = self.V[i, pivot] / factor
            if key in groups:
                j, old_coefficient = groups[key]
                if coefficient != old_coefficient:
                    pair = (i, j)
            else:
                groups[key] = (i, coefficient)
        if pair is not None:
            self.accept(pair)
            return 2
        return 3


def improve_support(system, steps=5000, seed=457):
    """Find exact incumbents by inexpensive changes of an elimination basis.

    Modular arithmetic proposes pivot exchanges, including exchanges that
    cancel several target coefficients simultaneously. It supplies NO rank
    obstruction or lower bound. Every improvement is solved over QQ and
    checked in every original column before it is retained. This heuristic
    is optional and is not a claim of minimum support.
    """
    if steps <= 0 or system.lower_bound == _support_size(system.c):
        return
    import numpy as np

    # Products of two residues fit in a signed 64-bit integer.
    prime = int(2147483647)
    rng = np.random.default_rng(int(seed))
    selected = list(system.c.nonzero_positions())
    order = selected + [i for i in range(system.R.nrows()) if i not in selected]
    try:
        V = system.V.change_ring(GF(prime))
        basis = [order[j] for j in V.matrix_from_rows(order).transpose().pivots()]
        if len(basis) != system.V.ncols():
            return
        inverse = V.matrix_from_rows(basis).inverse()
        tableau = np.asarray(V * inverse, dtype=np.int64)
        coefficients = np.asarray(vector(V.base_ring(), system.u) * inverse, dtype=np.int64)
    except (ValueError, ArithmeticError, ZeroDivisionError):
        return
    if len(basis) == system.R.nrows():
        return
    best_basis = (tableau.copy(), coefficients.copy(), basis[:])
    seen = set()
    last_update = time.monotonic()
    for step in range(int(steps)):
        active = coefficients != 0
        if not active.any():
            break
        inverses = np.asarray(
            [pow(int(a), prime - 2, prime) for a in coefficients[active]], dtype=np.int64
        )
        ratios = np.sort((tableau[:, active] * inverses[None, :]) % prime, axis=1)
        repeats = np.zeros(len(tableau), dtype=int)
        chosen_ratio = np.ones(len(tableau), dtype=np.int64)
        length = np.zeros(len(tableau), dtype=int)
        previous = np.zeros(len(tableau), dtype=np.int64)
        for j in range(ratios.shape[1]):
            value = ratios[:, j]
            length = np.where(
                (value == previous) & (value != 0), length + 1, (value != 0).astype(int)
            )
            chosen_ratio = np.where(length > repeats, value, chosen_ratio)
            repeats = np.maximum(repeats, length)
            previous = value
        zero_count = np.count_nonzero(tableau[:, ~active], axis=1)
        cost = zero_count - repeats + 1
        excluded_cost = int(system.R.nrows() + 1)
        cost[repeats == 0] = excluded_cost
        cost[np.asarray(basis, dtype=int)] = excluded_cost
        outside = np.ones(len(tableau), dtype=bool)
        outside[np.asarray(basis, dtype=int)] = False

        # Zero-coefficient pivots explore other complements of the current
        # support. Occasional uphill moves escape a local support minimum.
        zero_candidates = np.flatnonzero((zero_count > 0) & outside)
        if cost.min() >= 0 and len(zero_candidates) and rng.random() < 0.3:
            i = int(rng.choice(zero_candidates))
            positions = np.flatnonzero((~active) & (tableau[i] != 0))
        else:
            if cost.min() == excluded_cost:
                break
            allowance = 6 if 494 <= step % 1000 < 500 else 0
            candidates = np.flatnonzero(
                (cost <= cost.min() + allowance) & outside & (repeats > 0)
            )
            i = int(rng.choice(candidates))
            positions = np.flatnonzero(
                active & (tableau[i] == (chosen_ratio[i] * coefficients) % prime)
            )
        j = int(rng.choice(positions))
        pivot_inverse = pow(int(tableau[i, j]), prime - 2, prime)
        column = tableau[:, j].copy()
        row = (tableau[i] * pivot_inverse) % prime
        tableau = (tableau - column[:, None] * row[None, :]) % prime
        tableau[:, j] = (column * pivot_inverse) % prime
        value = int(coefficients[j])
        coefficients = (coefficients - value * row) % prime
        coefficients[j] = value * pivot_inverse % prime
        basis[j] = i
        support = tuple(sorted(basis[k] for k in np.flatnonzero(coefficients)))
        if len(support) < _support_size(system.c) and support not in seen:
            seen.add(support)
            if system.accept(support):
                best_basis = (tableau.copy(), coefficients.copy(), basis[:])
        if step % 1000 == 999:
            epoch = step // 1000
            if epoch % 4 in (0, 3):
                # The original order and new tie choices explore another
                # elimination path, rather than staying in the same span.
                order = list(range(system.R.nrows()))
            elif epoch % 4 == 1:
                current = [best_basis[2][k] for k in np.flatnonzero(best_basis[1])]
                keep = list(
                    rng.choice(current, size=int(max(0, len(current) - 30)), replace=False)
                )
                order = keep + [
                    i for i in rng.permutation(int(system.R.nrows())) if i not in keep
                ]
            else:
                order = list(rng.permutation(int(system.R.nrows())))
            order = list(map(int, order))
            basis = [order[j] for j in V.matrix_from_rows(order).transpose().pivots()]
            inverse = V.matrix_from_rows(basis).inverse()
            tableau = np.asarray(V * inverse, dtype=np.int64)
            coefficients = np.asarray(vector(V.base_ring(), system.u) * inverse, dtype=np.int64)
        if time.monotonic() - last_update >= 20:
            progress(
                "Support improvement %s/%s, best %s identities."
                % (step + 1, steps, _support_size(system.c))
            )
            last_update = time.monotonic()


class _SupportSearchLimit(Exception):
    pass


class MinimumSupportSearch:
    """Exact separator branch-and-bound from note.tex, Minimal proofs.

    I contains selected identities and a bit mask F contains available ones.
    An identity supplies one QQ row or the two projections of a K source.
    Q and u are the residual system after eliminating S and the selected spans. A residual
    column with u_j != 0 represents a separator h with P*h = 1; its nonzero
    entries determine the available identities J that can affect it.
    Eliminating all rows of a selected identity updates this quotient over QQ.
    No coefficient bound or numerical infeasibility
    test is used. Only exhausting every branch proves minimum support.
    """

    def __init__(self, system, max_nodes=None, time_limit=None):
        if max_nodes is not None and max_nodes < 0:
            raise ValueError("max_nodes must be nonnegative or None")
        if time_limit is not None and time_limit < 0:
            raise ValueError("time_limit must be nonnegative or None")
        self.system = system
        self.groups = system.identity_variables
        self.max_nodes, self.time_limit = max_nodes, time_limit
        self.nodes = 0
        self.pruned = Counter()
        self.lower_bound = system.lower_bound
        self.stop_reason = None

    @staticmethod
    def indices(mask):
        mask = int(mask)
        while mask:
            bit = mask & -mask
            yield bit.bit_length() - 1
            mask -= bit

    def residual_supports(self, Q, u, available):
        """Exact supports of all nonzero residual equations, smallest first."""
        supports = []
        for j in u.nonzero_positions():
            mask = int(0)
            for g in self.indices(available):
                if any(Q[i, j] for i in self.groups[g]):
                    mask |= int(1) << g
            supports.append((mask.bit_count(), int(j), mask))
        return sorted(supports)

    @staticmethod
    def disjoint_bound(supports):
        """Disjoint residual supports require distinct additional identities."""
        used, bound = int(0), 0
        for _, _, mask in supports:
            if mask and not (mask & used):
                used |= mask
                bound += 1
        return bound

    def check_limit(self):
        if self.max_nodes is not None and self.nodes >= self.max_nodes:
            self.stop_reason = "node limit"
            raise _SupportSearchLimit
        if self.time_limit is not None and time.monotonic() - self.started >= self.time_limit:
            self.stop_reason = "time limit"
            raise _SupportSearchLimit
        if time.monotonic() - self.last_update >= 20:
            progress(
                "Exact support search, %s nodes, best %s identities, lower bound %s."
                % (self.nodes, len(self.system.active), self.lower_bound)
            )
            self.last_update = time.monotonic()

    def search(self, selected, available):
        self.check_limit()
        self.nodes += 1
        if len(selected) >= len(self.system.active):
            self.pruned["size"] += 1
            return
        if not self.u:
            self.system.accept(selected)
            return
        supports = self.residual_supports(self.Q, self.u, available)
        bound = self.disjoint_bound(supports)
        if not selected:
            self.lower_bound = max(self.lower_bound, bound)
            bound = self.lower_bound
        if not supports[0][0]:
            self.pruned["infeasible"] += 1
            return
        if len(selected) + bound >= len(self.system.active):
            self.pruned["disjoint residual supports"] += 1
            return

        # The current incumbent can certify this feasibility test for free.
        allowed = available | builtins.sum(int(1) << i for i in selected)
        incumbent = builtins.sum(int(1) << int(i) for i in self.system.active)
        if incumbent & ~allowed:
            indices = [i for g in self.indices(available) for i in self.groups[g]]
            basis = self.Q.matrix_from_rows(indices).row_space().basis_matrix()
            pivots = list(basis.pivots())
            if self.u != vector(QQ, [self.u[j] for j in pivots]) * basis:
                self.pruned["infeasible"] += 1
                return

        _, pivot, mask = supports[0]
        choices = sorted(self.indices(mask), key=lambda i: (not (incumbent & (int(1) << i)), i))
        for g in choices:
            self.check_limit()
            # Earlier choices are excluded, partitioning supports by the
            # first selected element of J, exactly as in note.tex.
            available &= ~(int(1) << g)
            updates = []
            # A K identity makes both rational coefficient variables free.
            # Eliminate its entire span while charging only one identity.
            variables = sorted(self.groups[g], key=lambda i: not self.Q[i, pivot])
            for i in variables:
                positions = self.Q.row(i).nonzero_positions()
                if not positions:
                    continue
                j = pivot if self.Q[i, pivot] else positions[0]
                column = self.Q.matrix_from_columns([j])
                row = self.Q.row(i) / self.Q[i, j]
                value = self.u[j]
                self.Q -= column * matrix(QQ, [row])
                self.u -= value * row
                updates.append((column, row, value))
            try:
                self.search(selected + (g,), available)
            finally:
                # Undo the exact rank-one elimination. Storing only the
                # pivot row and column avoids a full matrix at each depth.
                for column, row, value in reversed(updates):
                    self.Q += column * matrix(QQ, [row])
                    self.u += value * row

    def run(self):
        self.started = self.last_update = time.monotonic()
        self.Q, self.u = copy(self.system.V), copy(self.system.u)
        if self.u:
            # A second exact elimination can expose much smaller separators
            # than the original coordinates. Retain the original columns,
            # so these additional equations leave the support problem intact.
            rows = list(self.Q.transpose().pivots())
            inverse = self.Q.matrix_from_rows(rows).inverse()
            other_Q, other_u = self.Q * inverse, self.u * inverse
            threshold = min(
                len(self.Q.column(j).nonzero_positions()) for j in self.u.nonzero_positions()
            )
            columns = [
                j
                for j in range(other_Q.ncols())
                if len(other_Q.column(j).nonzero_positions()) <= 2 * threshold
            ]
            self.Q = self.Q.augment(other_Q.matrix_from_columns(columns))
            self.u = vector(QQ, list(self.u) + [other_u[j] for j in columns])
        self.residual_equations = self.Q.ncols()
        exhausted = False
        try:
            available = (int(1) << len(self.groups)) - int(1)
            self.search((), available)
            exhausted = True
        except _SupportSearchLimit:
            pass
        except KeyboardInterrupt:
            self.stop_reason = "interrupted"
        if exhausted:
            self.lower_bound = len(self.system.active)
        assert (
            self.system.c * self.system.R + self.system.d * self.system.S == self.system.target
        )
        return {
            "method": "exact separator branch-and-bound from note.tex",
            "objective": self.system.objective,
            "coefficient_field": self.system.coefficient_field,
            "coefficient_bound": None,
            "nonzero_relation_coefficients": _support_size(self.system.c),
            "nonzero_identities": len(self.system.active),
            "support_lower_bound": self.lower_bound,
            "residual_equations": int(self.residual_equations),
            "nodes": self.nodes,
            "pruned": dict(self.pruned),
            "search_exhausted": exhausted,
            "stop_reason": self.stop_reason,
            "minimality_assumed": False,
            "minimality_claimed": exhausted,
            "elapsed_seconds": builtins.round(time.monotonic() - self.started, 3),
        }


def minimum_support(R, S, target, c, d, steps=5000, seed=457, max_nodes=None, time_limit=None):
    """Minimize ||c||_0, exactly when the unrestricted search finishes.

    Limits are optional; without them the finite search is exhaustive.
    With a limit, the returned report explicitly distinguishes an exact
    feasible incumbent from a proved minimum. Interruption also returns
    the incumbent. The search may be exponential, as explained in note.tex.
    """
    system = SupportSystem(R, S, target, c, d)
    improve_support(system, steps=steps, seed=seed)
    search = MinimumSupportSearch(system, max_nodes=max_nodes, time_limit=time_limit)
    report = search.run()
    progress(
        "%s: %s identities; proved lower bound %s."
        % (
            "Minimum proved" if report["minimality_claimed"] else "Search unfinished",
            report["nonzero_relation_coefficients"],
            report["support_lower_bound"],
        )
    )
    return system.c, system.d, report


# ---------------------------------------------------------------------------
# 9. Original identities with coefficients in K
# ---------------------------------------------------------------------------


def _source_key(source):
    return json.dumps(json_native(source), separators=(",", ":"))


class KIdentitySystem:
    """Count each original identity with one coefficient a+b*beta only once.

    Pi=Re Av_U is QQ-linear, so Pi((a+b*beta)*I) is represented by the
    two columns Pi(I), Pi(beta*I). Computation in these two rational
    coordinates permits every coefficient in K, without an integer or
    size restriction. Identical spans of original substitutions are merged
    by exact elimination; the representative remains an original identity.
    """

    def __init__(self, base, catalog):
        self.base = base
        self.R, self.S, self.target = base.R, base.S, base.target
        self.groups, self.metadata = [], []
        self.row_group = {}
        spans, row_sets, rows = {}, {}, []
        for source, refs in catalog:
            indices = tuple(sorted({int(ref[0]) for ref in refs if ref is not None}))
            if not indices:
                continue
            if indices in row_sets:
                continue
            small = base.V.matrix_from_rows(indices)
            echelon = small.row_space().basis_matrix()
            if not echelon.nrows():
                continue
            key = tuple(tuple(row) for row in echelon)
            if key in spans:
                group = spans[key]
            else:
                group = len(self.groups)
                spans[key] = group
                candidates = [(h, int(ref[0]), QQ(ref[1])) for h, ref in enumerate(refs) if ref]
                projected = base.V.matrix_from_rows([i for _, i, _ in candidates])
                independent = projected.transpose().pivots()
                variables = []
                for position in independent:
                    h, i, factor = candidates[position]
                    variables.append(len(rows))
                    rows.append(base.V.row(i))
                    self.metadata.append((group, h, i, factor))
                self.groups.append({"source": source, "variables": variables})
            row_sets[indices] = group
            for i in indices:
                self.row_group.setdefault(i, group)
        self.V = matrix(QQ, len(rows), base.V.ncols(), rows)
        self.u = base.u
        self.active = ()
        self.z = vector(QQ, len(rows))
        self.c, self.d = base.c, base.d
        # One K identity supplies at most two of the normalized QQ rows.
        self.lower_bound = (base.lower_bound + 1) // 2
        chosen = {self.row_group[i] for i in base.c.nonzero_positions()}
        self.set_solution(*self.solve_groups(chosen))

    @property
    def identity_variables(self):
        return tuple(tuple(group["variables"]) for group in self.groups)

    objective = "number of original substitutions before Pi=Re Av_U, with S free"
    coefficient_field = "K=QQ(beta), represented by two rational coordinates per identity"

    def solve_groups(self, chosen):
        chosen = sorted(set(map(int, chosen)))
        indices = [i for g in chosen for i in self.groups[g]["variables"]]
        small = self.V.matrix_from_rows(indices).transpose().solve_right(self.u)
        z = vector(QQ, self.V.nrows(), dict(zip(indices, small)))
        c = vector(QQ, self.base.R.nrows())
        for value, (_, _, i, _) in zip(z, self.metadata):
            c[i] += value
        d = self.base.S.transpose().solve_right(self.base.target - c * self.base.R)
        assert c * self.base.R + d * self.base.S == self.base.target
        active = tuple(g for g in chosen if any(z[i] for i in self.groups[g]["variables"]))
        return active, z, c, d

    def set_solution(self, active, z, c, d):
        self.active, self.z, self.c, self.d = active, z, c, d

    def accept(self, chosen):
        if len(chosen) >= len(self.active):
            return False
        try:
            solution = self.solve_groups(chosen)
        except (ValueError, ArithmeticError):
            return False
        if len(solution[0]) >= len(self.active):
            return False
        self.set_solution(*solution)
        progress("Verified reduction using %s original identities over K." % len(self.active))
        return True

    def consider(self, c):
        """An older solution may be a better starting set of original identities."""
        chosen = {self.row_group[i] for i in c.nonzero_positions() if i in self.row_group}
        solution = self.solve_groups(chosen)
        if len(solution[0]) < len(self.active):
            self.set_solution(*solution)

    def identities(self):
        coefficients = [K(0) for _ in self.groups]
        for value, (group, h, _, factor) in zip(self.z, self.metadata):
            coefficients[group] += value / factor * (K(1) if h == 0 else beta)
        return [
            {
                "source": json_native(self.groups[g]["source"]),
                "coefficient": k_json(coefficients[g]),
            }
            for g in self.active
        ]


def improve_K_support(system, steps=5000, seed=912):
    """Exchange elimination pivots, scoring whole K identities together.

    A group disappears only if both of its coefficient coordinates become
    zero. Modular arithmetic proposes supports; exact QQ elimination then
    certifies the K coefficients and every original equation. Random starts
    and temporary increases explore further supports. No optimality claim
    is inferred from this heuristic.
    """
    if steps <= 0 or not system.active:
        return
    import numpy as np

    prime = int(2147483647)
    rng = np.random.default_rng(int(seed))
    n, rank = map(int, system.V.dimensions())
    count = len(system.groups)
    variable_group = np.array([item[0] for item in system.metadata], dtype=int)
    order = list(map(int, system.z.nonzero_positions()))
    order += [i for i in range(n) if not system.z[i]]
    try:
        V = system.V.change_ring(GF(prime))
        target = vector(V.base_ring(), system.u)
        basis = [order[j] for j in V.matrix_from_rows(order).transpose().pivots()]
        if len(basis) != rank or rank == n:
            return
        inverse = V.matrix_from_rows(basis).inverse()
    except (ValueError, ArithmeticError, ZeroDivisionError):
        return
    tableau = np.asarray(V * inverse, dtype=np.int64)
    coefficients = np.asarray(target * inverse, dtype=np.int64)
    best_basis = (tableau.copy(), coefficients.copy(), basis[:])
    seen = set()
    last_update = time.monotonic()
    for step in range(int(steps)):
        slots = np.full((count, int(2)), rank, dtype=int)
        for k, i in enumerate(basis):
            g = variable_group[i]
            slots[g, 0 if slots[g, 0] == rank else 1] = k
        values = np.r_[coefficients, np.int64(0)]
        extended = np.c_[tableau, np.zeros(n, dtype=np.int64)]
        active = np.any(values[slots] != 0, axis=1)
        active_groups, inactive_groups = np.flatnonzero(active), np.flatnonzero(~active)
        inverses = np.array(
            [pow(int(a), prime - 2, prime) if a else 0 for a in values], dtype=np.int64
        )
        first, second = slots[active_groups].transpose().copy()
        swap = values[first] == 0
        first, second = np.where(swap, second, first), np.where(swap, first, second)
        ratios = (extended[:, first] * inverses[first]) % prime
        partner = (extended[:, second] * inverses[second]) % prime
        disappears = np.where(values[second] != 0, ratios == partner, extended[:, second] == 0)
        cancellation = np.where(disappears, ratios, 0)
        active_index = np.full(count, -1, dtype=int)
        active_index[active_groups] = np.arange(len(active_groups))
        entering_active = np.flatnonzero(active[variable_group])
        # The entering variable keeps its own group active.
        cancellation[entering_active, active_index[variable_group[entering_active]]] = 0
        new_groups = np.any(extended[:, slots[inactive_groups]] != 0, axis=2)
        growth = new_groups.sum(axis=1)
        inactive_index = np.full(count, -1, dtype=int)
        inactive_index[inactive_groups] = np.arange(len(inactive_groups))
        entering_inactive = np.flatnonzero(~active[variable_group])
        growth[entering_inactive] += ~new_groups[
            entering_inactive, inactive_index[variable_group[entering_inactive]]
        ]
        ordered = np.sort(cancellation, axis=1)
        repeats = np.zeros(n, dtype=int)
        chosen_ratio = np.zeros(n, dtype=np.int64)
        length = np.zeros(n, dtype=int)
        previous = np.zeros(n, dtype=np.int64)
        for j in range(ordered.shape[1]):
            value = ordered[:, j]
            length = np.where(
                (value == previous) & (value != 0), length + 1, (value != 0).astype(int)
            )
            chosen_ratio = np.where(length > repeats, value, chosen_ratio)
            repeats = np.maximum(repeats, length)
            previous = value
        all_ratios = (tableau * inverses[:rank]) % prime
        admissible = np.any(all_ratios != 0, axis=1)
        first_ratio = all_ratios[np.arange(n), np.argmax(all_ratios != 0, axis=1)]
        chosen_ratio = np.where(repeats == 0, first_ratio, chosen_ratio)
        cost = growth - repeats
        outside = np.ones(n, dtype=bool)
        outside[np.asarray(basis, dtype=int)] = False
        excluded = int(count + 1)
        cost[~outside | ~admissible] = excluded
        zero_pivots = np.flatnonzero(
            outside & np.any(tableau[:, coefficients == 0] != 0, axis=1)
        )
        if cost.min() >= 0 and len(zero_pivots) and rng.random() < 0.2:
            i = int(rng.choice(zero_pivots))
            positions = np.flatnonzero((coefficients == 0) & (tableau[i] != 0))
        else:
            if cost.min() == excluded:
                break
            allowance = 2 if 490 <= step % 1000 < 500 else 0
            choices = np.flatnonzero((cost <= cost.min() + allowance) & outside & admissible)
            i = int(rng.choice(choices))
            positions = np.flatnonzero((coefficients != 0) & (all_ratios[i] == chosen_ratio[i]))
        j = int(rng.choice(positions))
        pivot_inverse = pow(int(tableau[i, j]), prime - 2, prime)
        column = tableau[:, j].copy()
        row = (tableau[i] * pivot_inverse) % prime
        tableau = (tableau - column[:, None] * row[None, :]) % prime
        tableau[:, j] = (column * pivot_inverse) % prime
        value = int(coefficients[j])
        coefficients = (coefficients - value * row) % prime
        coefficients[j] = value * pivot_inverse % prime
        basis[j] = i
        chosen = tuple(
            sorted({int(variable_group[basis[k]]) for k in np.flatnonzero(coefficients)})
        )
        if len(chosen) < len(system.active) and chosen not in seen:
            seen.add(chosen)
            if system.accept(chosen):
                best_basis = (tableau.copy(), coefficients.copy(), basis[:])
        if step % 2000 == 1999:
            current = sorted(
                {int(variable_group[best_basis[2][k]]) for k in np.flatnonzero(best_basis[1])}
            )
            if step % 4000 == 1999:
                keep = rng.choice(current, size=int(max(0, len(current) - 12)), replace=False)
                prefix = [i for g in keep for i in system.groups[g]["variables"]]
                order = prefix + [i for i in rng.permutation(n) if i not in prefix]
            else:
                order = list(range(n))
            order = list(map(int, order))
            basis = [order[j] for j in V.matrix_from_rows(order).transpose().pivots()]
            inverse = V.matrix_from_rows(basis).inverse()
            tableau = np.asarray(V * inverse, dtype=np.int64)
            coefficients = np.asarray(target * inverse, dtype=np.int64)
        if time.monotonic() - last_update >= 20:
            progress(
                "K support search %s/%s, best %s original identities."
                % (step + 1, steps, len(system.active))
            )
            last_update = time.monotonic()


def reconstruct_K_certificate(
    registry, quotients, singles, original_target, S_matrix, target, c, d, identities
):
    """Lift the actual K-weighted original substitutions, including aliases."""
    assert c * registry.R + d * S_matrix == target
    sources = {_source_key(source): (source, refs) for source, refs in registry.catalog}
    residual = dict(original_target)
    for coefficient, row in zip(d, singles):
        combine(residual, row, -coefficient)
    for count, item in enumerate(identities, 1):
        source, refs = sources[_source_key(item["source"])]
        a, b = map(QQ, item["coefficient"])
        coefficient = a + b * beta
        expression = registry.expand_source(source)
        row = average_and_real({key: coefficient * value for key, value in expression.items()})
        expected = vector(QQ, registry.R.ncols())
        for scalar, ref in zip((a, b), refs):
            if ref is not None:
                expected += scalar * ref[1] * registry.R[ref[0]]
        assert vector(QQ, registry.R.ncols(), registry.coordinates.encode(row)) == expected
        combine(residual, row, -1)
        if count % 25 == 0:
            progress(
                "Reconstructed %s/%s original identities with K coefficients."
                % (count, len(identities))
            )
    assert not any(
        key[0] == "W" for key in residual
    ), "A graph term survived the K reconstruction"
    assert not registry.coordinates.encode(residual)
    lower = lift_remaining_products(residual, quotients)
    progress(
        "Exact K reconstruction passed, %s identities and %s lower-identity terms."
        % (len(identities), len(lower))
    )
    return {
        "active_K_identities": len(identities),
        "active_relation_coefficients": _support_size(c),
        "single_identity_lift": lower,
        "residual_before_single_identities": [
            {"monomial": json_native(key), "coefficient": k_json(value)}
            for key, value in sorted(residual.items(), key=lambda item: repr(item[0]))
        ],
        "all_original_columns_verified": True,
    }


# ---------------------------------------------------------------------------
# 10. Theta identity and final normalization
# ---------------------------------------------------------------------------


def _eta_form(precision):
    """Build f15 and verify eta-quotient modularity, including cusp orders."""
    PS = PowerSeriesRing(QQ, "q", default_prec=precision)
    q = PS.gen()
    f = PS(0)
    eta_checks = []
    for a, b in ((3, 5), (1, 15)):
        exponents = {ZZ(a): ZZ(3), ZZ(b): ZZ(3)}
        # Eta-quotient modularity criterion at level 15, including cusps.
        assert sum(t * r for t, r in exponents.items()) % 24 == 0
        assert sum((15 // t) * r for t, r in exponents.items()) % 24 == 0
        cusp_orders = []
        for c in ZZ(15).divisors():
            order = (
                QQ(15)
                / 24
                * sum(
                    QQ(c.gcd(t) ** 2) * r / (c.gcd(15 // c) * c * t)
                    for t, r in exponents.items()
                )
            )
            assert order > 0
            cusp_orders.append(str(order))
        character_parameter = -prod(t**r for t, r in exponents.items())
        assert all(
            kronecker_symbol(character_parameter, n) == kronecker_symbol(-15, n)
            for n in range(1, 60)
            if ZZ(n).gcd(60) == 1
        )
        term = q ** int(sum(t * r for t, r in exponents.items()) // 24)
        for t, r in exponents.items():
            for n in range(1, precision):
                if t * n < precision:
                    term *= (1 - q ** int(t * n)) ** int(r)
        f += term
        eta_checks.append({"eta_arguments": [int(a), int(b)], "cusp_orders": cusp_orders})
    return f, eta_checks


def _theta_sum(precision):
    """Build Theta1+Theta2 and check the two harmonic quadratic forms."""
    theta = [QQ(0)] * precision
    bound = isqrt(precision) + 1
    for m, n in itertools.product(range(-bound, bound + 1), repeat=2):
        e = n * n + 15 * m * m
        if 0 < e < precision:
            theta[e] += QQ(n * n - 15 * m * m) / 2
        e = 3 * m * m + 5 * n * n
        if 0 < e < precision:
            theta[e] += QQ(5 * n * n - 3 * m * m) / 2
    # The two even Gram matrices have level 60 and discriminant character
    # chi_-15. Their degree-two polynomials are harmonic for these forms.
    for entries in ((2, 30), (6, 10)):
        assert all(60 % entry == 0 and (60 // entry) % 2 == 0 for entry in entries)
    assert QQ(2) - QQ(30) / 15 == 0 and QQ(10) / 5 - QQ(6) / 3 == 0
    return theta


def theta_and_normalization(d):
    """A Sturm certificate and exact Mellin/trace/normalization arithmetic."""
    level, weight = ZZ(60), ZZ(3)
    sturm = ZZ(weight * Gamma0(level).index() // 12)
    assert sturm == 36
    precision = int(sturm + 1)
    f, eta_checks = _eta_form(precision)
    q = f.parent().gen()
    theta = _theta_sum(precision)
    oldform = f - f(q=q**2) + 8 * f(q=q**4)
    assert all(theta[n] == oldform[n] for n in range(precision))
    mellin_factor = 1 - QQ(1) / 2**4 + QQ(8) / 4**4
    assert mellin_factor == QQ(31) / 32
    # L = [-C42(0;rho)/6750 + C42(0;3rho)/250] / mellin_factor,
    # and 3*C42(0;3rho) = C42(0;rho)+2*C42((0,1/3);rho).
    L_coefficients = (
        (-QQ(1) / 6750 + QQ(1) / 750) / mellin_factor,
        (QQ(2) / 750) / mellin_factor,
    )
    full_single = tuple(QQ(16) / 15 * QQ(1) / 32 * c for c in d)
    N_over_L = full_single[0] / L_coefficients[0]
    assert full_single[1] == N_over_L * L_coefficients[1], (
        "The surviving singles do not give the required L-value",
        full_single,
    )
    m4_factor = QQ(18) / 15 * N_over_L  # coefficient of sqrt(15)/pi^5
    assert m4_factor == QQ(675) / 16
    # Direct coefficient identities also certify the two rectangular
    # lattice changes of variables in the Mellin step.
    P = PolynomialRing(QQ, names=("m", "n"))
    m, n = P.gens()
    assert -QQ(15) ** 3 / 6750 * (15 * m * m - n * n) == (n * n - 15 * m * m) / 2
    assert QQ(5) ** 3 / 250 * (5 * n * n - 3 * m * m) == (5 * n * n - 3 * m * m) / 2
    return {
        "theta_identity": "Theta1+Theta2=f15(z)-f15(2z)+8*f15(4z)",
        "sturm_bound": int(sturm),
        "coefficients_checked_through": precision - 1,
        "eta_modularity_checks": eta_checks,
        "theta_modularity_input": "harmonic theta theorem for Gram matrices diag(2,30), diag(6,10)",
        "Mellin_parameter": 4,
        "Mellin_oldform_factor": str(mellin_factor),
        "P_single_coefficients": list(map(str, d)),
        "N_full_single_coefficients": list(map(str, full_single)),
        "L_full_single_coefficients": list(map(str, L_coefficients)),
        "N_over_L": str(N_over_L),
        "m4_coefficient_of_sqrt15_over_pi5": str(m4_factor),
        "result": "m(1+x1+x2+x3+x4) = 675*sqrt(15)/(16*pi^5) * L(f15,4)",
    }


# ---------------------------------------------------------------------------
# 11. Solution files and entry points
# ---------------------------------------------------------------------------


def _write_json(path, value):
    """Write UTF-8 JSON with a final newline."""
    path.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")


def _solution_json(c, d):
    """Store one solution, with zero-based row indices for nonzero c entries."""
    return {
        "relation_coefficients": {str(i): str(value) for i, value in enumerate(c) if value},
        "single_coefficients": list(map(str, d)),
    }


def _solution_vector(values, length):
    """Read an exact coefficient vector from a sparse map or a full list."""
    if isinstance(values, dict):
        entries = {ZZ(index): QQ(value) for index, value in values.items()}
        if len(entries) != len(values) or any(i < 0 or i >= length for i in entries):
            raise ValueError("Invalid coefficient row indices")
        return vector(QQ, length, entries)
    if not isinstance(values, list) or len(values) != length:
        raise ValueError("Wrong number of solution coefficients")
    return vector(QQ, [QQ(value) for value in values])


def _solution_records(saved):
    """A single legacy record and a nonempty list of solutions are accepted."""
    records = saved if isinstance(saved, list) else [saved]
    if not records or not all(isinstance(record, dict) for record in records):
        raise ValueError("Expected a solution or a nonempty list of solutions")
    return records


def _read_solution(saved, problem):
    """Read a compact solution or an older full certificate for exact checking."""
    if "schema" in saved or "problem" in saved:
        # Full legacy certificates must match the regenerated ansatz too.
        assert (
            saved["schema"] == 1 and saved["problem"] == problem
        ), "Saved problem differs from regenerated identities"
    elif set(saved) not in (
        {"relation_coefficients", "single_coefficients"},
        {"K_identities", "single_coefficients"},
    ):
        raise ValueError(
            "Expected relation coefficients or K identities, and single coefficients"
        )
    if "K_identities" in saved:
        sources = {
            _source_key(item["source"]): item["projections"]
            for item in problem["substitution_catalog"]
        }
        c = vector(QQ, problem["R"]["shape"][0])
        seen = set()
        if not isinstance(saved["K_identities"], list):
            raise ValueError("K_identities must be a list of original substitutions")
        for item in saved["K_identities"]:
            if not isinstance(item, dict) or set(item) != {"source", "coefficient"}:
                raise ValueError("Each K identity needs a source and a coefficient [a,b]")
            key = _source_key(item["source"])
            if key not in sources or key in seen:
                raise ValueError("Unknown or repeated K identity source")
            seen.add(key)
            a, b = _solution_vector(item["coefficient"], 2)
            if not (a or b):
                raise ValueError("Zero K coefficients should be omitted")
            for scalar, ref in zip((a, b), sources[key]):
                if ref is not None:
                    c[ref[0]] += scalar * QQ(ref[1])
        if "relation_coefficients" in saved:
            assert c == _solution_vector(
                saved["relation_coefficients"], len(c)
            ), "Saved projected coefficients differ from the original K identities"
    else:
        c = _solution_vector(saved["relation_coefficients"], problem["R"]["shape"][0])
    d = _solution_vector(saved["single_coefficients"], problem["S"]["shape"][0])
    # Neither format is trusted until every original formal column is checked.
    return saved, c, d


def _load_certificate(path, problem, solution_index=0):
    records = _solution_records(json.loads(Path(path).read_text(encoding="utf-8")))
    if solution_index < 0 or solution_index >= len(records):
        raise ValueError("Solution index is outside the saved list")
    return _read_solution(records[solution_index], problem)


def _append_solution(path, c, d, K_identities=None):
    """Keep existing records unchanged and append a distinct solution atomically."""
    record = (
        _solution_json(c, d)
        if K_identities is None
        else {"K_identities": K_identities, "single_coefficients": list(map(str, d))}
    )
    if path.exists():
        records = _solution_records(json.loads(path.read_text(encoding="utf-8")))
        for saved in records:
            if record == saved:
                return len(records)
            if K_identities is None and "K_identities" not in saved:
                old_c = _solution_vector(saved["relation_coefficients"], len(c))
                old_d = _solution_vector(saved["single_coefficients"], len(d))
                if old_c == c and old_d == d:
                    return len(records)
        records.append(record)
        value = records
    else:
        value = record
    temporary = path.with_name(path.name + ".tmp")
    _write_json(temporary, value)
    temporary.replace(path)
    return len(value) if isinstance(value, list) else 1


def solve_m4(
    output_path=DEFAULT_CERTIFICATE,
    verify_path=None,
    exact_only=False,
    minimal=False,
    steps=5000,
    seed=457,
    max_nodes=None,
    time_limit=None,
    solution_index=0,
    over_K=False,
):
    """Generate, solve and certify the finite ansatz.

    With verify_path, independently rebuild the problem and check its saved
    coefficients without solving or writing output. Otherwise output_path
    selects the compact solution JSON, or None disables file output. Existing
    solutions are preserved. solution_index selects a saved solution, with
    the original at index 0. minimal enables the support objective in note.tex;
    steps controls optional basis-exchange improvement, while max_nodes and
    time_limit limit only the subsequent exact branch-and-bound search. The
    return value contains the full verification report. exact_only skips
    modular pivot selection but still uses exact rational elimination.
    over_K groups the two projections of each original identity under one
    coefficient a+b*beta. It searches for a smaller support, and minimal
    also runs the exact grouped branch-and-bound. Saved K solutions are
    recognized automatically in verification mode.
    """
    started = time.monotonic()
    output = None if output_path is None else Path(output_path)
    K_identities = None
    registry, quotients, singles, original_target, S_matrix, target, problem = build_system()
    if verify_path is None:
        c, d, solve_info = exact_solve(registry.R, S_matrix, target, exact_only=exact_only)
        if minimal or over_K:
            candidates = []
            if output is not None and output.exists():
                records = _solution_records(json.loads(output.read_text(encoding="utf-8")))
                for record in records:
                    _, old_c, old_d = _read_solution(record, problem)
                    assert old_c * registry.R + old_d * S_matrix == target
                    candidates.append(old_c)
                    if _support_size(old_c) < _support_size(c):
                        c, d = old_c, old_d
        if over_K:
            grouped = KIdentitySystem(
                SupportSystem(registry.R, S_matrix, target, c, d), registry.catalog
            )
            for candidate in candidates:
                grouped.consider(candidate)
            progress(
                "K catalogue has %s distinct identity spans and %s rational variables."
                % (len(grouped.groups), grouped.V.nrows())
            )
            improve_K_support(grouped, steps=0 if exact_only else steps, seed=seed)
            solve_info = {
                "method": "grouped basis exchanges with exact reconstruction",
                "objective": grouped.objective,
                "coefficient_field": grouped.coefficient_field,
                "coefficient_bound": None,
                "support_lower_bound": grouped.lower_bound,
                "minimality_assumed": False,
                "minimality_claimed": False,
            }
            if minimal:
                solve_info = MinimumSupportSearch(
                    grouped, max_nodes=max_nodes, time_limit=time_limit
                ).run()
                progress(
                    "%s, K identity lower bound %s."
                    % (
                        (
                            "Minimum proved"
                            if solve_info["minimality_claimed"]
                            else "Search unfinished"
                        ),
                        solve_info["support_lower_bound"],
                    )
                )
            c, d, K_identities = grouped.c, grouped.d, grouped.identities()
            solve_info.update(
                {
                    "nonzero_identities": len(K_identities),
                    "identity_families": dict(
                        Counter(item["source"][0] for item in K_identities)
                    ),
                    "nonzero_relation_coefficients": _support_size(c),
                }
            )
            progress(
                "K solution uses %s original identities, %s."
                % (len(K_identities), solve_info["identity_families"])
            )
        elif minimal:
            c, d, solve_info = minimum_support(
                registry.R,
                S_matrix,
                target,
                c,
                d,
                steps=0 if exact_only else steps,
                seed=seed,
                max_nodes=max_nodes,
                time_limit=time_limit,
            )
    else:
        saved, c, d = _load_certificate(verify_path, problem, solution_index=solution_index)
        K_identities = saved.get("K_identities")
        solve_info = {
            "method": "independently regenerated certificate verification",
            "minimality_assumed": False,
            "minimality_claimed": False,
        }
    ranks = rank_certificate(registry.R, S_matrix, target)
    assert ranks["single_coefficients"] == list(map(str, d))
    reconstruction_args = (
        registry,
        quotients,
        singles,
        original_target,
        S_matrix,
        target,
        c,
        d,
    )
    reconstruction = (
        reconstruct_certificate(*reconstruction_args)
        if K_identities is None
        else reconstruct_K_certificate(*reconstruction_args, K_identities)
    )
    normalization = theta_and_normalization(d)
    if verify_path is not None and "problem" in saved:
        assert saved["reconstruction"] == reconstruction, "Saved lower-identity lift differs"
        assert saved["normalization"] == normalization, "Saved theta or normalization differs"
        # Older schema-1 certificates predate the explicit rank record.
        if "rank_certificate" in saved:
            assert saved["rank_certificate"] == ranks, "Saved rank certificate differs"
    digest = hashlib.sha256(
        json.dumps(problem, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()
    result = {
        "schema": 1,
        "passed": True,
        "sage_version": sage_version,
        "scope": "Complete finite (4,2) four-line ansatz on Section 6's 48-point group A",
        "analytic_input": [
            "character-sum/distribution lemmas",
            "completed reflection identity",
            "origin logarithmic asymptotics",
            "character summation of rational identities",
            "even-lattice transfer",
            "harmonic theta modularity and Mellin transform",
        ],
        "problem_sha256": digest,
        "problem": problem,
        "catalog_counts": {str(key): int(value) for key, value in registry.counts.items()},
        "solver": solve_info,
        "rank_certificate": ranks,
        "relation_coefficients": list(map(str, c)),
        "single_coefficients": list(map(str, d)),
        "reconstruction": reconstruction,
        "normalization": normalization,
        "elapsed_seconds": builtins.round(time.monotonic() - started, 3),
    }
    if K_identities is not None:
        result["K_identities"] = K_identities
    result = json_native(result)
    if verify_path is None and output is not None:
        output.parent.mkdir(parents=True, exist_ok=True)
        count = _append_solution(output, c, d, K_identities=K_identities)
    progress("P = (%s)*(C42+(0)+C42+(1/2)) + (%s)*(C42+(1/6)+C42+(2/3))" % tuple(d))
    progress("PASS: " + normalization["result"])
    if verify_path is None and output is not None:
        progress("%s saved solution(s): %s. Existing solutions preserved." % (count, output))
    progress("Elapsed: %.3f seconds." % result["elapsed_seconds"])
    return result


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("--output", default=DEFAULT_CERTIFICATE, help="output solution JSON")
    parser.add_argument(
        "--derive-target", action="store_true",
        help="reconstruct and check the Section 3.4 coefficient table, then exit without writing files",
    )
    parser.add_argument(
        "--verify",
        help="rebuild every identity and verify this solution without solving or overwriting it",
    )
    parser.add_argument(
        "--exact-only",
        action="store_true",
        help="use exact elimination without modular pivot acceleration",
    )
    parser.add_argument(
        "--minimal", action="store_true", help="run exact minimum-support branch-and-bound"
    )
    parser.add_argument(
        "--over-K", action="store_true", help="count original identities with coefficients in K"
    )
    parser.add_argument("--steps", type=int, default=5000, help="incumbent improvement steps")
    parser.add_argument(
        "--seed", type=int, default=457, help="reproducible incumbent search seed"
    )
    parser.add_argument("--max-nodes", type=int, help="optional exact search node limit")
    parser.add_argument(
        "--time-limit", type=float, help="optional exact search limit in seconds"
    )
    parser.add_argument(
        "--solution-index", type=int, default=0, help="saved solution to verify, from 0"
    )
    args = parser.parse_args()
    if args.derive_target:
        print(json.dumps(derive_target_coefficients(), indent=2))
        return
    solve_m4(
        output_path=args.output,
        verify_path=args.verify,
        exact_only=args.exact_only,
        minimal=args.minimal,
        steps=args.steps,
        seed=args.seed,
        max_nodes=args.max_nodes,
        time_limit=args.time_limit,
        solution_index=args.solution_index,
        over_K=args.over_K,
    )


# Loading this file in Sage defines solve_m4() without starting a computation.
if __name__ in ("__main__", "sage.all") and Path(sys.argv[0]).name in (
    "solve-m4.sage",
    "solve-m4.sage.py",
):
    main()
