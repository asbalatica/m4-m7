"""Exact verification of the two elliptic moment identities in m7-dual.tex.

Run with Python 3.10 or newer. python-flint is optional and only speeds up
rational arithmetic. All indices in zeta words use decreasing summation order.
"""
from functools import cache
from itertools import combinations, product
from math import comb, factorial as fac, prod
from pathlib import Path

try:
    from flint import fmpq as Q
except ImportError:
    from fractions import Fraction as Q

ONE = Q(1)
UNIT = {(): ONE}


def add(out, key, value):
    if value:
        out[key] = out.get(key, 0) + value
        if not out[key]:
            del out[key]


def accumulate(out, terms, factor=ONE):
    for key, value in terms.items():
        add(out, key, value * factor)


def multiply(a, b):
    out = {}
    for m, x in a.items():
        for n, y in b.items():
            add(out, tuple(sorted(m + n)), x * y)
    return out


@cache
def B(n):
    return -sum(comb(n + 1, j) * B(j) for j in range(n)) / (n + 1) if n else ONE


@cache
def bernoulli(n, x):
    return sum(comb(n, j) * B(j) * x**(n-j) for j in range(n+1))


@cache
def beta(s):
    return tuple(B(s-j) / (fac(s-j)*fac(j)) for j in range(s+1))


# Elliptic slots are (weight, monomial degree, slot number). Slot zero
# denotes the origin. A fixed letter (h,b,a,r) has shift x_b - x_a.
def integrate_slot(state, j):
    power = state[j][1] + 1
    rest = state[:j] + state[j+1:]
    for i, sign in ((j, 1), (j-1, -1)):
        if i < 0:
            continue
        out = list(rest)
        if i < len(rest):
            k, d, a = rest[i]
            out[i] = (k, d+power, a)
        yield tuple(out), Q(sign, power)


@cache
def at_infinity(state):
    if not state:
        return UNIT
    k, d, a = state[0]
    if k == 1:
        assert len(state) == 1
        # Expand t^d in beta_s, then use the single-slot identity.
        return {((s+1, a, 0, s),): Q(comb(d, s-1)) for s in range(1, d+1)}
    out = {}
    if B(k):
        for rest, c in integrate_slot(state, 0):
            accumulate(out, at_infinity(rest), c * B(k)/k)
    return out


def derivative(state):
    # Each result is (fixed letter or None, new state, coefficient).
    k, d, a = state[-1]
    yield (k+1, a, 0), state[:-1], ONE
    k, d, a = state[0]
    if d == 0:
        yield (k+1, a, 0), state[1:], -ONE
    for j, (k, d, a) in enumerate(state):
        if d:
            yield None, state[:j]+((k+1, d-1, a),)+state[j+1:], -Q(d)
    for j, ((p, d, a), (q, e, b)) in enumerate(zip(state, state[1:])):
        K = p+q+1

        def merged(h, slot):
            return state[:j]+((h, d+e, slot),)+state[j+2:]

        factor = Q((-1)**p * fac(p-1) * fac(q-1), fac(K-2))
        for rest, c in integrate_slot(merged(0, a), j):
            yield (K, b, a), rest, c*factor
        yield None, merged(K, a), Q(1, q*(q+1))
        yield None, merged(K, b), -Q(1, p*(p+1))
        for h in range(2, max(p, q)+2):
            if h <= p+1:
                yield (h, b, a), merged(K-h, b), Q((-1)**h * comb(p-1, h-2))
            if h <= q+1:
                yield (h, b, a), merged(K-h, a), -Q(comb(q-1, h-2))


@cache
def tails(state):
    # Keys are (onefold constant word, power of tau, ordered tail).
    out = {(c, 0, ()): v for c, v in at_infinity(state).items()}
    if state:
        for fixed, rest, c in derivative(state):
            for (cot, p, w), v in tails(rest).items():
                if fixed:
                    add(out, (cot, 0, (fixed+(p+1,),)+w), -c*v)
                else:
                    add(out, (cot, p+1, w), c*v/(p+1))
                    if w:
                        h, a, b, r = w[0]
                        add(out, (cot, 0, ((h, a, b, r+p+1),)+w[1:]), -c*v/(p+1))
    return out


@cache
def template(k, s):
    out = {}
    for degrees in product(*(range(t+1) for t in s)):
        f = prod(beta(t)[d] for t, d in zip(s, degrees))
        if f:
            state = tuple((h, d, j) for j, (h, d) in enumerate(zip(k, degrees), 1))
            accumulate(out, tails(state), f)
    return out


def specialise(w, x):
    sign, out = 1, []
    for h, a, b, r in w:
        u = (x[a]-x[b]) % 6
        if h % 2:
            if u in (0, 3):
                return 0, ()
            if u > 3:
                sign = -sign
        out.append((h, min(u, 6-u), r))
    return sign, tuple(out)


@cache
def finite_part(w, p):
    if not p:
        return ONE, w
    for j, (h, a, r) in enumerate(w, 1):
        p -= h-r
        if p < 0:
            return 0, ()
        if not p:
            gap, c = 0, ONE
            for k, b, s in reversed(w[:j]):
                gap += k-s
                c *= (-1)**k * bernoulli(k, Q(b, 6)) / (k*gap)
            return c, w[j:]
    return 0, ()


def modular_side(rows):
    combined = {}
    for k, s, shifts, coeff in rows:
        x = (0,)+shifts
        for (cot, p, w), v in template(k, s).items():
            a, word = specialise(w, x)
            b, const = specialise(cot, x)
            if a*b:
                add(combined, (const, p, word), coeff*v*a*b)
    out = {}
    for (const, p, word), v in combined.items():
        # The m=2 diagonal bracket at zero has cancelled at this point.
        assert all(1 <= r < h and (h, a) != (2, 0) for h, a, r in word+const)
        c, suffix = finite_part(word, p)
        add(out, (const, suffix), v*c)
    return out


# The symbol (j,) stands for i*zeta(j)/pi^j. Leave gap-one periods
# formal until the modular words have been combined and shuffled.
@cache
def single(h, a, r):
    k = h-r
    assert k >= 1
    if k == 1:
        return {((h, a, r),): ONE}
    t = Q((-a) % 6, 6)
    jump = bernoulli(r, t) + (-1)**k * bernoulli(r, 1-Q(a, 6))
    if k % 2 == 0:
        return {(): -B(k)*jump/(2*k*r)} if jump else {}
    v = (-1)**((k-1)//2)*fac(k-1)*jump/(2**k*r)
    return {((k,),): v} if v else {}


def scalar_values(poly):
    out = {}
    for factors, c in poly.items():
        if not factors:
            add(out, (), c)
            continue
        assert len(factors) == 1
        f, = factors
        if len(f) == 1:
            add(out, f, c)
            continue
        h, a, r = f
        if f == (2, 1, 1):  # log(2 sin(pi/6)) = 0
            continue
        assert r in (3, 5) and h == r+1
        u, v = Q(2)**(1-r), Q(3)**(1-r)
        cosine = (ONE, (1-u)*(1-v)/2, (v-1)/2, u-1)[a]
        add(out, (r,), c * (-1)**((r-1)//2)*fac(r-1)*cosine/2**r)
    return out


def collect(rows, n):
    triples, doubles, scalars = {}, {}, {}
    for (cot, w), v in modular_side(rows).items():
        c = single(*cot[0]) if cot else UNIT
        if len(w) == 3:
            assert not cot
            add(triples, w, v)
        elif len(w) == 2:
            x, y = w
            if x != y:
                add(doubles, (cot, tuple(sorted(w))), v if x < y else -v)
            if x >= y:
                term = multiply(c, multiply(single(*x), single(*y)))
                accumulate(scalars, term, v/2 if x == y else v)
        else:
            accumulate(scalars, multiply(c, single(*w[0])) if w else c, v)
    b = (1, -3, 3, -1)
    assert triples == {((2, a, 1), (4, j, n), (4, k, n)): Q(3*b[j]*b[k], 4)
                       for a, j, k in product((1, 3), range(4), range(4))}
    assert doubles == {((), ((4, 2, r), (6, a, 2*n+1-r))): Q(-3*c*sign, 4*n)
                       for a, c in ((1, 3), (3, 1)) for r, sign in ((1, 1), (n+1, -1))}
    return scalar_values(scalars)


# Independently evaluate the cusp at zero. A monomial is a sorted tuple
# of zeta words. Keep these formal until the total weight has been selected.
@cache
def block(d):
    if not d:
        return UNIT
    if d[0] == 1:
        # The only pole is internal. Use the same scaled cutoff on both
        # sides, so the log-free part of the single divergent integral is 0.
        assert 1 not in d[1:]
        out = {}
        for j in range(1, len(d)):
            accumulate(out, block(d[1:j+1]+(1,)+d[j+1:]), -ONE)
        return out
    poly = {(0,)*len(d): ONE}
    for i, h in enumerate(d):
        for _ in range(h-1):
            new = {}
            for powers, v in poly.items():
                for j in range(i+1):
                    add(new, powers[:j]+(powers[j]+1,)+powers[j+1:], v)
            poly = new
    return {(tuple(p+1 for p in powers),): c*prod(map(fac, powers))
            for powers, c in poly.items()}


@cache
def gap(j, slots):
    # Ordinary polynomial integral over L < t1 < ... < tr < U
    # within the j-th open sixth. Keys are exponents of L and U.
    if not slots:
        return {(0, 0): ONE}
    k, s, a = slots[-1]
    shift = Q(a, 6) - (a+j)//6
    poly = {}
    for i, v in enumerate(beta(s)):
        for h in range(k+1):
            add(poly, i+h, v*comb(k, h)*bernoulli(k-h, shift)/k)
    out = {}
    for (l, r), v in gap(j, slots[:-1]).items():
        for h, c in poly.items():
            m = r+h+1
            add(out, (l, m), v*c/m)
            add(out, (l+m, 0), -v*c/m)
    return out


@cache
def translate(center, sign, degree):
    return tuple(comb(degree, d)*Q(center, 6)**(degree-d)*sign**d
                 for d in range(degree+1 if sign else 1))


def fibre(j, slots, chosen, centers, sides, limit):
    # Multiply polynomials in the distances from the chosen endpoints.
    m = len(chosen)
    poly = {(0,)*m: ONE}

    def factor(left, right, terms):
        nonlocal poly
        delta = {}
        for (p, q), c in terms.items():
            for a, u in enumerate(translate(centers[left], sides[left], p)):
                for b, v in enumerate(translate(centers[right], sides[right], q)):
                    if a+b <= limit:
                        powers = [0]*(m+2)
                        powers[left] += a
                        powers[right] += b
                        add(delta, tuple(powers[1:-1]), c*u*v)
        new = {}
        for e, u in poly.items():
            for d, v in delta.items():
                if sum(e)+sum(d) <= limit:
                    add(new, tuple(a+b for a, b in zip(e, d)), u*v)
        poly = new

    for i, pos in enumerate(chosen, 1):
        factor(i, i, {(p, 0): v for p, v in enumerate(beta(slots[pos][1]))})
    boundaries = (-1,)+chosen+(len(slots),)
    for i, (lo, hi) in enumerate(zip(boundaries, boundaries[1:])):
        if hi > lo+1:
            factor(i, i+1, gap(j, slots[lo+1:hi]))
    return poly


@cache
def segment(j, slots, W):
    if not slots:
        return UNIT
    out = {}
    for m in range(len(slots)+1):
        for chosen in combinations(range(len(slots)), m):
            ends = tuple((-slots[i][2]-j) % 6 for i in chosen)
            if any(u > 1 for u in ends) or ends != tuple(sorted(ends)):
                continue
            centers = (j,)+tuple(j+u for u in ends)+(j+1,)
            sides = (0,)+tuple(1-2*u for u in ends)+(0,)
            k = tuple(slots[i][0] for i in chosen)
            sign = (-1)**m * prod(s**h for s, h in zip(sides[1:-1], k))
            split = ends.count(0)
            for powers, c in fibre(j, slots, chosen, centers, sides, W-sum(k)).items():
                d = tuple(h+p for h, p in zip(k, powers))
                terms = multiply(block(d[:split]), block(d[split:][::-1]))
                accumulate(out, terms, c*sign)
    return out


def weight(m):
    return sum(map(sum, m))


@cache
def transport(j, slots, W):
    if not slots:
        return UNIT
    if not j:
        return segment(0, slots, W)
    out = {}
    for p in range(len(slots)+1):
        term = multiply(transport(j-1, slots[:p], W), segment(j, slots[p:], W))
        for m, c in term.items():
            if weight(m) <= W:
                add(out, m, c)
    return out


@cache
def mzv(d):
    # Output keys are products of ordinary zetas, indexed by their weights.
    if len(d) == 1:
        return {d: ONE}
    if len(d) == 3:
        assert sum(d) == 5
        bits = ''.join('0'*(v-1)+'1' for v in d)
        dual = bits[::-1].translate(str.maketrans('01', '10'))
        return mzv(tuple(len(run)+1 for run in dual[:-1].split('1')))
    m, n = d
    w = m+n
    assert m >= 2
    if w == 4:
        return {(4,): Q(3 if m == 2 else 1, 4)}
    assert w in (3, 5, 7)
    s = (-1)**m
    out = {(w,): Q(s*comb(w, m)-1, 2)}
    if s == 1 and n > 1:
        add(out, tuple(sorted(d)), ONE)
    for j in range(1, (w-1)//2):
        add(out, tuple(sorted((2*j, w-2*j))),
            -s*(comb(w-2*j-1, m-1)+comb(w-2*j-1, n-1)))
    return out


def cusp_side(rows, W):
    combined = {}
    for k, s, x, v in rows:
        slots = tuple(zip(k, s, x))
        for m, c in transport(5, slots, W).items():
            if weight(m) == W:
                add(combined, m, c*v)
    out = {}
    for m, c in combined.items():
        terms = UNIT
        for d in m:
            terms = multiply(terms, mzv(d))
        for powers, value in terms.items():
            key = tuple(h for h in powers if h % 2)
            assert len(key) == 1
            even = prod({2: Q(1, 6), 4: Q(1, 90)}[h] for h in powers if not h % 2)
            add(out, key, c*value*even*(-1)**((W-1)//2)/2**W)
    return out


def read_rows(n):
    path = Path(__file__).with_name('111.txt' if n == 1 else '122.txt')
    rows = []
    for line in path.read_text(encoding='ascii').splitlines():
        if not line or line.startswith('#'):
            continue
        k, s, x, coeff = line.split()
        k, s, x = (tuple(map(int, v)) for v in (k, s, x))
        assert len(k) == len(s) == len(x) == 3 and max(x) < 6
        assert sum(s) == 2*n-1
        assert 16 % int(Q(coeff).denominator) == 0
        if n == 1:
            assert k in ((2, 2, 3), (2, 3, 2)) and len(set(x)) > 1
        else:
            assert k == (2, 2, 1) and x[-1] != 0
        for signs in (1, -1):
            rows.append((k, s, tuple(signs*a % 6 for a in x), Q(coeff)))
    return rows


def verify(n):
    rows = read_rows(n)
    assert len(rows) == 2*{1: 584, 2: 911}[n]
    lower = collect(rows, n)
    result = cusp_side(rows, 9-2*n)
    if n == 1:
        assert lower == {(3,): Q(-6779, 1935360), (5,): Q(-221, 27648)}
        assert result == {(3,): Q(-877, 276480), (5,): Q(-221, 27648), (7,): Q(1, 512)}
    else:
        assert lower == {(3,): Q(-273655, 23887872), (5,): Q(-9496021, 39813120)}
        assert result == {(3,): Q(-273655, 23887872), (5,): Q(-9510601, 39813120)}
    accumulate(result, lower, -ONE)
    expected = ({(3,): Q(1, 3024), (7,): Q(1, 512)} if n == 1
                else {(5,): Q(-3, 8192)})
    assert result == expected, result
    print(f'(1,{n},{n}): {len(rows)//2} pairs. All 32 triples and 4 doubles verified.')
    for (j,), c in sorted(result.items()):
        print(f'  {c} * i*zeta({j})/pi^{j}')


def check_zeta_reductions():
    # The sum theorem, stuffle and integral shuffle determine all double
    # zetas of these weights. Verify both the rank and the actual solutions.
    for w in (3, 4, 5, 7):
        pairs = [(m, w-m) for m in range(2, w)]
        equations = [({d: ONE for d in pairs}, {(w,): ONE})]
        for m in range(2, w//2+1):
            n = w-m
            rhs = {(4,): Q(5, 2)} if w == 4 else {(m, n): ONE}
            stuffle, shuffle = {}, {}
            for a, b in ((m, n), (n, m)):
                add(stuffle, (a, b), ONE)
                for i in range(a):
                    add(shuffle, (b+i, a-i), Q(comb(b-1+i, i)))
            equations.append((shuffle, rhs))
            equations.append((stuffle, {**rhs, (w,): rhs.get((w,), 0)-ONE}))
        basis = {}
        for row, rhs in equations:
            value = {}
            for d, c in row.items():
                accumulate(value, mzv(d), c)
            assert value == rhs, (row, rhs, value)
            for d in sorted(basis):
                if d in row:
                    accumulate(row, basis[d], -row[d])
            if row:
                pivot = min(row)
                basis[pivot] = {k: v/row[pivot] for k, v in row.items()}
        assert len(basis) == len(pairs)
    print('Double zeta reductions verified at weights 3, 4, 5 and 7.')


def check_modular_forms():
    # Arithmetic in Q[q]/(q^7). Entries are in divisor order 1,2,3,6.
    divisors = (1, 2, 3, 6)

    def lin(*terms):
        return [sum(c*f[j] for c, f in terms) for j in range(7)]

    def mul(f, g):
        return [sum(f[j]*g[m-j] for j in range(m+1)) for m in range(7)]

    def D(f):
        return [j*v for j, v in enumerate(f)]

    def G(k, coeffs):
        out = [-sum(coeffs)*B(k)/(2*k)] + [Q(0)]*6
        for d, c in zip(divisors, coeffs):
            for l in range(1, 7):
                for m in range(l*d, 7, l*d):
                    out[m] += c*l**(k-1)
        return out

    def eta(powers):
        shift = sum(a*d for a, d in zip(powers, divisors))
        assert shift >= 0 and shift % 24 == 0
        out = [Q(int(j == shift//24)) for j in range(7)]
        for d, a in zip(divisors, powers):
            for m in range(d, 7, d):
                for _ in range(abs(a)):
                    if a > 0:
                        for j in range(6, m-1, -1):
                            out[j] -= out[j-m]
                    else:
                        for j in range(m, 7):
                            out[j] += out[j-m]
        return out

    A = G(2, (3, -6, 9, -18))
    B4 = G(4, (1, -1, -9, 9))
    assert lin((2, mul(A, eta((-2, 4, -2, 4))))) == B4
    f = lin((1, eta((-3, 9, 9, -3))), (1, eta((9, -3, -3, 9))))
    assert f == [0, 1, 4, -9, 16, -66, -36]
    X = G(2, (1, 0, Q(-1, 3), 0))
    Y = G(4, (-1, Q(1, 2), 1, Q(-1, 2)))
    R = G(6, (-41, 20, 41, -20))
    U = G(2, (1, 0, Q(-1, 9), 0))
    V = G(2, (-1, Q(1, 8), Q(1, 9), Q(-1, 72)))
    W = lin((Q(26, 27), V), (Q(65, 72), U))
    assert lin((1, R), (-504, mul(X, Y)), (-56, D(Y))) == f
    assert lin((2592, mul(D(U), V)), (-2592, mul(U, D(V))), (-216, D(D(W)))) == f
    print('The three modular identities agree through q^6.')


def check_final_coefficients():
    # Coefficients of L(f6,7)/pi^9 and the three odd zeta terms.
    fricke = Q(6**4*fac(6), 2**7)
    d1 = (fricke/2016, Q(8, 504*36), 0, Q(30, 16*2016))
    d2 = (fricke/(2592*4), 0,
          -Q(2*65, 3*120*6*32)+Q(5*65, 72*32*60), 0)
    t1 = tuple(Q(3, 4)*x-y for x, y in zip(d1, (0, Q(1, 3024), 0, Q(1, 512))))
    t2 = tuple(Q(3, 8)*x-y for x, y in zip(d2, (0, 0, Q(3, 8192), 0)))
    assert t1 == (Q(1215, 448), 0, 0, Q(-9, 7168))
    assert t2 == (Q(135, 512), 0, Q(-7, 36864), 0)
    result = tuple(8960*(x-8*y)+z for x, y, z in zip(t1, t2, (0, 0, Q(7, 2), Q(45, 4))))
    assert result == (5400, 0, Q(154, 9), 0)
    print('m7 = 5400 L(f6,7)/pi^8 + 154 zeta(5)/(9 pi^4).')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O so that all coefficient comparisons are enabled.')
    check_zeta_reductions()
    verify(1)
    verify(2)
    check_modular_forms()
    check_final_coefficients()
