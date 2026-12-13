"""Check the external finite inputs to M4.m4 with Sage's Python.

Run from the workspace root with "sage -python lean/verify.py" or with
the Python executable of a Sage environment. No report files are modified.
"""
from functools import lru_cache
from itertools import product
from pathlib import Path
import json
import re
import runpy
import tempfile

from sage.all import Gamma0, PolynomialRing, PowerSeriesRing, QQ, sigma

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
if not __debug__:
    raise RuntimeError("Sage certificate verification requires assertions enabled")
core = runpy.run_path(str(ROOT / "scripts/solve-m4.sage"))
data = json.loads((ROOT / "result/m4_H_three_types_certificate.json").read_text())
beta = core["beta"]
K = core["K"]


def check_primitive():
    """Expand Graph.derivative with independent variables for every free value."""
    src = (HERE / "M4/Graphs.lean").read_text(encoding="utf8")
    rows = re.findall(r"\((-?\d+),([zw]) (\d),([zw]) (\d)\)", src)
    table = [((3*(a == "w"), int(i)), (3*(b == "w"), int(j)), int(c))
             for c, a, i, b, j in rows]
    assert tuple(table) == core["N_COEFFICIENT_TABLE"]
    ring = PolynomialRing(QQ, 72, "s")
    tags = [(4,0),(3,0),(2,0),(3,1),(2,1),(1,1)]

    def neg(x):
        return (-x[0] % 6, -x[1] % 6)

    def J(x):
        a, b = x
        return ((4*a+3*b) % 6, (3*a+4*b) % 6)

    def sub(x,y):
        return tuple((u-v) % 6 for u,v in zip(x,y))

    # Compare the exact element of the free W-space, including the four
    # half-period translates, against the full twelve-matrix average.
    def half(x,shift):
        assert x[0] in (0,3)
        return 2*x[0], (x[1]-x[0]+6*shift) % 12

    target = {}
    for x,y,c in table:
        for u,v in [(x,y),(neg(x),neg(y)),(J(x),J(y)),(neg(J(x)),neg(J(y)))]:
            for e,f in product((0,1),repeat=2):
                core["put"](target, ("W",half(u,e),half(v,f)), QQ(c)/4)
    assert target == core["target_graph"](table)
    assert list(map(QQ,data["single_coefficients"])) == [QQ(40)/31, QQ(90)/31]
    # The solver stores every even scalar modulo x ↦ -x.
    assert core["_single_sum_targets"]() == [
        {("C",(0,j)):1, ("C",(0,6-j)):1} for j in (0,2)]
    print("CM.P, S0 and S1 agree with the full level-six average and certificate.")

    @lru_cache(None)
    def C(i,j,x):
        w = i+j
        if x > neg(x):
            return (-1)**w * C(i,j,neg(x))
        if w == 3 and x == neg(x):
            return ring.zero()
        if x == (3,2):
            return (-1)**w * ((QQ(4)/2**w - (-1)**w)*C(i,j,(0,2))
                               - C(i,j,(0,1)) - C(i,j,(3,1)))
        if x == (3,3) and w == 4:
            return -QQ(3)/4*C(i,j,(0,0)) - C(i,j,(0,3)) - C(i,j,(3,0))
        return ring.gen(12*tags.index((i,j))+2*x[0]+x[1])

    def deriv(x,y):
        t = sub(x,y)
        return (3*(C(4,0,t)-C(4,0,x))*C(1,1,y) + 2*C(3,0,t)*C(2,1,y)
                + C(2,0,t)*(C(3,1,y)-C(3,1,x)))

    def D4(i,j):
        return sum(n*C(i,j,x) for n,x in [(7,(0,0)),(24,(3,1)),(21,(0,2)),(8,(3,3))])

    def D2(i,j):
        return C(i,j,(3,1)) - C(i,j,(3,0)) - C(i,j,(0,3))

    lhs = sum(c * (deriv(u,v) - deriv(u,sub(u,v))) for x,y,c in table
              for u,v in [(x,y),(neg(x),neg(y)),(J(x),J(y)),(neg(J(x)),neg(J(y)))])
    assert lhs == 4*(3*D4(4,0)*D2(1,1) - D4(3,1)*D2(2,0))
    def X2(x,y):
        return -deriv(x,neg(y)) + deriv(x,sub(x,neg(y)))

    def Y2(x,y):
        return -X2(y,x)

    def XY(x,y):
        def bx(u,v):
            return 3*C(4,0,u)*C(1,1,v)-C(3,1,u)*C(2,0,v)

        def bxy(u,v):
            return C(3,0,u)*C(2,1,v)-C(3,0,v)*C(2,1,u)

        t = sub(neg(x),y)
        value = bxy(x,y)-bx(y,t)-bxy(y,t)-bxy(t,x)+bx(x,t)
        assert 2*value == X2(t,x) - X2(x,y) + X2(y,x)
        return value

    seven = [(5,X2,(0,1),(3,3)), (1,XY,(0,1),(3,1)), (3,XY,(0,2),(0,1)),
             (1,XY,(3,3),(0,3)), (4,Y2,(0,1),(0,5)), (1,Y2,(0,3),(0,3)),
             (3,Y2,(0,3),(3,2))]
    source = -sum(c * fn(u,v) for c,fn,x,y in seven
                  for u,v in [(x,y),(neg(x),neg(y)),(J(x),J(y)),(neg(J(x)),neg(J(y)))])
    assert 8*source == lhs
    print("Graph.SevenCheck and Graph.TableCheck agree for all free scalar variables.")


def check_series():
    """Match the Jacobi expansion and sign-paired theta sums in Theta.lean."""
    bound = 3 * Gamma0(60).index() // 12
    assert bound == 36
    eta, _ = core["_eta_form"](int(bound)+1)
    theta = core["_theta_sum"](int(bound)+1)
    for k in range(bound+1):
        coeff = sum((-1)**(i+j)*(2*i+1)*(2*j+1) for a,b in [(3,5),(1,15)]
                    for i,j in product(range(k+1),repeat=2)
                    if a*(2*i+1)**2 + b*(2*j+1)**2 == 8*k)
        assert coeff == eta[k]
        pair = sum((1+(m != 0))*(1+(n != 0))*(b*n*n-a*m*m)
                   for a,b in [(15,1),(3,5)] for m,n in product(range(k+1), repeat=2)
                   if a*m*m+b*n*n == k)
        old = eta[k] - (eta[k//2] if k%2 == 0 else 0) + (8*eta[k//4] if k%4 == 0 else 0)
        assert pair == 2*theta[k] == 2*old
    print("SageChecks.coefficients: Jacobi, eta and harmonic theta expansions agree through 36.")

    # G4(2z-1)/2 = (Dt) f on Γ₀(6). E4(dz) has coefficient 240 σ₃.
    B = 4 * Gamma0(6).index() // 12
    assert B == 4
    q = PowerSeriesRing(QQ,"q",default_prec=12).gen()
    def e(d):
        a = 1 + q**(B+2)*0
        for n in range(1,B+2):
            a *= 1-q**(d*n)
        return a.add_bigoh(B+2)
    t = -q*(e(2)*e(6)/(e(1)*e(3)))**6
    f = (e(1)*e(3))**4/(e(2)*e(6))**2
    g = q*t.derivative()*f
    def s(n,d):
        return sigma(n//d,3) if n%d == 0 else 0
    assert g[0] == 0
    for n in range(1,B+1):
        assert g[n] == s(n,2)-9*s(n,6)-s(n,1)+9*s(n,3)
    assert g[1] == -1
    print("Weight-four Sturm check through 4: G4(2z-1)/2 = (Dt)f, including the sign.")


def check_traces():
    """Identify the eleven slots in Rows.lean with the solver's matrix frames.

    Check the full preimage lists, including multiplicities, before using
    the existing certificate, which checks singular logs and all diagonals.
    """
    core["configure_catalog"]()
    mul, sub, neg = (core[n] for n in ("multiply","subpoint","negpoint"))
    bar = core["conjugate"]
    points = core["A"]
    for i,j in points:
        assert mul(beta,(i,j)) == (3*((5*j)%4),(5*j)%12)
    count = 0
    for entry in data["K_identities"]:
        _, ab, index, x, y = entry["source"]
        u = K(ab) if isinstance(ab,int) else K(QQ(ab[0])+QQ(ab[1])*beta)
        x,y = tuple(x),tuple(y)
        v = 1-u
        m,n = core["norm"](u), core["norm"](v)
        lines,frames = core["lines_and_frames"](u)
        ys = core["preimages"](bar(u),y)
        zs = core["preimages"](bar(u)-1,sub(y,x))
        a = sub(x,y)
        b = sub(y,mul(bar(u),x))
        one = [(x,y)]
        if index == 0:
            graphs = [one, [(neg(x),sub(r,x)) for r in ys], [(neg(x),sub(s,x)) for s in zs],
                      [(sub(r,s),neg(s)) for r,s in product(ys,zs)],
                      [(neg(r),sub(s,r)) for r,s in product(ys,zs)],
                      [(neg(s),sub(r,s)) for r,s in product(ys,zs)]]
            labels = [(0,0,1,2),(1,2,1,0),(3,2,1,0),(2,1,2,0),(2,2,0,1),(2,2,1,0)]
            weights = [1,m,-n,-u*v*m*n,u*m*n,-v*m*n]
            products = [one,[(a,y)],[(y,a)],[(sub(x,s),s) for s in zs],[(a,y)]]
            pairs = [(0,1),(0,2),(2,0),(2,3),(0,2)]
            coeffs = [1,-1,v/u,-n*v/u,-1]
        else:
            graphs = [[(a,neg(y))], [(sub(r,x),neg(x)) for r in ys],
                      [(neg(r),sub(x,r)) for r in ys], [(neg(x),sub(r,x)) for r in ys],
                      [(neg(s),sub(r,s)) for r,s in product(ys,zs)],
                      [(neg(s),sub(x,s)) for s in zs]]
            labels = [(0,0,2,1),(1,1,2,0),(1,2,0,1),(1,2,1,0),(2,2,1,0),(3,2,0,1)]
            weights = [1,u*m,-u*v*m,-v*m,v**2*m*n,-v**2*n]
            products = [one,[(a,y)],[(y,x)],[(b,x)],one]
            pairs = [(0,1),(0,2),(1,0),(1,3),(0,1)]
            coeffs = [-1,1,-1/u,1/u,1]
        slots = [("Q",)+l for l in labels]+[(tag,)+l for tag,l in zip("AAAAB",pairs)]
        template = next(t for t in data["template_definitions"]
                        if t["index"] == index and t["alpha"] == core["k_json"](u))
        kernel = {tuple(t["label"]):QQ(t["coefficient"][0])+QQ(t["coefficient"][1])*beta
                  for t in template["rational_kernel"]}
        assert dict(zip(slots,weights+coeffs)) == kernel
        for lab,expected in zip(slots,graphs+products):
            degree, fibres = core["term_trace"](lines,frames,lab)
            assert len(expected) == degree and sorted(expected) == sorted(fibres[x,y]), (u,x,y,lab)
        count += 1
    assert count == 101
    print("CM.Row: all eleven trace slots for all 101 substitutions agree with the certificate.")


if __name__ == "__main__":
    check_primitive()
    check_series()
    check_traces()
    verify = runpy.run_path(str(ROOT / "scripts/verify_m4_H_certificate.py"))["main"]
    with tempfile.TemporaryDirectory() as tmp:
        verify.__globals__["REPORT"] = Path(tmp) / "report.json"
        verify()
