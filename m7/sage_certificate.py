"""Run under Sage's Python. Check the two complete sparse matrix products.

Use --write only to regenerate the tables imported by the Lean proof.
The default command requires the checked and imported data to be identical.
"""
from pathlib import Path
import sys

from sage.all import QQ, CuspForms, Gamma0, PowerSeriesRing, matrix, vector
import verify as v

HERE = Path(__file__).resolve().parent
LEAN = HERE / 'lean' / 'M7' / 'Certificate.lean'
ROWS = LEAN.with_name('Rows.lean')


def rational(c):
    return QQ(str(c))


def equations(pair, n):
    # Reuse only the moment and cusp expansions. Shuffle each pair before
    # applying its certificate coefficient. Keep all unpaired formal factors.
    out = {}
    for (cot, w), c in v.modular_side(pair).items():
        if len(w) == 3:
            assert not cot
            v.add(out, ('triple', w), c)
            continue
        scalar = v.single(*cot[0]) if cot else v.UNIT
        if len(w) == 2:
            x, y = w
            if x != y:
                for key, q in scalar.items():
                    v.add(out, ('double', tuple(sorted(w)), key), c*q*(1 if x < y else -1))
            if x < y:
                continue
            if x == y:
                c /= 2
        for letter in w:
            scalar = v.multiply(scalar, v.single(*letter))
        for key, q in scalar.items():
            v.add(out, ('lower', key), c*q)
    for key, q in v.cusp_side(pair, 9-2*n).items():
        v.add(out, ('cusp', key), q)
    return out


def encode(n, index, entries, reduced, L, M, weights, expected):
    """Export the full rational matrix in the coordinate order of Dual.lean."""
    keys = [('triple', ((2, a, 1), (4, b, n), (4, c, n)))
            for a in (1, 3) for b in range(4) for c in range(4)]
    keys.extend(('double', ((4, 2, r), (6, a, 2*n+1-r)), ())
                for r in (1, n+1) for a in (1, 3))
    keys.extend((side, (j,)) for side in ('lower', 'cusp') for j in (3, 5, 7))
    keys.extend(sorted(key for key in index if key not in keys and key not in reduced))
    pos = {key: j for j, key in enumerate(keys)}
    assert len(pos) == len(keys)
    perm = {i: pos[key] for key, i in index.items() if key not in reduced}
    rows = [{} for _ in keys]
    for (i, j), v in entries.items():
        if i in perm:
            rows[perm[i]][j] = v
    for (i, j), v in (L*M).dict().items():
        rows[36+i][j] = v
    lines = []
    for i, row in enumerate(rows):
        assert sum(weights[j]*x for j, x in row.items()) == (expected[i] if i < 42 else 0)
        lines.append(' '.join(f'{j}:{x.numerator()}:{x.denominator()}'
                              for j, x in sorted(row.items())) or '-')
    print(f'  {len(rows)-42} additional rows after scalar projection.', flush=True)
    return [f'/- Row order for matrix {n}. Only the first 42 entries have prescribed sums.',
            *(f'{i} {key}' for i, key in enumerate(keys)), '-/',
            f'def extra{n} : Nat := {len(rows)-42}',
            f'def raw{n} : String := r#"' + '\n'.join(lines) + '"#', '']


def certificate(n):
    rows = v.read_rows(n)
    weights, index, entries = [], {}, {}
    for j in range(0, len(rows), 2):
        pair = rows[j:j+2]
        assert pair[0][-1] == pair[1][-1]
        weights.append(rational(pair[0][-1]))
        bare = [(k, s, x, v.ONE) for k, s, x, _ in pair]
        for key, value in equations(bare, n).items():
            entries[index.setdefault(key, len(index)), j//2] = rational(value)
    M = matrix(QQ, len(index), len(weights), entries, sparse=True)
    assert all((16*c).denominator() == 1 for c in weights)
    result = M * vector(QQ, weights)
    print(f'1{n}{n}: {M.nrows()} by {M.ncols()} over QQ, {len(entries)} nonzero entries',
          flush=True)
    projected = {key: result[i] for key, i in index.items() if result[i]}
    triples = [[[projected.pop(('triple', ((2, a, 1), (4, b, n), (4, c, n))))
                 for c in range(4)] for b in range(4)] for a in (1, 3)]
    doubles = [[projected.pop(('double', ((4, 2, r), (6, a, 2*n+1-r)), ()))
                for a in (1, 3)] for r in (1, n+1)]
    lower = {key[1]: v.Q(str(projected.pop(key))) for key in list(projected)
             if key[0] == 'lower'}
    C = v.scalar_values(lower)
    D = [projected.pop(('cusp', (j,)), 0) for j in (3, 5, 7)]
    assert not projected, projected
    assert set(C) <= {(3,), (5,), (7,)}
    # The linear map to the three scalar coordinates in the Lean interface.
    # Each other symbol keeps its own coordinate, with zero weighted sum.
    lower_entries, reduced = {}, set()
    for key, idx in index.items():
        if key[0] != 'lower':
            continue
        mon = key[1]
        if len(mon) == 1 and (len(mon[0]) == 1 or mon[0] == (2, 1, 1)
                or (mon[0][2] in (3, 5) and mon[0][0] == mon[0][2]+1)):
            reduced.add(key)
            for (r,), q in v.scalar_values({mon: v.ONE}).items():
                lower_entries[(r-3)//2, idx] = rational(q)
        else:
            assert result[idx] == 0
    L = matrix(QQ, 3, len(index), lower_entries, sparse=True)
    Cvec = [C.get((j,), 0) for j in (3, 5, 7)]
    assert (L*M)*vector(QQ, weights) == vector(QQ, list(map(rational, Cvec)))
    expected = [x for plane in triples for row in plane for x in row]
    expected += [x for row in doubles for x in row] + list(map(rational, Cvec)) + D
    raw = encode(n, index, entries, reduced, L, M, weights, expected)
    return triples, doubles, Cvec, D, [int(16*w) for w in weights], raw


def literal(data):
    if isinstance(data, list):
        return '![' + ', '.join(map(literal, data)) + ']'
    return str(data).replace('/', ' / ')


def tables():
    rows = ['/- Generated by sage_certificate.py. Each line is a sparse row, each entry',
            'a column index (starting at zero), signed numerator and denominator. -/',
            'namespace M7.Certificate', '']
    text = ['import Mathlib.Data.Fin.VecNotation', 'import Mathlib.Data.Rat.Defs', '',
            '/- Generated by sage_certificate.py from the two signed moment sums. -/',
            'namespace M7.Certificate', '', 'set_option maxHeartbeats 900000', '']
    for n in (1, 2):
        t, d, c, z, weights, raw = certificate(n)
        rows.extend(raw)
        text += [f'def triples{n} : Fin 2 → Fin 4 → Fin 4 → ℚ :=',
                 '  ![' + ',\n    '.join(map(literal, t)) + ']', '',
                 f'def doubles{n} : Fin 2 → Fin 2 → ℚ := {literal(d)}',
                 f'def lower{n} : Fin 3 → ℚ := {literal(c)}',
                 f'def cusp{n} : Fin 3 → ℚ := {literal(z)}', '']
        groups = [', '.join(map(str, weights[j:j+16])) for j in range(0, len(weights), 16)]
        text += [f'def scaled{n} : Array ℤ := #[', '  ' + ',\n  '.join(groups) + ']', '',
                 f'theorem size{n} : scaled{n}.size = {len(weights)} := by decide +kernel',
                 f'def coeff{n} (i : Fin {len(weights)}) : ℚ :=',
                 f'  (scaled{n}[i.val]\'(by rw [size{n}]; exact i.isLt) : ℚ) / 16', '']
    end = ['end M7.Certificate', '']
    return '\n'.join(text + end), '\n'.join(rows + end)


def sturm():
    assert Gamma0(6).sturm_bound(6) == 6 and Gamma0(6).sturm_bound(4) == 4
    basis = CuspForms(6, 6).new_subspace().q_expansion_basis(7)
    assert len(basis) == 1
    R = PowerSeriesRing(QQ, 'q', default_prec=7)
    q = R.gen()
    eta = {d: R.one() for d in (1, 2, 3, 6)}
    for d in eta:
        for m in range(d, 7, d):
            eta[d] *= 1-q**m
    a, b = eta[2]*eta[3], eta[1]*eta[6]
    f = q*(a**9/b**3) + q**2*(b**9/a**3)
    assert all(f[i] == basis[0][i] for i in range(7))
    v.check_modular_forms()
    print('Sage confirms the one-dimensional newspace and the Sturm bounds.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions.')
    v.check_zeta_reductions()
    sturm()
    for path, data in zip((LEAN, ROWS), tables()):
        if sys.argv[1:] == ['--write']:
            path.write_text(data, encoding='utf8', newline='\n')
        assert path.read_text(encoding='utf8') == data
    print('Both complete matrices and their products match the Lean files.')
