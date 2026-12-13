"""Verify the H-based m4 proof over exact fields; run with Sage's Python.

--write constructs result/m4_H_three_types_certificate.json from the saved
three-type certificate.  The default verifies that H certificate.  No search
or graph-distribution row is used.  Original solver/certificate files are read
only.  Reports are written to result/m4_H_proof_verification.json.
"""

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
import hashlib
import itertools
import json
from pathlib import Path
import runpy

from sage.all import QQ, matrix, vector

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / 'scripts/solve-m4.sage'
OLD = ROOT / 'result/m4_three_types_certificate.json'
DEST = ROOT / 'result/m4_H_three_types_certificate.json'
REPORT = ROOT / 'result/m4_H_proof_verification.json'


def verify_primitive(core):
    """Check both H presentations using only the displayed E[2] relations."""
    zero = (0, 0)
    neg = lambda x: tuple((-a) % 6 for a in x)
    add = lambda x, y: tuple((a+b) % 6 for a, b in zip(x, y))
    actions = ((1, 0, 0, 1), (5, 0, 0, 5), (4, 3, 3, 4), (2, 3, 3, 2))

    def act(x, g):
        a, b, c, d = g
        return ((x[0]*a+x[1]*c) % 6, (x[0]*b+x[1]*d) % 6)

    group = [g for g in itertools.product(range(6), repeat=4)
             if (g[0]*g[3]-g[1]*g[2]) % 6 == 1 and g[2] % 3 == 0
             and tuple(a % 2 for a in g) in ((1, 0, 0, 1), (0, 1, 1, 0))]
    points = list(itertools.product((0, 3), range(6)))
    action_counts = Counter(tuple(act(x, g) for x in points) for g in group)
    assert len(group) == 12 and len(action_counts) == 4
    assert all(action_counts[tuple(act(x, g) for x in points)] == 3 for g in actions)

    def scalar(w, x):
        odd = w == 3
        if odd and neg(x) == x:
            return {}
        sign = -1 if odd and neg(x) < x else 1
        x = min(x, neg(x))
        assert not (w == 2 and x == zero), ('uncancelled weight-two origin', x)
        if x == (3, 2):
            if w == 2:
                terms = {(0, 1): -1, (3, 1): -1}
            elif w == 3:
                terms = {(0, 1): 1, (3, 1): 1, (0, 2): -QQ(3)/2}
            else:
                terms = {(0, 1): -1, (3, 1): -1, (0, 2): -QQ(3)/4}
        elif w == 4 and x == (3, 3):
            terms = {(3, 0): -1, (0, 3): -1, zero: -QQ(3)/4}
        else:
            terms = {x: 1}
        return {p: sign*c for p, c in terms.items()}

    def add_product(out, tag, x, y, c):
        w1, w2 = {'40*11': (4, 2), '30*21': (3, 3), '31*20': (4, 2)}[tag]
        if (w1 % 2 and x == neg(x)) or (w2 % 2 and y == neg(y)):
            return
        if neg(x) < x:
            x, c = neg(x), c*(-1)**w1
        if neg(y) < y:
            y, c = neg(y), c*(-1)**w2
        out[tag, x, y] += c

    def symbol(out, polynomial, x, y, factor=1):
        a, b, c = polynomial
        add_product(out, '40*11', x, y, factor*3*a)
        add_product(out, '31*20', x, y, -factor*a)
        add_product(out, '30*21', x, y, factor*b)
        add_product(out, '30*21', y, x, -factor*b)
        add_product(out, '40*11', y, x, -factor*3*c)
        add_product(out, '31*20', y, x, factor*c)

    def triangle(out, polynomial, x, y, factor):
        a, b, c = polynomial
        z = neg(add(x, y))
        symbol(out, polynomial, x, y, factor)
        symbol(out, (a-b+c, 2*a-b, a), y, z, factor)
        symbol(out, (c, -b+2*c, a-b+c), z, x, factor)

    def reduce(formal):
        out = defaultdict(QQ)
        for (tag, x, y), c in formal.items():
            if not c:
                continue
            w1, w2 = {'40*11': (4, 2), '30*21': (3, 3), '31*20': (4, 2)}[tag]
            for u, a in scalar(w1, x).items():
                for v, b in scalar(w2, y).items():
                    out[tag, u, v] += c*a*b
        return {key: c for key, c in out.items() if c}

    seven = [
        (-20, (1, 0, 0), (0, 1), (3, 3)),
        (-4, (0, 1, 0), (0, 1), (3, 1)),
        (-12, (0, 1, 0), (0, 2), (0, 1)),
        (-4, (0, 1, 0), (3, 3), (0, 3)),
        (-16, (0, 0, 1), (0, 1), (0, 5)),
        (-4, (0, 0, 1), (0, 3), (0, 3)),
        (-12, (0, 0, 1), (0, 3), (3, 2)),
    ]
    formal_seven, formal_twenty, formal_target = (defaultdict(QQ) for _ in range(3))
    for coefficient, polynomial, x, y in seven:
        for g in actions:
            triangle(formal_seven, polynomial, act(x, g), act(y, g), QQ(coefficient)/4)
    for x, y, coefficient in core['N_COEFFICIENT_TABLE']:
        for g in actions:
            triangle(formal_twenty, (1, 0, 0), act(x, g), neg(act(y, g)), -QQ(coefficient)/8)
    d4 = {zero: 7, (3, 1): 24, (0, 2): 21, (3, 3): 8}
    d2 = {(3, 1): 1, (3, 0): -1, (0, 3): -1}
    for x, a in d4.items():
        for y, b in d2.items():
            symbol(formal_target, (1, 0, 0), x, y, QQ(a*b)/2)
    expected = reduce(formal_target)
    assert reduce(formal_seven) == expected
    assert reduce(formal_twenty) == expected
    return dict(seven_term_derivative=True, twenty_term_derivative=True,
                only_two_torsion_distribution=True, singular_factors_cancelled=True,
                remaining_product_counts=dict(Counter(k[0] for k in expected)),
                seven_terms=seven, twenty_terms=core['N_COEFFICIENT_TABLE'])


def main(write=False):
    core = runpy.run_path(str(SOURCE), run_name='m4_H_proof_source')
    K, beta = core['K'], core['beta']
    digest = hashlib.sha256(SOURCE.read_bytes()).hexdigest()
    data = json.loads((OLD if write else DEST).read_text(encoding='utf-8'))
    assert data['solver_sha256'] == digest
    primitive = verify_primitive(core)
    print('Both H presentations have the required derivative using only E[2].', flush=True)
    core['configure_catalog']()
    quotients = {w: core['SingleQuotient'](*w) for w in core['SCALAR_WEIGHTS']}
    coordinates = core['Coordinates'](quotients)
    selected = [K(-1), -beta, 1-beta]
    packets = {alpha: core['rational_packet'](alpha) for alpha in selected}
    kvalue = lambda value: K(value) if not isinstance(value, list) else QQ(value[0])+QQ(value[1])*beta

    @lru_cache(maxsize=None)
    def hkey(x, y):
        z = core['negpoint'](core['addpoint'](x, y))
        choices = ((x, y, 1), (core['negpoint'](x), core['negpoint'](y), 1),
                   (x, z, -1), (core['negpoint'](x), core['negpoint'](z), -1))
        key = min((a, b) for a, b, _ in choices)
        signs = {c for a, b, c in choices if (a, b) == key}
        return key, (signs.pop() if len(signs) == 1 else 0)

    def put(out, key, c=1):
        c = K(c)
        if key[0] != 'H':
            core['put'](out, key, c)
            return
        (x, y), sign = hkey(*key[1:])
        key, c = ('H', x, y), c*sign
        if c:
            out[key] = out.get(key, K(0))+c
            if not out[key]:
                del out[key]

    def combine(out, expression, coefficient=1):
        for key, c in expression.items():
            put(out, key, coefficient*c)

    def convert(expression):
        out = {}
        for key, c in expression.items():
            if key[0] == 'W':
                put(out, ('H', key[1], core['negpoint'](key[2])), -c/2)
            else:
                put(out, key, c)
        return out

    def project(expression):
        out = {}
        for key, c in expression.items():
            for unit in core['UNITS']:
                args = tuple(core['multiply'](unit, p) for p in key[1:])
                put(out, (key[0],)+args, c/8)
                args = tuple(core['conjugate_point'](p) for p in args)
                put(out, (key[0],)+args, core['conjugate'](c)/8)
        return out

    @lru_cache(maxsize=None)
    def graph_from_H(x, y):
        """The H term plus its explicit quadratic product correction."""
        out = {}
        z = core['subpoint'](x, y)
        put(out, ('H', x, core['negpoint'](y)), -QQ(1)/2)
        core['product_difference'](out, z, x, y, QQ(1)/2)
        core['product_difference'](out, y, x, z, QQ(1)/2)
        put(out, ('B', z, y), QQ(1)/2)
        return out

    def expand_H(packet, relation, phase):
        """Use the raw four-line kernels, raw omitted lines, and H definition."""
        out, diagonal, singular = {}, {}, defaultdict(K)
        for label, c in relation.items():
            degree, fibres = core['term_trace'](packet['lines'], packet['frames'], label)
            assert len(fibres[phase]) == degree
            for u, w in fibres[phase]:
                a = c/degree
                if label[0] == 'Q':
                    combine(out, graph_from_H(u, w), a)
                    put(diagonal, ('C', u), -QQ(3)/2*a)
                    put(diagonal, ('C', w), QQ(1)/4*a)
                    put(diagonal, ('C', core['subpoint'](u, w)), QQ(3)/4*a)
                elif label[0] == 'B':
                    put(out, ('B', u, w), a)
                elif w != core['ZERO']:
                    put(out, ('A', u, w), a)
                else:
                    singular[label[1], core['parity_point'](u)[0]] += a
                    core['log_product'](out, u, degree, a)
        assert not any(singular.values())
        omitted, completion = core['boundary_coefficients'](packet['alpha'], relation)
        x, y = phase
        points = (y, x, core['subpoint'](x, y),
                  core['subpoint'](y, core['multiply'](core['conjugate'](packet['alpha']), x)))
        for p, c in zip(points, omitted+completion):
            put(out, ('C', p), -c)
        for p, c in zip(points, completion):
            put(diagonal, ('C', p), c)
        # Tracing a single diagonal is a scalar distribution identity.
        # Check this before replacing the raw omitted-line coefficients by
        # the coefficients of the H formulation; no graph norm is used.
        assert not coordinates.encode(diagonal)
        core['lift_remaining_products'](diagonal, quotients)
        return out

    target_old = core['target_graph'](core['N_COEFFICIENT_TABLE'])
    target = convert(target_old)
    assert project(target) == target
    residual = dict(target)
    for c, single in zip(map(QQ, data['single_coefficients']), core['_single_sum_targets']()):
        combine(residual, single, -c)
    counts = Counter()
    for n, entry in enumerate(data['K_identities'], 1):
        kind, alpha, index, x, y = entry['source']
        alpha, x, y = kvalue(alpha), tuple(x), tuple(y)
        assert kind == 'four_line' and (alpha, index) in ((K(-1), 0), (-beta, 0), (1-beta, 1))
        packet, coefficient = packets[alpha], kvalue(entry['coefficient'])
        relation = packet['relations'][index]
        expression = expand_H(packet, relation, (x, y))
        old_expression = core['expand_rational'](packet, relation, sum(packet['boundaries'][index]), (x, y))
        assert expression == convert(old_expression), ('H crosswalk', entry['source'])
        combine(residual, project({key: coefficient*c for key, c in expression.items()}), -1)
        counts[str(alpha), index+1] += 1
        if n % 25 == 0:
            print(f'Expanded {n}/101 four-line substitutions directly in H.', flush=True)
    assert not any(key[0] == 'H' for key in residual), 'nonzero H coefficient'
    stored = {tuple([item['monomial'][0]]+[tuple(x) if isinstance(x, list) else x for x in item['monomial'][1:]]):kvalue(item['coefficient'])
              for item in data['reconstruction']['residual_before_single_identities']}
    assert residual == stored
    lift = core['lift_remaining_products'](residual, quotients)
    assert lift == data['reconstruction']['single_identity_lift']
    assert len(lift) == 794

    scalar_checks, scalar_certificates = [], []
    scalar_bases = {}
    for w, quotient in quotients.items():
        multipliers = [K(2), beta, 1-beta, 1+beta]+([2-beta] if w == (2, 1) else [])
        rows = list(quotient._parity_rows())
        row_labels = [('parity', x) for x in core['A'] if x in quotient.index]
        r, s = w
        for lam in multipliers:
            ker = core['kernel'](lam)
            factor = core['norm'](lam)/(core['conjugate'](lam)**r*lam**s)
            for x in core['A']:
                row = vector(K, len(quotient.generators))
                im = core['multiply'](lam, x)
                if w == (1, 1) and im == core['ZERO']:
                    for e in ker:
                        if e != core['ZERO']:
                            row[quotient.index[e]] += 1
                    for p, exponent in core['norm'](lam).factor():
                        row[quotient.index['L'+str(p)]] += exponent
                else:
                    for e in ker:
                        row[quotient.index[core['addpoint'](x, e)]] += 1
                    row[quotient.index[im]] -= factor
                rows.append(row)
                row_labels.append(('distribution', core['k_json'](lam), x))
        reduced_relations = matrix(K, rows)
        assert reduced_relations.row_space() == quotient.relations.row_space()
        selected_rows = reduced_relations.transpose().pivots()
        basis = reduced_relations.matrix_from_rows(selected_rows)
        lifts = basis.transpose().solve_right(quotient.differences.transpose()).transpose()
        assert lifts*basis == quotient.differences
        scalar_bases[w] = ([row_labels[i] for i in selected_rows], lifts)
        scalar_certificates.append(dict(
            weight=list(w), generators=core['json_native'](quotient.generators),
            free_generators=core['json_native'](quotient.free_generators),
            reduction=core['matrix_json'](quotient.reduction),
            basis_identities=core['json_native']([row_labels[i] for i in selected_rows]),
            basis_matrix=core['matrix_json'](basis),
            difference_lifts=core['matrix_json'](lifts)))
        scalar_checks.append(dict(weight=list(w), dimension=int(quotient.dimension),
                                  multipliers=[core['k_json'](a) for a in multipliers],
                                  rank=int(reduced_relations.rank())))

    # Expand the 794 quotient lifts into literal distribution identities.
    # Parity is already imposed by put/put_mixed_product. Collect all scalar
    # multipliers of the same distribution row into one polynomial M_j.
    expanded = defaultdict(K)
    lift_weights = {'A31': (3, 1), 'A11': (1, 1),
                    'B21': (2, 1), 'C42': (4, 2)}
    for entry in lift:
        tag, x, *multiplier = entry['identity']
        w = lift_weights[tag]
        x = tuple(x) if isinstance(x, list) else x
        multiplier = multiplier[0] if multiplier else None
        if isinstance(multiplier, list):
            multiplier = tuple(multiplier)
        labels, lifts = scalar_bases[w]
        for j, value in enumerate(lifts[quotients[w].index[x]]):
            if value and labels[j][0] == 'distribution':
                expanded[w, j, multiplier] += kvalue(entry['coefficient'])*value
    distributions = []
    for w, (labels, _) in scalar_bases.items():
        for j, label in enumerate(labels):
            terms = []
            for (weight, index, multiplier), c in sorted(expanded.items(), key=lambda item: repr(item[0])):
                if (weight, index) != (w, j) or not c:
                    continue
                if multiplier is None:
                    factor = dict(constant=1)
                elif isinstance(multiplier, str):
                    factor = dict(log_prime=int(multiplier[1:]))
                else:
                    factor = dict(weight=list({(3, 1): (1, 1), (1, 1): (3, 1),
                                               (2, 1): (2, 1)}[w]), point=list(multiplier))
                terms.append(dict(coefficient=core['k_json'](c), factor=factor))
            if terms:
                _, lam, x = label
                distributions.append(dict(
                    weight=list(w), **{'lambda': lam}, point=list(x),
                    origin=(w == (1, 1) and core['multiply'](kvalue(lam), x) == core['ZERO']),
                    multiplier_terms=terms))
    if not write:
        assert data['scalar_distribution_terms'] == distributions
        distributions = data['scalar_distribution_terms']

    # Reconstruct the actual distributions from their isogenies and points,
    # without a scalar quotient or a difference matrix in this check.
    explicit_residual = {}
    for item in distributions:
        w, lam, x = tuple(item['weight']), kvalue(item['lambda']), tuple(item['point'])
        ker, degree = core['kernel'](lam), core['norm'](lam)
        assert len(ker) == degree
        im = core['multiply'](lam, x)
        origin = w == (1, 1) and im == core['ZERO']
        assert item['origin'] == origin
        row = defaultdict(K)
        if origin:
            for e in ker:
                if e != core['ZERO']:
                    row[e] += 1
            for p, exponent in degree.factor():
                row['L'+str(p)] += exponent
        else:
            for e in ker:
                row[core['addpoint'](x, e)] += 1
            row[im] -= degree/(core['conjugate'](lam)**w[0]*lam**w[1])
        for term in item['multiplier_terms']:
            c, factor = kvalue(term['coefficient']), term['factor']
            assert c
            if w == (4, 2):
                assert factor == {'constant': 1}
                multiplier = None
            elif 'log_prime' in factor:
                assert w == (3, 1) and factor['log_prime'] in (2, 3)
                multiplier = 'L'+str(factor['log_prime'])
            else:
                assert tuple(factor['weight']) == {(3, 1): (1, 1), (1, 1): (3, 1),
                                                   (2, 1): (2, 1)}[w]
                multiplier = tuple(factor['point'])
            for y, value in row.items():
                if w == (3, 1):
                    core['put_mixed_product'](explicit_residual, y, multiplier, c*value)
                elif w == (1, 1):
                    core['put_mixed_product'](explicit_residual, multiplier, y, c*value)
                elif w == (2, 1):
                    put(explicit_residual, ('B', y, multiplier), c*value)
                else:
                    put(explicit_residual, ('C', y), c*value)
    assert explicit_residual == residual, 'explicit scalar distribution certificate failed'
    distribution_counts = Counter(tuple(item['weight']) for item in distributions)
    theta = core['theta_and_normalization'](vector(QQ, [QQ(40)/31, QQ(90)/31]))
    report = dict(passed=True, solver_sha256=digest, primitive=primitive,
                  H_conversion_verified=True, raw_omitted_lines_verified=True,
                  all_trace_fibres_complete=True, singular_scale_terms_retained=True,
                  all_original_columns_verified=True, graph_distribution_rows=0,
                  template_counts=[dict(alpha=a, family=i, substitutions=n) for (a, i), n in counts.items()],
                  point_substitutions=101, scalar_product_lift_terms=794,
                  explicit_scalar_distribution_verified=True,
                  scalar_distribution_identities=len(distributions),
                  scalar_distribution_counts=[dict(weight=list(w), identities=n)
                                              for w, n in distribution_counts.items()],
                  scalar_distribution_multiplier_terms=sum(len(item['multiplier_terms']) for item in distributions),
                  scalar_distribution_origin_identities=sum(item['origin'] for item in distributions),
                  scalar_relations=scalar_checks, theta_and_normalization=theta)
    if write:
        result = {key: data[key] for key in ('solver_sha256', 'K_identities', 'single_coefficients', 'template_definitions', 'reconstruction')}
        result.update(format='m4-H-three-types-v2',
                      identity='P_H=(40/31)S0+(90/31)S1',
                      graph_coordinate='H(X^2;x,y); original W(x,y) is -H(X^2;x,-y)/2',
                      point_coordinates='x(i,j)=i*(1+rho)/24+j/12',
                      source_certificate_sha256=hashlib.sha256(OLD.read_bytes()).hexdigest(),
                      scalar_certificates=scalar_certificates,
                      scalar_distribution_terms=distributions,
                      verification=report)
        DEST.write_text(json.dumps(result, indent=2)+'\n', encoding='utf-8')
    else:
        assert data['format'] == 'm4-H-three-types-v2'
        assert data['verification'] == json.loads(json.dumps(report))
        assert data['scalar_certificates'] == scalar_certificates
    REPORT.write_text(json.dumps(report, indent=2)+'\n', encoding='utf-8')
    print(f'Verified H proof, 101 substitutions, {len(distributions)} explicit scalar distributions, '
          'and Sturm/Mellin normalisation.', flush=True)
    print(DEST, flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    main(parser.parse_args().write)
