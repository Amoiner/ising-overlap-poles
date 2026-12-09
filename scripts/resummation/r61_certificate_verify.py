"""Pure-Python arithmetic verifier for the saved R61 finite-field certificate.

Uses Lagrange interpolation, independently of the generator's Newton method.
Does not import NumPy, the transfer code, RF arithmetic, or generator helpers.
It verifies the recorded finite-field algebra; it does not independently
recompute all transfer-matrix sample values or prove the degree bound.

Read-only by default: checks `r61_certificate_results.json` and verifies exact
equality against archived `r61_certificate_verification.json` without writing.
Pass `--write` only if intentionally regenerating `r61_certificate_verification.json`.
"""
import argparse
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def evaluate(a, x, p):
    out = 0
    for c in reversed(a):
        out = (out * x + c) % p
    return out


def multiply(a, b, p):
    out = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            out[i + j] = (out[i + j] + u * v) % p
    return trim(out)


def divide(a, b, p):
    out = trim(a)
    q = [0] * max(1, len(out) - len(b) + 1)
    inv = pow(b[-1], -1, p)
    while out != [0] and len(out) >= len(b):
        k = len(out) - len(b)
        c = out[-1] * inv % p
        q[k] = c
        for j, v in enumerate(b):
            out[k + j] = (out[k + j] - c * v) % p
        out = trim(out)
    return trim(q), out


def lagrange(records, p):
    xs = [r['x'] for r in records]
    product = [1]
    for x in xs:
        product = multiply(product, [-x % p, 1], p)
    result = [0] * (len(product) - 1)
    for record in records:
        x, y = record['x'], record['F_mod_prime']
        basis, rem = divide(product, [-x % p, 1], p)
        assert rem == [0]
        factor = y * pow(evaluate(basis, x, p), -1, p) % p
        for j, c in enumerate(basis):
            result[j] = (result[j] + factor * c) % p
    return trim(result)


def taylor_by_repeated_division(poly, root, count, p):
    # Euclidean division by x-root gives Taylor coefficients successively.
    out, rest = [], poly
    for _ in range(count):
        rest, rem = divide(rest, [-root % p, 1], p)
        out.append(rem[0])
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        '--write',
        action='store_true',
        help='Overwrite r61_certificate_verification.json instead of verifying read-only against it.',
    )
    args = parser.parse_args()

    path = ROOT / 'r61_certificate_results.json'
    if not path.is_file():
        raise FileNotFoundError(f'Missing required certificate file: {path}')
    data = json.loads(path.read_text(encoding='utf-8'))
    p = data['prime']
    assert p == 65521 and all(p % d for d in range(2, int(p ** 0.5) + 1))
    assert p > 14 and data['degree_bound'] == 364
    records = data['samples']
    assert len(records) == 365 and len({r['x'] for r in records}) == 365
    for r in records + data['holdouts']:
        x = r['x']
        assert 0 <= x < p
        d = 1
        for j in range(1, 8):
            d = d * (1 - pow(x, j, p)) % p
        assert d and d == r['D7_mod_prime']
        assert pow(d, 13, p) == r['Q_mod_prime']
        assert r['F_mod_prime'] == r['Q_mod_prime'] * r['R61_mod_prime'] % p
        assert r['R61_mod_prime'] == (r['strips'][1]['coefficient'] - r['strips'][0]['coefficient']) % p
    poly = lagrange(records, p)
    assert poly == trim(data['F_polynomial_ascending_mod_prime'])
    assert len(poly) - 1 <= 364
    assert all(evaluate(poly, r['x'], p) == r['F_mod_prime'] for r in records + data['holdouts'])
    roots = data['roots_of_phi4_mod_prime']
    assert len(roots) == 2 and roots[0] != roots[1]
    assert all((a * a + 1) % p == 0 for a in roots)
    assert (roots[0] + roots[1]) % p == 0
    taylors = {str(a): taylor_by_repeated_division(poly, a, 13, p) for a in roots}
    assert taylors == data['F_taylor_orders_0_through_12_at_roots']
    divisor = [1]
    for _ in range(13):
        divisor = multiply(divisor, [1, 0, 1], p)
    assert divisor == data['phi4_power_13']
    q, rem = divide(poly, divisor, p)
    assert q == data['F_div_phi4_power_13_quotient']
    assert rem == data['F_div_phi4_power_13_remainder']
    witness = rem != [0]
    assert witness == any(any(v) for v in taylors.values())
    assert witness == data['nondivisibility_witness_found']
    report = {
        'status': 'all saved finite-field arithmetic checks passed',
        'prime': p,
        'sample_count': len(records),
        'holdout_count': len(data['holdouts']),
        'interpolation_method': 'Lagrange; independent of generator Newton divided differences',
        'taylor_method': 'repeated exact division by x-root',
        'nondivisibility_witness_found': witness,
        'scope': 'Does not independently recompute transfer samples or prove degree/integrality input.',
    }
    out_path = ROOT / 'r61_certificate_verification.json'
    if args.write:
        out_path.write_text(json.dumps(report, indent=2), encoding='utf-8')
    else:
        if not out_path.is_file():
            raise FileNotFoundError(f'Missing archived report file for read-only check: {out_path}')
        archived = json.loads(out_path.read_text(encoding='utf-8'))
        assert report == archived, 'Computed verification report differs from archived r61_certificate_verification.json'
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
