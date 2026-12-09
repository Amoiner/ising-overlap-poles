"""Finite-field, falsifiable pole test for R_{6,1}.

The reviewed mathematical bound is an input to this certificate:
Q=(prod_{j=1}^7 (1-x^j))^13 and F=Q R61 has degree <=364.
This script interpolates F over F_65521.  A nonzero principal part can
certify a characteristic-zero pole under that bound and the stated
integrality hypothesis.  Zero modulo one prime does NOT prove absence
of the corresponding characteristic-zero pole.

Existing R41 checks and the existing R61 x=2 benchmark are preserved.
The latter is reused, rather than recomputed.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import time

from modular_crosscheck import strip_point

ROOT = Path(__file__).parent
PRIME = 65521
DEGREE_BOUND = 364
SAMPLE_COUNT = DEGREE_BOUND + 1
OUT = ROOT / 'r61_certificate_results.json'
CHECKPOINT = ROOT / 'r61_certificate_checkpoint.json'


def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, int(p**0.5) + 1))


def d7_value(x, p=PRIME):
    value = 1
    for j in range(1, 8):
        value = value * (1 - pow(x, j, p)) % p
    return value


def trim(poly):
    poly = list(poly)
    while len(poly) > 1 and poly[-1] == 0:
        poly.pop()
    return poly


def polynomial_value(poly, x, p=PRIME):
    value = 0
    for c in reversed(poly):
        value = (value*x + c) % p
    return value


def newton_interpolate(records, p=PRIME):
    xs = [r['x'] for r in records]
    dd = [r['F_mod_prime'] for r in records]
    for order in range(1, len(xs)):
        for i in range(len(xs)-1, order-1, -1):
            dd[i] = (dd[i]-dd[i-1])*pow((xs[i]-xs[i-order]) % p, -1, p) % p
    # Nested Newton form, converted to the ordinary ascending monomial basis.
    poly = [dd[-1]]
    for i in range(len(xs)-2, -1, -1):
        out = [0]*(len(poly)+1)
        for j, c in enumerate(poly):
            out[j] = (out[j]-xs[i]*c) % p
            out[j+1] = (out[j+1]+c) % p
        out[0] = (out[0]+dd[i]) % p
        poly = out
    return trim(poly), dd


def taylor_at(poly, root, count, p=PRIME):
    values = [0]*count
    for c in reversed(poly):
        nxt = [(root*v) % p for v in values]
        for j in range(1, count):
            nxt[j] = (nxt[j]+values[j-1]) % p
        nxt[0] = (nxt[0]+c) % p
        values = nxt
    return values


def phi4_power(power, p=PRIME):
    poly = [1]
    for _ in range(power):
        nxt = [0]*(len(poly)+2)
        for j, c in enumerate(poly):
            nxt[j] = (nxt[j]+c) % p
            nxt[j+2] = (nxt[j+2]+c) % p
        poly = nxt
    return poly


def divmod_poly(numerator, denominator, p=PRIME):
    remainder = trim(numerator)
    quotient = [0]*max(1, len(remainder)-len(denominator)+1)
    while len(remainder) >= len(denominator) and remainder != [0]:
        k = len(remainder)-len(denominator)
        a = remainder[-1]*pow(denominator[-1], -1, p) % p
        quotient[k] = a
        for j, c in enumerate(denominator):
            remainder[k+j] = (remainder[k+j]-a*c) % p
        remainder = trim(remainder)
    return trim(quotient), remainder


def get_sample(x, existing):
    dval = d7_value(x)
    if not dval:
        raise ValueError('A resonant sample point was requested')
    if x == existing['x']:
        lower, upper = [dict(s) for s in existing['strips']]
        value = existing['value_mod_prime']
        source = 'reused_existing_R61_benchmark'
    else:
        lo, lower = strip_point(6, 2, 12, 2, x, PRIME)
        hi, upper = strip_point(7, 2, 12, 2, x, PRIME)
        value = (hi-lo) % PRIME
        source = 'new_edge_prefix_computation'
    qval = pow(dval, 13, PRIME)
    assert value == (upper['coefficient']-lower['coefficient']) % PRIME
    return {'x': x, 'R61_mod_prime': value, 'D7_mod_prime': dval,
            'Q_mod_prime': qval, 'F_mod_prime': value*qval % PRIME,
            'source': source, 'strips': [lower, upper]}


def save_checkpoint(records, holdouts, source_hash):
    data = {'prime': PRIME, 'degree_bound': DEGREE_BOUND,
            'existing_results_sha256': source_hash,
            'samples': records, 'holdouts': holdouts,
            'status': 'incomplete checkpoint; no inference'}
    CHECKPOINT.write_text(json.dumps(data, indent=2), encoding='utf-8')


def main():
    start = time.perf_counter()
    assert is_prime(PRIME)
    old_path = ROOT / 'modular_crosscheck_results.json'
    source_bytes = old_path.read_bytes()
    source_hash = hashlib.sha256(source_bytes).hexdigest()
    old = json.loads(source_bytes)['R61_benchmark']
    assert old['prime'] == PRIME and old['x'] == 2 and old['value_mod_prime'] == 1367
    records, holdouts = [], []
    if CHECKPOINT.exists():
        prior = json.loads(CHECKPOINT.read_text(encoding='utf-8'))
        assert prior['prime'] == PRIME and prior['degree_bound'] == DEGREE_BOUND
        assert prior['existing_results_sha256'] == source_hash
        records = prior['samples']
        holdouts = prior.get('holdouts', [])
        assert len({r['x'] for r in records}) == len(records)
    used = {r['x'] for r in records}
    x = 2
    while len(records) < SAMPLE_COUNT:
        if x not in used and d7_value(x):
            records.append(get_sample(x, old))
            used.add(x)
            if len(records) % 25 == 0:
                save_checkpoint(records, holdouts, source_hash)
                print('samples', len(records), 'elapsed', round(time.perf_counter()-start, 3), flush=True)
        x += 1
    save_checkpoint(records, holdouts, source_hash)
    poly, newton = newton_interpolate(records)
    assert len(poly)-1 <= DEGREE_BOUND
    assert all(polynomial_value(poly, r['x']) == r['F_mod_prime'] for r in records)
    holdout_xs = [1001, 1003, 2003]
    for x in holdout_xs:
        assert x not in used and d7_value(x)
        match = next((r for r in holdouts if r['x'] == x), None)
        record = match if match is not None else get_sample(x, old)
        record['interpolant_value_mod_prime'] = polynomial_value(poly, x)
        record['matches_interpolant'] = record['interpolant_value_mod_prime'] == record['F_mod_prime']
        assert record['matches_interpolant'], ('holdout failure', x)
        if match is None:
            holdouts.append(record)
        save_checkpoint(records, holdouts, source_hash)
    i = next(a for a in range(1, PRIME) if a*a % PRIME == PRIME-1)
    roots = [i, (-i) % PRIME]
    taylors = {str(a): taylor_at(poly, a, 13) for a in roots}
    quotient, remainder = divmod_poly(poly, phi4_power(13))
    has_witness = any(any(cs) for cs in taylors.values())
    assert has_witness == any(remainder)
    report = {
        'prime': PRIME, 'prime_checked_by_trial_division': True,
        'coefficient': 'R_{6,1}',
        'common_denominator': '(product_{j=1}^7 (1-x^j))^13',
        'degree_bound': DEGREE_BOUND,
        'degree_bound_status': 'reviewed mathematical input, not proved by the point data alone',
        'integrality_input': 'F belongs to Z[1/14!][x]; p=65521 is invertible there',
        'sample_count': len(records), 'samples': records, 'holdouts': holdouts,
        'F_polynomial_ascending_mod_prime': poly,
        'newton_coefficients_mod_prime': newton,
        'roots_of_phi4_mod_prime': roots,
        'F_taylor_orders_0_through_12_at_roots': taylors,
        'phi4_power_13': phi4_power(13),
        'F_div_phi4_power_13_quotient': quotient,
        'F_div_phi4_power_13_remainder': remainder,
        'nondivisibility_witness_found': has_witness,
        'inference': ('Conditional on the reviewed bound/integrality and transfer recurrence, '
                      'a characteristic-zero Phi4 pole is certified; its exact order is not certified.'
                      if has_witness else
                      'No Phi4 nondivisibility witness modulo this prime. This does not prove '
                      'absence of a characteristic-zero Phi4 pole and does not prove or disprove D-finiteness.'),
        'existing_results_sha256': source_hash,
        'elapsed_seconds_this_run': time.perf_counter()-start,
    }
    OUT.write_text(json.dumps(report, indent=2), encoding='utf-8')
    print(json.dumps({'samples': len(records), 'degree': len(poly)-1,
                      'roots': roots, 'taylors': taylors,
                      'remainder': remainder, 'witness_found': has_witness,
                      'elapsed_seconds': report['elapsed_seconds_this_run']}, indent=2), flush=True)


if __name__ == '__main__':
    main()
