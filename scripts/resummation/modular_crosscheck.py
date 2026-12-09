"""Independent finite-field point checks for the strip pressure coefficients.

This implementation does not import the rational-function or strip_log code.
It applies the transverse potential edge by edge with prefix dynamic programming,
and computes log(lambda) by its explicit formal power series. Agreement at the
sampled field points is a cross-check, not a Q(x) identity certificate.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path
import time

import numpy as np


def scalar_mod(value: str | int, prime: int) -> int:
    q = Fraction(value)
    if q.denominator % prime == 0:
        raise ValueError("The prime divides a rational coefficient denominator")
    return q.numerator % prime * pow(q.denominator, -1, prime) % prime


def polynomial_value(coefficients, x: int, prime: int) -> int:
    value = 0
    for coefficient in reversed(coefficients):
        value = (value * x + scalar_mod(coefficient, prime)) % prime
    return value


def rational_result_value(data, x: int, prime: int) -> int:
    factors = {
        "1-x": (1 - x) % prime,
        "1+x": (1 + x) % prime,
        "1+x+x^2": (1 + x + x * x) % prime,
        "1+x^2": (1 + x * x) % prime,
        "1+x+x^2+x^3+x^4": sum(pow(x, k, prime) for k in range(5)) % prime,
    }
    denominator = 1
    for factor, exponent in data["denominator_factors"].items():
        denominator = denominator * pow(factors[factor], exponent, prime) % prime
    if denominator == 0:
        raise ValueError("The test point is a pole of the supplied rational result")
    return polynomial_value(data["numerator_ascending"], x, prime) * pow(denominator, -1, prime) % prime


def rectangular_indices(max_y: int, max_z: int):
    return sorted(((p, q) for p in range(max_y + 1) for q in range(max_z + 1)),
                  key=lambda pair: (sum(pair), pair))


def explicit_log_coefficient(eigen, target, prime: int) -> int:
    """Use sum_{k>=1} (-1)^{k+1}(lambda-1)^k/k, truncated to the target."""
    max_y, max_z = target
    u = {key: value for key, value in eigen.items() if key != (0, 0) and value}
    power = {(0, 0): 1}
    result = 0
    for k in range(1, max_y + max_z + 1):
        next_power = {}
        for (a, b), first in power.items():
            for (c, d), second in u.items():
                if a + c <= max_y and b + d <= max_z:
                    key = a + c, b + d
                    next_power[key] = (next_power.get(key, 0) + first * second) % prime
        power = {key: value for key, value in next_power.items() if value}
        if not power:
            break
        result = (result + (1 if k % 2 else -1) * pow(k, -1, prime)
                  * power.get(target, 0)) % prime
    return result


def strip_point(a: int, b: int, max_y: int, max_z: int, x: int, prime: int):
    """Return the requested log eigenvalue coefficient over F_prime.

    The even Walsh sector is used, but V is not expanded into edge subsets.
    If h_j=(V_prefix_j-I)psi, then for each positive multi-index alpha,
    h_j,alpha=h_(j-1),alpha+X_edge(psi_(alpha-e)+h_(j-1),(alpha-e)).
    Thus every h on the right has either fewer edges or lower total degree.
    """
    start = time.perf_counter()
    n = a * b
    if not 2 < prime <= 65521:
        raise ValueError("Use an odd prime no larger than 65521 for int64 safety")
    if max_y + max_z >= prime:
        raise ValueError("The logarithm truncation reaches the characteristic")
    x %= prime
    states = np.fromiter((s for s in range(1 << n) if s.bit_count() % 2 == 0),
                         dtype=np.int64)
    lookup = np.full(1 << n, -1, dtype=np.int64)
    lookup[states] = np.arange(states.size, dtype=np.int64)
    exponents = np.fromiter((int(s).bit_count() // 2 for s in states), dtype=np.int64)
    weights = np.array([pow(x, k, prime) for k in range(n // 2 + 1)], dtype=np.int64)[exponents]
    gap_inverse_table = [0]
    for k in range(1, n // 2 + 1):
        gap = (1 - pow(x, k, prime)) % prime
        if gap == 0:
            raise ValueError(f"Resonant test point: x**{k}=1 mod prime")
        gap_inverse_table.append(pow(gap, -1, prime))
    gap_inverse = np.array(gap_inverse_table, dtype=np.int64)[exponents]

    edges = []
    for row in range(a):
        for column in range(b):
            site = row * b + column
            if row + 1 < a:
                edges.append(((1, 0), lookup[states ^ ((1 << site) | (1 << (site + b)))]))
            if column + 1 < b:
                edges.append(((0, 1), lookup[states ^ ((1 << site) | (1 << (site + 1)))]))

    zero = np.zeros(states.size, dtype=np.int64)
    vacuum = zero.copy()
    vacuum[0] = 1
    psi = {(0, 0): vacuum}
    eigen = {(0, 0): 1}
    # Each prefix stores positive-degree h_j,alpha vectors.
    prefixes = [{} for _ in range(len(edges) + 1)]
    parity_checks = 0
    for p, q in rectangular_indices(max_y, max_z)[1:]:
        current = zero
        for j, ((dy, dz), permutation) in enumerate(edges, start=1):
            if p >= dy and q >= dz:
                previous = (p - dy, q - dz)
                base = (psi[previous] + prefixes[j - 1].get(previous, zero)) % prime
                current = (current + base[permutation]) % prime
            prefixes[j][p, q] = current

        lam = int(current[0])
        eigen[p, q] = lam
        rhs = weights * current % prime
        for (u, v), earlier_lam in eigen.items():
            if ((u or v) and (u, v) != (p, q) and u <= p and v <= q and earlier_lam):
                rhs = (rhs - earlier_lam * psi[p - u, q - v]) % prime
        # Normalization fixes the positive-degree vacuum component at zero.
        psi[p, q] = rhs * gap_inverse % prime
        if p % 2 or q % 2:
            if lam:
                raise AssertionError(("transverse parity", a, b, p, q, lam))
            parity_checks += 1

    value = explicit_log_coefficient(eigen, (max_y, max_z), prime)
    return value, {
        "cross_section": [a, b],
        "even_states": int(states.size),
        "transverse_edges": len(edges),
        "truncation_unsquared_couplings": [max_y, max_z],
        "elapsed_seconds": time.perf_counter() - start,
        "coefficient": value,
        "parity_checks_passed": parity_checks,
    }


def run_r41(prime: int, points: list[int]):
    supplied = json.loads(Path(__file__).with_name("r41_results.json").read_text(encoding="utf-8"))["R41"]
    records = []
    for x in points:
        start = time.perf_counter()
        lower, lower_record = strip_point(4, 2, 8, 2, x, prime)
        upper, upper_record = strip_point(5, 2, 8, 2, x, prime)
        actual = (upper - lower) % prime
        expected = rational_result_value(supplied, x, prime)
        record = {
            "prime": prime, "x": x % prime,
            "actual_mod_prime": actual,
            "reported_rational_formula_mod_prime": expected,
            "matches": actual == expected,
            "elapsed_seconds": time.perf_counter() - start,
            "strips": [lower_record, upper_record],
        }
        records.append(record)
        print(json.dumps(record), flush=True)
        if actual != expected:
            raise AssertionError("Independent modular R41 point check failed")
    return records


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--prime", type=int, default=65521)
    parser.add_argument("--points", type=int, nargs="+", default=[2, 7, 13])
    parser.add_argument("--benchmark-r61", action="store_true")
    args = parser.parse_args()
    start = time.perf_counter()
    report = {
        "method": "independent modular edge-prefix perturbation with explicit formal logarithm",
        "scope": "finite-field point cross-check; not a Q(x) identity proof or non-D-finiteness proof",
        "R41": run_r41(args.prime, args.points),
        "R61_benchmark": "not run",
    }
    if args.benchmark_r61:
        # This optional bounded run has no supplied Q(x) formula to compare with.
        x = args.points[0]
        lower, lower_record = strip_point(6, 2, 12, 2, x, args.prime)
        upper, upper_record = strip_point(7, 2, 12, 2, x, args.prime)
        report["R61_benchmark"] = {
            "prime": args.prime, "x": x % args.prime,
            "value_mod_prime": (upper - lower) % args.prime,
            "status": "single finite-field evaluation; no independent value comparison",
            "strips": [lower_record, upper_record],
        }
    report["total_elapsed_seconds"] = time.perf_counter() - start
    Path(__file__).with_name("modular_crosscheck_results.json").write_text(
        json.dumps(report, indent=2), encoding="utf-8")
    print("total_elapsed_seconds", report["total_elapsed_seconds"], flush=True)


if __name__ == "__main__":
    main()
