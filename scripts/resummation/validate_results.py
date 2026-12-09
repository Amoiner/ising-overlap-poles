"""Checks saved Q(x) resummations against published coefficients and inversion relations.

Read-only by default: validates all required input JSONs and checks exact equality
against the archived `validation_results.json` without modifying files on disk.
Pass `--write` only if intentionally regenerating `validation_results.json`.
"""
import argparse
from fractions import Fraction as Q
from pathlib import Path
import json
from exact_resummation import RF, denominator

root = Path(__file__).resolve().parent
factor_names = ['1-x', '1+x', '1+x+x^2', '1+x^2', '1+x+x^2+x^3+x^4']
input_files = [
    'exact_resummation_results.json',
    'extended_results.json',
    'mixed_results.json',
    'r41_results.json',
]
published = {
    'R10': [0, 1, 1, 1, 1, 1, 1, 1],
    'R20': [0, 1, Q(5, 2), 5, Q(17, 2), 13, Q(37, 2)],
    'R11': [1, 16, 58, 128, 226, 352, 506],
    'R21': [1, 58, 520, 2262, 6746, 16014],
    'R31': [1, 128, 2262, 17200, 81410],
    'R22': [Q(5, 2), 520, 9682, 75216, 359753],
    'R41': [1, 226, 6746, 81410],
}


def coefficients(f, count):
    d = denominator(f.den)
    result = []
    for n in range(count):
        val = f.num[n] if n < len(f.num) else Q(0)
        val -= sum(d[k] * result[n - k] for k in range(1, min(n + 1, len(d))))
        result.append(val / d[0])
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        '--write',
        action='store_true',
        help='Overwrite validation_results.json instead of verifying read-only against it.',
    )
    args = parser.parse_args()

    checks = {}
    for filename in input_files:
        path = root / filename
        if not path.is_file():
            raise FileNotFoundError(f'Missing required input file: {path}')
        for name, data in json.loads(path.read_text(encoding='utf-8')).items():
            if name not in published:
                continue
            f = RF(
                tuple(Q(c) for c in data['numerator_ascending']),
                tuple(data['denominator_factors'].get(k, 0) for k in factor_names),
            )
            assert coefficients(f, len(published[name])) == published[name], name
            dd = len(denominator(f.den)) - 1
            nd = len(f.num) - 1
            assert dd >= nd
            inverse = RF(tuple((-1) ** f.den[0] * c for c in reversed(f.num)), f.den).shift(dd - nd)
            target = {'R10': Q(-1), 'R20': Q(-1, 2)}.get(name, Q(0))
            assert not (f + inverse - RF((target,))), ('inversion relation', name)
            checks[name] = {
                'published_coefficients_matched': len(published[name]),
                'inversion_relation': True,
                'reduced_denominator': data['denominator_factors'],
            }
            print(name, 'published coefficients and inversion relation verified')

    missing = sorted(set(published.keys()) - set(checks.keys()))
    assert not missing, f'Missing published coefficient entries in inputs: {missing}'

    out_path = root / 'validation_results.json'
    if args.write:
        out_path.write_text(json.dumps(checks, indent=2), encoding='utf-8')
    else:
        if not out_path.is_file():
            raise FileNotFoundError(f'Missing archived report file for read-only check: {out_path}')
        archived = json.loads(out_path.read_text(encoding='utf-8'))
        assert checks == archived, 'Computed validation checks differ from archived validation_results.json'
        print('validation_results.json verified (read-only)')


if __name__ == '__main__':
    main()
