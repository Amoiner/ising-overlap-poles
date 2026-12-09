# Low-Order Exact Resummation and Finite-Field Checks

These Python programs compute low transverse orders ($R_{1,0}, R_{2,0}, R_{1,1}, R_{2,1}, R_{3,1}, R_{2,2}, R_{4,1}$) in $\mathbb{Q}(x)$, cross-check strip transfer evaluations over $\mathbb{F}_{65521}$, and test $R_{6,1}$ at 365 points modulo 65521. They do not compute $R_{8,1}$ or prove the all-order results in the [manuscript](../../manuscript.md).

The $R_{6,1}$ computation found no $\Phi_4$-nondivisibility witness modulo 65521. This does not exclude a characteristic-zero pole. `validate_results.py` checks saved rational expressions against published Taylor coefficients, inversion relations, and the saved validation output; it does not independently recompute the expressions. `r61_certificate_verify.py` verifies interpolation and division arithmetic on saved samples, without recomputing the transfer samples. The conditional all-order proof is documented under [`lean/`](../../lean/README.md).

The three rational-expression files `exact_resummation_results.json`, `extended_results.json`, and `r41_results.json` are also inputs to [`VerifyLiteratureBenchmarks.java`](../theoremA-verify/VerifyLiteratureBenchmarks.java). [`.gitattributes`](../../.gitattributes) preserves the supplied data bytes across checkouts, matching [`archive-checksums.json`](archive-checksums.json).

## Contents

| File | Role |
|---|---|
| [`exact_resummation.py`](exact_resummation.py) | Exact rational-arithmetic (`fractions.Fraction`) strip transfer perturbation computing `R10`, `R20`, `R11`, `R21` -> [`exact_resummation_results.json`](exact_resummation_results.json). |
| [`extend_resummation.py`](extend_resummation.py) | Computes `R31` via finite differences -> [`extended_results.json`](extended_results.json). |
| [`mixed_resummation.py`](mixed_resummation.py) | Computes `R22` via finite differences -> [`mixed_results.json`](mixed_results.json). |
| [`r41_resummation.py`](r41_resummation.py) | Computes `R41` via finite differences -> [`r41_results.json`](r41_results.json). |
| [`validate_results.py`](validate_results.py) | Read-only verifier checking the saved `Q(x)` series against published high-temperature Taylor coefficients, inversion relations, and [`validation_results.json`](validation_results.json). |
| [`modular_crosscheck.py`](modular_crosscheck.py) | Independent edge-by-edge prefix DP transfer evaluation over $\mathbb{F}_{65521}$ (requires `numpy`) -> [`modular_crosscheck_results.json`](modular_crosscheck_results.json). |
| [`r61_certificate.py`](r61_certificate.py) | 365-point bounded-degree Newton interpolation of $Q \cdot R_{6,1}$ over $\mathbb{F}_{65521}$ (requires `numpy`) -> [`r61_certificate_checkpoint.json`](r61_certificate_checkpoint.json), [`r61_certificate_results.json`](r61_certificate_results.json). |
| [`r61_certificate_verify.py`](r61_certificate_verify.py) | Pure-Python read-only verifier using Lagrange interpolation and polynomial division against [`r61_certificate_verification.json`](r61_certificate_verification.json). |
| [`archive-checksums.json`](archive-checksums.json) | Filenames, byte sizes, and SHA-256 digests of the nine supplied numerical data files. |

## Verification Commands

Both verification scripts are **read-only by default**, fail loudly if any required JSON file is missing, and check exact equality with the archived reports without modifying disk files (pass `--write` only if intentionally regenerating a report).

Run directly from the **repository root** (Python 3 standard library only):

```powershell
python -B scripts/resummation/validate_results.py
python -B scripts/resummation/r61_certificate_verify.py
```

To regenerate the low-order rational expressions from the repository root, run the following. These commands overwrite their corresponding JSON files:

```powershell
python -B scripts/resummation/exact_resummation.py
python -B scripts/resummation/extend_resummation.py
python -B scripts/resummation/mixed_resummation.py
python -B scripts/resummation/r41_resummation.py
```

Regenerating [`modular_crosscheck.py`](modular_crosscheck.py) or [`r61_certificate.py`](r61_certificate.py) additionally requires NumPy. The checksums describe the supplied data bytes; regeneration may change formatting or timing fields.
