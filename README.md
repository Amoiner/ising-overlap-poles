# Cyclotomic Poles of the Ising Overlap Susceptibility

**Research manuscript · Not peer reviewed**

This repository accompanies *Exact All-Order Cyclotomic Poles and Residues of the Single-Interlayer 3D Ising Slice and 2D Squared Correlation Sum*. The manuscript studies the first interlayer coefficient of the high-temperature reduced pressure for the zero-field, anisotropic Ising model on the simple cubic lattice. The same coefficient gives the overlap susceptibility of two independent square-lattice Ising layers.

[Read the paper (PDF)](manuscript.pdf) · [Expanded Markdown proof](manuscript.md) · [LaTeX source](manuscript.tex)

## Main result

Write $t_i=\tanh K_i$ and $(x,y,z)=(t_1^2,t_2^2,t_3^2)$. The single-interlayer slice of the reduced pressure $\Phi$ is

```math
B(x,y)=[z^1]\Phi(x,y,z)=\sum_{m\ge0}R_{m,1}(x)y^m,
\qquad \chi_{\mathrm{ov}}(x,y)=1+2B(x,y)=\sum_{\mathbf r\in\mathbb Z^2}C_{\mathrm{2D}}(\mathbf r)^2.
```

**Theorem A.** The coefficients $R_{m,1}$ are rational over $\mathbb Q$ and regular at $x=0$. At each primitive $k$-th root $\zeta$, for $k\ge2$, the first coefficient with a pole is $R_{m_k,1}$, where $m_k=\lfloor k^2/2\rfloor$. The pole is simple, with residue

```math
\mathrm{Res}_{x=\zeta}R_{m_k,1}(x)
=-\frac{A_k\zeta^{m_k+1}}{k(1-\zeta)^{2m_k}},
```

where $A_k=2^{2k-2}$ for odd $k$ and $A_k=2^{2k-1}$ for even $k$.

Corollaries B and C give non-D-finiteness for the slice and the anisotropic pressure with independent variables. Tu's [total transverse degree result](https://arxiv.org/abs/2611.37518) gives a first occurrence across all coefficients at $m+n=2k-1$. Theorem A fixes $n=1$, which gives a distinct threshold for $k\ge4$. For this comparison, the work of Li et al., and the prior literature on weakly coupled Ising layers, see the [manuscript](manuscript.md#52-related-work) and the [reference guide](papers/REFERENCES.md).

## Formalization and computational evidence

Lean 4 proves the ferromagnetic cylinder identity and applies it to the three-dimensional pressure. The end-to-end theorems verify Theorem A over $\mathbb C(x)$ and Corollaries B and C without a finite-cylinder hypothesis. The audit checks the theorem signatures and their axiom dependencies. [End-to-end theorems](lean/IsingDfinite/CubicIsingComplete.lean) · [Formalization scope](manuscript.md#53-lean-4-formalization)

The transfer-matrix checks test selected finite-field and numerical predictions for $k=4,5$. The literature benchmarks compare the overlap series and critical behavior with published results. These computations are independent checks of specific predictions and normalizations. The analytic proof handles the all-order claim.

| Material | Contents |
| --- | --- |
| [Manuscript (PDF)](manuscript.pdf), [LaTeX](manuscript.tex), and [expanded Markdown proof](manuscript.md) | Statements, proofs, and references |
| [Lean 4](lean/README.md) | Pinned toolchain, sources, build commands, and executable audits |
| [Symbolic and finite-field checks](scripts/resummation/README.md) | Low-order coefficient computations, archived data, and validation |
| [Transfer-matrix checks](scripts/theoremA-verify/README.md) | Java 26 programs, output snapshots, and literature benchmarks |
| [Cylinder cross-check](scripts/cylinder-crosscheck.mjs) | Numerical comparison of finite-cylinder correlation formulas |

## Reproduce the checks

Install [Elan](https://lean-lang.org/install/manual/) to obtain the pinned Lean and Mathlib versions. On a fresh checkout, run `lake exe cache get` from `lean/`. Then run [`.\lean\verify.ps1`](lean/verify.ps1) on Windows or [`./lean/verify.sh`](lean/verify.sh) on Linux and macOS from the repository root. [Lean verification guide](lean/README.md)

Run the following checks from the repository root with Node.js and Python 3.

```text
node scripts/cylinder-crosscheck.mjs
python -B scripts/resummation/validate_results.py
python -B scripts/resummation/r61_certificate_verify.py
```

Use the [Java reproduction guide](scripts/theoremA-verify/README.md) for the two cyclotomic pole checks and the literature comparison.

To rebuild the PDF, run the following commands from the repository root with a LaTeX distribution installed. The bibliography source is [`references.bib`](references.bib).

```text
pdflatex -halt-on-error manuscript.tex
bibtex manuscript
pdflatex -halt-on-error manuscript.tex
pdflatex -halt-on-error manuscript.tex
```

## Status, citation, and license

This is an AI-assisted research manuscript. AI tools contributed substantially to the initial derivations, formalization, and computational checks. A full line-by-line human review is planned.

### How to cite

> Amoiner (2026). *Exact All-Order Cyclotomic Poles and Residues of the Single-Interlayer 3D Ising Slice and 2D Squared Correlation Sum*. Research manuscript, not peer reviewed, version 0.2.0. [Versioned PDF](https://github.com/Amoiner/ising-overlap-poles/blob/v0.2.0/manuscript.pdf)

The citation uses the maintainer's GitHub handle. For computations and formalization, cite the matching repository tag or exact commit. Cite the original publications when relying on their formulas or benchmarks. [Citation metadata](CITATION.cff) · [Reference guide](papers/REFERENCES.md)

### License and third-party material

The [MIT License](LICENSE) applies to the project's original material. Preserve its copyright and license notices when redistributing that material. The cited publications and source benchmarks retain their original attribution and applicable rights. The repository links to the papers and records selected numerical values used in the comparisons.
