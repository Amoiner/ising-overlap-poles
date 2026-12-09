# Lean 4 Formalization (`IsingDfinite`)

This directory contains the Lean 4.36.0 / Mathlib v4.36.0 formalization of the conditional derivation of **Main Theorem A** (over $\mathbb{C}(x)$, exact fixed-slice pole order $m_k = \lfloor k^2/2 \rfloor$ and nonzero residues) together with supplementary non-D-finiteness **Corollaries B and C** (`theoremB_*`, `theoremC_*`, `theoremsABC` in Lean: per-variable non-D-finiteness with remaining variables kept independent, for both reduced pressure and genuine logarithmic full pressure `fullPressurePrefactor c₀ + Φ_3D_FPS`) for the zero-field anisotropic 3D simple-cubic Ising model (`IsingDfinite`), explicitly parameterized by one published 2D finite-cylinder two-point correlation formula (`hFerro` or `hPara`).

## Toolchain & Setup

- **Lean toolchain:** `leanprover/lean4:v4.36.0` (pinned in [`lean-toolchain`](lean-toolchain))
- **Mathlib dependency:** `v4.36.0` (pinned in [`lakefile.toml`](lakefile.toml) and [`lake-manifest.json`](lake-manifest.json))

After cloning on a fresh machine with [Elan](https://lean-lang.org/install/manual/) installed:

```powershell
# Download precompiled Mathlib cache first so builds are fast
lake exe cache get

# Strict build + run all 7 audit / #print axioms checks
.\verify.ps1          # Windows PowerShell
# ./verify.sh        # Linux / macOS
```

## Module Map (28 Modules Total)

The default library root [`IsingDfinite.lean`](IsingDfinite.lean) imports the **25 complete mainline modules** covering Stages 1–3. Three additional **Stage 4** modules are built separately via `lake build IsingDfinite.KaufmanFermions` and are currently paused at `KaufmanFermions` §4c at the published literature boundary.

### Stage 1 — Purely Algebraic Poles & Non-D-Finiteness Core (8 modules)

| Module | Contents |
|---|---|
| [`PrimitiveRoots.lean`](IsingDfinite/PrimitiveRoots.lean) | Nonvanishing of `1 - ζ^j` (`0 < j < k`) at primitive `k`-th roots of unity. |
| [`Combinatorics.lean`](IsingDfinite/Combinatorics.lean) | Extremal partition `mMin`, `mPair`, `sectorPairs`, `topSectorPairs`, and Vandermonde Laurent constant term (`vandermonde_laurent_constant_term`). |
| [`RationalPoles.lean`](IsingDfinite/RationalPoles.lean) | Finite-Pole Lemma (`finite_pole_lemma`), principal part `T_k`, and exact simple-pole / nonzero-residue isolation (`lemma1_7_pole_and_residue`). |
| [`AlgebraicCore.lean`](IsingDfinite/AlgebraicCore.lean) | `RatSeries K = K(x)[[y]]` coefficient extraction and additive closure of `∂_x`-D-finiteness. |
| [`SquaringParity.lean`](IsingDfinite/SquaringParity.lean) | Iterated chain rule and parity projection (`squaring_parity_projection_XY`). |
| [`Dispersion.lean`](IsingDfinite/Dispersion.lean) | Algebraic dispersion factorization and candidate Vandermonde leading sums (`sum_leadingSectorSum_eq_principalPart`). |
| [`FormalSeries.lean`](IsingDfinite/FormalSeries.lean) | Multivariate `FPS1`/`FPS2`/`FPS3`, Taylor embeddings, $S_3$ symmetry, and non-rational `fullPressurePrefactor c₀`. |
| [`MainTheorems.lean`](IsingDfinite/MainTheorems.lean) | `SectorSumIsingData` interface, Main Theorem A (`theoremA_all_order_poles`), and supplementary Corollaries B–C (`theoremB_B_not_DFinite`, `theoremC_Phi_not_DFinite`, `theoremC_all_axes_not_DFinite`). |

### Stage 2A–2D & Finite-Volume Phase B — Form-Factor Analysis & Lattice Preliminaries (8 modules)

| Module | Contents |
|---|---|
| [`ComplexFormFactor.lean`](IsingDfinite/ComplexFormFactor.lean) | `n`-fold `torusIntegral`, holomorphic branch roots, leading Taylor coefficients, and infinite `(r, s)` geometric summation. |
| [`FormFactorHolomorphy.lean`](IsingDfinite/FormFactorHolomorphy.lean) | Exact `u`-parity, uniform-radius holomorphicity, and vanishing of odd / sub-leading Taylor coefficients. |
| [`InterlayerExpansion.lean`](IsingDfinite/InterlayerExpansion.lean) | Exact `[t₃^0]`, `[t₃^1] = 0`, and `[t₃^2]` Taylor coefficient `finiteVolumePhi_second_deriv_transInv` (`(2 : ℝ)⁻¹ * deriv (deriv (finiteVolumePhi L hL w)) 0 = (2 : ℝ)⁻¹ * ∑_{x ≠ 0} (corr2D w 0 x)^2`) on periodic $L$-layer stacks ($L \ge 3$). |
| [`ContourBounds.lean`](IsingDfinite/ContourBounds.lean) | Polyannulus bounds, radial Cauchy contour shift, uniform decay, Weierstrass $M$-test holomorphicity of `isingBSeries`, and finite-sector sum decomposition. |
| [`SectorRationality.lean`](IsingDfinite/SectorRationality.lean) | `ℂ(x)`-rationality and single-sector pole localization for each `S_{p,q}^{(m)}`, unifying into `ofPhysicalBSeries`. |
| [`HolomorphicBridge.lean`](IsingDfinite/HolomorphicBridge.lean) | Positive-real identification with `physFormFactorCn` / `physBSeries` and identity-theorem origin-regularity & Taylor-series discharge (`ofPhysicalFormFactorGerm`). |
| [`LayerSeamBound.lean`](IsingDfinite/LayerSeamBound.lean) | Open-vs-cyclic finite-volume partition sandwich and real seam bound `cyclic_open_pressure_abs_le`. |
| [`TorusLayer.lean`](IsingDfinite/TorusLayer.lean) | Concrete 2D square-torus bond weights, positivity, spin-flip symmetry, and specialized seam bound. |

### Stage 2E — Infinite-Volume 3D Simple-Cubic Ising Cluster Expansion (4 modules)

| Module | Contents |
|---|---|
| [`TorusSAWBound.lean`](IsingDfinite/TorusSAWBound.lean) | 2D van der Waerden expansion, Griffiths I nonnegativity, uniform SAW decay (`corr2D_torusLayerWeight_saw_bound`), and dominated convergence. |
| [`ClusterExpansion.lean`](IsingDfinite/ClusterExpansion.lean) | Abstract Kotecký–Preiss (1986) & Penrose (1967) tree-graph convergence, holomorphicity, and exponential polymer log identity. |
| [`CubicPolymers.lean`](IsingDfinite/CubicPolymers.lean) | Concrete 3D simple-cubic box `Box3D L M`, directional sublattice parity, connected-subgraph counting, and Kotecký–Preiss verification on `cubicRadius = 1/1000`. |
| [`CubicClusterLimit.lean`](IsingDfinite/CubicClusterLimit.lean) | Uniform complex limits of `phiCycSq` / `phiOpenSq` to `phiInfSq`, complex seam bound `(2M)^{-1}`, $S_3$ symmetry of `Φ_3D_FPS`, Cauchy extraction of `B_3D`, and conditional `cubic_3d_ising_theoremsABC` / `cubic_3d_ising_all_axes_not_DFinite` (assuming the pointwise 2D torus-to-PF limit `hPartIII`). |

### Stage 3 — Heat-Bath Locality, Cylinder Width Limit & Analytic Continuation (5 modules)

| Module | Contents |
|---|---|
| [`PartIIILocality.lean`](IsingDfinite/PartIIILocality.lean) | Abstract single-bond heat-bath disagreement iteration and assembly helper. |
| [`CylinderTransfer.lean`](IsingDfinite/CylinderTransfer.lean) | Rectangular $A \times N$ torus transfer matrix `transferMat`, symmetric Perron–Frobenius theorem, and longitudinal limit `cylCorr2D_transfer`. |
| [`TorusCylinderLocality.lean`](IsingDfinite/TorusCylinderLocality.lean) | Maximal Bernoulli heat-bath coupling on finite boxes, exponential boundary decay, and torus-to-cylinder comparison (`tendsto_torus_sub_cylCorr2D_transfer`). |
| [`CylinderWidthLimit.lean`](IsingDfinite/CylinderWidthLimit.lean) | Finite-circumference spectral sums (`cylCorr2D_ferro`, `cylCorr2D_para`), $O(N^{-2})$ periodic midpoint quadrature, and `N → ∞` convergence (`tendsto_cylCorr2D_para_to_physCorr2D`). |
| [`CylinderAnalyticContinuation.lean`](IsingDfinite/CylinderAnalyticContinuation.lean) | Riesz-projection holomorphicity across $t_c = (1-u)/(1+u)$, Remark 6.2 continuation (`cylCorr2D_transfer_eq_para_of_ferro`), and the four top-level conditional 3D Ising entrypoints (`cubic_3d_ising_{theoremsABC,all_axes_not_DFinite}_of_{ferro,para}_cylinder`) proving Theorem A over `ℂ(x)` and per-variable non-D-finiteness with remaining variables independent from `hFerro` (or `hPara`). |

### Stage 4 — Partial Formalization of the External Cylinder Input (3 modules, paused at literature boundary)

| Module | Contents |
|---|---|
| [`EllipticTheta.lean`](IsingDfinite/EllipticTheta.lean) | Elliptic parametrization matching `physGamma`, Frobenius elliptic Cauchy determinant, and four-point Pfaffian identity. |
| [`EllipticIsingMatrix.lean`](IsingDfinite/EllipticIsingMatrix.lean) | Ising kernel identities, exact `|det A| = ξ ξ_T`, invertibility of `A`, and skew-symmetric formula for `A⁻¹ B`. |
| [`KaufmanFermions.lean`](IsingDfinite/KaufmanFermions.lean) | Kaufman transfer-matrix factorization, NS/R CAR operators, intertwiners, Bogoliubov spin conjugation, and NS/R spin-parity identities through §4c (Ramond translation retains $\zeta$ as a premise; physical vacuum eigenvalues, Perron identification, and general squared matrix elements remain unformalized). |

## Audit Scripts & Kernel Replay

- [`Stage1Audit.lean`](Stage1Audit.lean) — `#print axioms` and witness demonstrating why the initial bridge lacked origin/first-order constraints.
- [`Stage1RepairAudit.lean`](Stage1RepairAudit.lean) — `#print axioms` and checks for `SectorSumIsingData`, `Φ₄` pole separation, and `fullPressurePrefactor`.
- [`Stage2CAudit.lean`](Stage2CAudit.lean) — `#print axioms`, independent even Taylor rationality, and `u = 0` chain-limit normalization check.
- [`PhaseAAudit.lean`](PhaseAAudit.lean) — `#print axioms`, holomorphic germ checks, `1/x` negative control, and finite-volume torus seam checks.
- [`Stage2EAudit.lean`](Stage2EAudit.lean) — `#print axioms` for the 3D cluster expansion and Part III locality interface.
- [`Stage3Audit.lean`](Stage3Audit.lean) — `#print axioms` for Stage 3 plus `boltzmann_transfer_entry_eq` comparing Lean's normalized matrix to the standard Boltzmann transfer matrix.
- [`Stage4Audit.lean`](Stage4Audit.lean) — `#print axioms` for Stage 4 plus `exists_normalized_vacua_with_spin_parity`.

Optional kernel replay via `leanchecker` (replace paths as needed for your OS):

```powershell
$env:LEAN_NUM_THREADS = '1'
$checker = Join-Path $env:USERPROFILE '.elan\toolchains\leanprover--lean4---v4.36.0\bin\leanchecker.exe'
lake env $checker IsingDfinite
lake env $checker IsingDfinite.KaufmanFermions
```
