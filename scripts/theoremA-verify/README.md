# Transfer-Matrix Checks of Cyclotomic Poles and Overlap Susceptibility

The Java programs compute finite-width Ising transfer matrices and compare their output with Theorem A at $k=4,5$ and with published benchmarks for the overlap susceptibility. The transfer recurrences are independent of the two-dimensional form-factor expansion and finite-cylinder correlation identity. The [manuscript](../../manuscript.md) gives the analytic proof of the characteristic-zero pole theorem.

## Programs & Methods

1. **[`VerifyR81Strip3D.java`](VerifyR81Strip3D.java)** $\to$ [`r81_strip3d_results.json`](r81_strip3d_results.json) (49.75 s)
   - **Method:** Direct 3D simple-cubic open strip transfer matrix $T = D V$ on cross-section $a \times 2$ ($a = 7, 8, 9$, $2^{17} = 131{,}072$ even-parity Walsh states), computing $[u^{2m}w^2]\log\lambda(u,w)$ in the unsquared transverse variables via $a=9$ minus $a=8$ (and cross-checking stabilization $a=8-7 = a=9-8$ for $m \le 7$).
   - **Built-in sanity:** Exactly reproduces archived $R_{4,1}(x)$ at $x = 2, 7, 13$ (`32393, 14224, 937`) and $R_{6,1}(2) = 1367 \bmod 65521$.
   - **Exact finite-field Laurent coefficient checks:** Over three 30-bit primes $p \equiv 1 \pmod 4$ (`998244353`, `1000000009`, `1004535809`), the program selects one square root $i_p$ of $-1$ per prime. In the computed truncation, negative $\varepsilon$-powers of $R_{0,1},\ldots,R_{7,1}$ vanish at $x=i_p+\varepsilon$, while $R_{8,1}$ has vanishing $\varepsilon^{-18},\ldots,\varepsilon^{-2}$ coefficients and $\varepsilon^{-1}$ coefficient $-i_p/8$ (`260384053`, `178809715`, `567414398`). The corresponding normalized value is $1/2 \pmod p$. These computations do not directly test the other root $-i_p$, and finite-characteristic cancellations alone do not prove characteristic-zero regularity or pole simplicity.
   - **Numerical contour quadrature** around complex $x=i$ (8 points at radii $\rho=0.05,0.03,0.02$): the estimated residue magnitude for $R_{7,1}$ drops $0.1999\to3.36\times10^{-3}\to1.31\times10^{-4}$; the final $R_{8,1}$ estimate is $-0.0016607-0.1246255\,i$, compared with the prediction $-i/8$. No certified quadrature or rounding error bound is supplied.

2. **[`VerifyR121Strip2D.java`](VerifyR121Strip2D.java)** $\to$ [`r121_strip2d_results.json`](r121_strip2d_results.json) (181.76 s)
   - **Method:** Direct 2D open-strip transfer matrix on widths $W = 13$ minus $W = 12$ ($4{,}096$ states per parity sector) using the linked-cluster vertical-span identity up to $u^{2m-s}$, accelerated by 2D 64-point Cooley–Tukey NTT with Barrett reduction and parallel `V_W` edge sweeps.
   - **Built-in sanity:** Floating-point $W=2$ analytic benchmarks at $t=0.5$ use tolerance $10^{-13}$. When the saved 3D JSON is present, the $x=0.25$ comparison across $m=0,\ldots,8$ has archived `max_rel_diff = 2.2941e-13`; if that file is absent, the comparison is reported as skipped and its JSON error field is `null`. The real longitudinal sum is truncated at $r=50$, with no certified tail bound; higher recorded coefficients are numerical values.
   - **Exact finite-field sample checks:** The default run uses one prime, $p=1000000321$, and two distinct primitive fifth roots (exponents $e=1,2$ of the selected root). `--primes N` requests more primes; the program does not test all four roots. It computes $r\le82$ and checks cancellation of negative $\varepsilon$-powers within the stated $(r,s,u)$ truncation.
   - **Preselected polynomial test:** The degree-$72$ polynomial $Q(E)=(E-\zeta)^{25}(E-\zeta^2)^{21}(E-\zeta^3)^{17}(E-\zeta^4)^9$, whose exponents reflect the predicted lower-sector pattern, is checked at ten consecutive shifts $r_0=1,\ldots,10$. The archived outputs have $A_m(r_0)=0$ for $m=0,\ldots,11$ and $A_{12}(r_0)/Q(1)=256\zeta^{12}/(1-\zeta)^{24}$ (`757568181` for $e=1$, `602944261` for $e=2$), all modulo $p$. This is a finite sample agreement, not a proof that $Q(E)$ annihilates the whole distance sequence or a certification of the infinite-distance sum's residue. Legacy JSON keys containing `annihilator`, `norm_limit`, or `residue` describe this test and its prediction, subject to that boundary.

3. **[`VerifyLiteratureBenchmarks.java`](VerifyLiteratureBenchmarks.java)** $\to$ [`literature_benchmarks_results.json`](literature_benchmarks_results.json) (30.03 s)
   - **Method:** Direct 3D simple-cubic open strip ($a=9$ minus $a=8$) power-series DP at $x = v \pmod{v^{18}}$ over three 30-bit primes (`998244353`, `1000000009`, `1004535809`) with signed CRT reconstruction of $B_{a,b} = [v^a]R_{b,1}(v)$ ($a \le 17, b \le 8$), plus real-valued 3D strip (9-term) and 2D open-strip ($W=13$ minus $W=12$, 13-term, $r_{\max}=160$ and $224$) evaluation at $x_c$ for the anisotropic $K_2 = K_1/10$ benchmark.
   - **Exact & modular-CRT series checks (program-asserted):** Verifies $x \leftrightarrow y$ symmetry ($B_{a,b}=B_{b,a}$ for $0 \le a,b \le 8$), exact agreement with archived $R_{0,1},\dots,R_{4,1}$ through $v^{17}$, exact match with Oitmaa–Enting (1975, §4, Eqs. (33)–(34), p. 1106, and the zero-field free-energy table, Appendix p. 1112, specialized to two identical isotropic layers) through $v^6$ (`[1, 4, 36, 236, 1556, 9956, 62796]`), and exact $\mathbb{Z}$ agreement through $v^9$ (`391724, 2423700, 14899908`) directly from archived $R_{0,1},\dots,R_{4,1}$ via $B_{a,b}=B_{b,a}$. The higher terms $v^{10},\dots,v^{17}$ are recorded as three-prime CRT signed integer representatives (`isotropic_chi_ov_crt_coeffs_v0_to_v17`); unconditional characteristic-zero certification requires an a priori coefficient height bound below $\frac{1}{2}\prod p_i$ or an independent exact-integer computation. The [Oitmaa–Enting reference data](oitmaa-enting-reference.json) records the source table and the conversion to our series.
   - **Numerical critical-behavior checks (Padé outputs without program assertion thresholds or certified error bounds):**
     - **D1, isotropic Dlog–Padé.** The exact $v_c=3-2\sqrt{2}$ sets the scale $u=v/v_c$ and guides selection of the real pole nearest $u=1$. The seven reported fits give $v_c$ from about $0.17156546$ to $0.17165739$ and $\gamma_P$ from about $1.49918$ to $1.50993$. The reference values are $v_c\approx 0.17157288$ and $\gamma_P=3/2$.
     - **D2, isotropic amplitude.** Padé fits to $(v_c-v)^{3/2}\chi_{\mathrm{ov}}(v,v)$ fix both $v_c$ and $\gamma_P=3/2$ in advance. The nine estimates range from about $0.03836414$ to $0.03837099$. The comparison value uses $R_P\,2^{-9/4}(12-8\sqrt{2})^{3/2}\simeq 0.0383711$ with $R_P=0.32104\ldots$ from Table 5. Remark 0.3a of the [manuscript](../../manuscript.md#03-main-theorems-and-exact-scope) derives the conversion. [Delfino–Grinza, Eq. (7.16) and Table 5](https://arxiv.org/pdf/hep-th/0309129#page=26)
     - **E1, nine-term anisotropic series.** At $K_2=K_1/10$, the fits vary $y$ at fixed $x_c\approx 0.643034$. The reference is the finite-size estimate $\gamma_P/\nu=1.501(1)$ from the disorder-free anisotropic control $C_0$, with Ising $\nu=1$. The free-pole $[3/3]$, $[3/4]$, and $[4/3]$ fits give $\gamma_P\approx1.50418$, $1.50621$, and $1.42139$, respectively. Fixing the critical location at $y_c\approx0.01208753$ gives estimates from about $1.49944$ to $1.50040$. [Wiseman–Domany, Table I](https://arxiv.org/pdf/cond-mat/9411046#page=22)
     - **E2, thirteen-term anisotropic series.** The same command computes and archives both 13-coefficient arrays at $r_{\max}=160$ and $224$. The maximal relative differences are $1.99\times 10^{-12}$ between the 2D and 3D results for $m\le8$ and $5.08\times 10^{-12}$ between the two 2D truncations for $m\le12$. The six free-pole fits from $[4/4]$ through $[6/5]$ give $\gamma_P$ from about $1.50005$ to $1.50217$. The five fits of total Padé degree at least nine give estimates from about $1.50005$ to $1.50087$.
     - **Short-series diagnostic.** With $s=y/y_c$, two terms in the nine-term $[4/3]$ partial-fraction expansion are approximately $1.42139/(0.997394-s)$ and $0.08891/(1.077218-s)$. The free-pole estimate reads the strength of the first pole. The two-pole decomposition is a diagnostic of this rational approximant. E1 and E2 report the selected pole and the changes under fixing the critical location or increasing the series order.
     - *Scope:* These real-temperature checks test normalization and critical scaling and do not independently test Theorem A's complex cyclotomic poles for $k \ge 4$.

## Archived benchmark data

The two pole-check JSON snapshots above store the finite-field values and numerical cross-checks reported by their programs. The literature benchmark snapshot stores the reported Padé rows, the input series used for the fits, and both cutoff arrays for Check E2. The Oitmaa–Enting reference data records the source coefficients and their layer-symmetry weights.

## Reproducing (Java 26+, zero external libraries)

Run from the root of a checkout with Java 26 or newer. A successful default run overwrites the corresponding JSON snapshot in this directory. The programs use the retained [resummation data](../resummation/README.md) for cross-checks. Run the 3D strip program before the 2D pole program to compare their $x=0.25$ results in the same run.

On Unix with Bash, use a temporary class directory.

```bash
(
  set -e
  verify_classes=$(mktemp -d "${TMPDIR:-/tmp}/ising-overlap-poles.XXXXXXXX")
  trap 'rm -rf -- "$verify_classes"' EXIT

  javac -encoding UTF-8 -d "$verify_classes" \
    scripts/theoremA-verify/VerifyR81Strip3D.java \
    scripts/theoremA-verify/VerifyR121Strip2D.java \
    scripts/theoremA-verify/VerifyLiteratureBenchmarks.java
  java -Xmx6g -cp "$verify_classes" VerifyR81Strip3D
  java -Xmx4g -cp "$verify_classes" VerifyR121Strip2D
  java -Xmx6g -cp "$verify_classes" VerifyLiteratureBenchmarks
)
```

On Windows with PowerShell, use the same run order.

```powershell
$verifyClasses = Join-Path $env:TEMP ('ising-theoremA-' + [guid]::NewGuid().ToString('N'))
New-Item -ItemType Directory -Path $verifyClasses | Out-Null
javac -encoding UTF-8 -d $verifyClasses scripts/theoremA-verify/VerifyR81Strip3D.java
java -Xmx6g -cp $verifyClasses VerifyR81Strip3D

javac -encoding UTF-8 -d $verifyClasses scripts/theoremA-verify/VerifyR121Strip2D.java
java -Xmx4g -cp $verifyClasses VerifyR121Strip2D

javac -encoding UTF-8 -d $verifyClasses scripts/theoremA-verify/VerifyLiteratureBenchmarks.java
java -Xmx6g -cp $verifyClasses VerifyLiteratureBenchmarks
```
