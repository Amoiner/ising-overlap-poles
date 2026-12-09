# Exact All-Order Cyclotomic Poles and Residues of the Single-Interlayer 3D Ising Slice and 2D Squared Correlation Sum

**Research manuscript · Not peer reviewed · Version 0.1.0 · 9 December 2026**

Public repository and versioned citation. [Amoiner/ising-overlap-poles](https://github.com/Amoiner/ising-overlap-poles) · [Version 0.1.0](https://github.com/Amoiner/ising-overlap-poles/tree/v0.1.0)

AI tools assisted with the initial derivations, Lean formalization, and computational checks. A full line-by-line human review is planned. The accompanying code states the external finite-cylinder input explicitly (Remark 0.4 and §5.3).

## Abstract

We study the zero-field, nearest-neighbor ferromagnetic Ising model on the simple cubic lattice $\mathbb{Z}^3$ with independent directional couplings $(K_1, K_2, K_3)$, high-temperature variables $t_i = \tanh K_i$ and $x_i = t_i^2$, bulk reduced pressure $\Phi(x,y,z)$, full per-site pressure $p_{\mathrm{full}}(x,y,z)$, and single-interlayer slice $B(x,y) = [z^1]\Phi(x,y,z) = \sum_{m \ge 0} R_{m,1}(x) y^m$—equivalently half the infinite-plane 2D squared spin-correlation sum $\frac{1}{2}\sum_{(r,s)\ne(0,0)} C_{\mathrm{2D}}(r,s;t_1,t_2)^2$. Combining a high-temperature 3D cluster expansion, a local comparison to a finite-circumference 2D Ising cylinder, and complex contour-shifted form-factor analysis—taking as its single external input the published exact 2D finite-cylinder two-point correlation formula (Iorgov–Lisovyy 2011; Bugrij–Lisovyy 2004)—we prove as our **Main Theorem (Theorem A)** an exact all-order cyclotomic pole-and-residue characterization of the fixed single-interlayer slice:
1. **(Main Theorem — Theorem A)** For every $m \ge 0$, $R_{m,1}(x) \in \mathbb{Q}(x)$ is regular at $x = 0$, and for every integer $k \ge 2$ and every primitive $k$-th root of unity $\zeta \in \mathbb{C}$, $R_{m,1}(x)$ is regular at $\zeta$ for all $m < m_k := \lfloor k^2 / 2 \rfloor$, whereas at the exact first-occurrence order $m = m_k$ it has a simple pole at $\zeta$ with explicit nonzero residue $-A_k \zeta^{m_k+1} / (k(1-\zeta)^{2m_k})$ ($A_k = 2^{2k-2}$ for odd $k$, $2^{2k-1}$ for even $k$). Unlike the total-transverse-degree threshold $m + n = 2k - 1$ (Tu 2026), which coincides with $m_k + 1$ only at $k = 2, 3$ ($3, 5$), the fixed-$[z^1]\Phi$ slice obeys the quadratic threshold $m_k + 1 = \lfloor k^2/2 \rfloor + 1$ for all $k \ge 4$ (beginning at $R_{8,1}$ for $k = 4$, total degree $9$ vs. $7$).

As **supplementary corollaries providing independent form-factor proof and conditional Lean 4 verification** of zero-field 3D Ising non-D-finiteness (proven in stronger multivariate/nonlinear forms contemporaneously by Tu 2026 and Li–Li–Qi–Sun 2026):
2. **(Supplementary Corollary B)** With $y$ (resp. $t_2$) kept independent, $B(x,y)$ is not $\partial_x$-D-finite over $\mathbb{C}(x,y)$, and $B(t_1^2,t_2^2)$ is not $\partial_{t_1}$-D-finite over $\mathbb{C}(t_1,t_2)$; hence neither is jointly D-finite.
3. **(Supplementary Corollary C)** With the remaining variables kept independent, neither $\Phi$ nor $p_{\mathrm{full}}$ is $\partial_{x_i}$-D-finite over $\mathbb{C}(x,y,z)$ (or $\partial_{t_i}$-D-finite over $\mathbb{C}(t_1,t_2,t_3)$) for any $i \in \{1,2,3\}$; hence neither is jointly D-finite in $(x,y,z)$ or $(t_1,t_2,t_3)$.

These results do **not** address the isotropic diagonal $\Phi(v,v,v)$, $e^\Phi$, or nonlinear algebraic differential equations. In the accompanying Lean 4 formalization, the 25 mainline modules verify the 3D complex cluster limit, Theorem A (over $\mathbb{C}(x)$), and Corollaries B–C (named `theoremB_*`/`theoremC_*` in Lean), explicitly parameterized by the published finite-cylinder formula (`hFerro` or `hPara`).

---

## 0. Conventions, Scope, and Exact Statement of Main Results

### 0.1 Variables and Definitions

Let $K_1, K_2, K_3 \in \mathbb{R}_{>0}$ denote dimensionless ferromagnetic nearest-neighbor Ising couplings on the simple cubic lattice $\mathbb{Z}^3$ at zero external magnetic field ($H = 0$). Define the high-temperature variables and their squares:
```math
t_i := \tanh K_i \in (0,1), \qquad x_i := t_i^2 \in (0,1) \qquad (i = 1, 2, 3).
```
When working in the two-dimensional $(1,2)$-layer or the interlayer expansion, we write:
```math
t := t_1, \qquad u := t_2, \qquad w := t_3, \qquad x := t^2, \qquad y := u^2, \qquad z := w^2.
```
Throughout, we reserve $z = t_3^2$ for the interlayer variable, $\zeta$ for roots of unity (or local complex arguments in Section 4), and $\omega_j = e^{iq_j}$ for unit-circle momentum variables.

For $L \in 2\mathbb{Z}_{\ge 1}$ (even, so $\mathbb{T}_L^2$ is bipartite) and $M \in \mathbb{Z}_{\ge 1}$, let $\mathbb{T}_L^2 := (\mathbb{Z}/L\mathbb{Z})^2$ be the $L \times L$ periodic 2D torus, and let $\Lambda_{L,M} := \mathbb{T}_L^2 \times \{1, \dots, M\}$ be a stack of $M$ layers with periodic boundary conditions within each layer and open boundary conditions between layers $1$ and $M$. Denote the normalized finite-volume partition function and reduced pressure by
```math
Z_{L,M}^{\mathrm{norm}}(t,u,w) := \frac{Z_{L,M}(K_1,K_2,K_3)}{2^{ML^2}(\cosh K_1)^{ML^2}(\cosh K_2)^{ML^2}(\cosh K_3)^{(M-1)L^2}},
```
```math
\Phi_{L,M}(x,y,z) := \frac{1}{ML^2}\log Z_{L,M}^{\mathrm{norm}}(t,u,w),
```
which depends only on $(x,y,z) = (t^2,u^2,w^2)$ because every even subgraph of $\Lambda_{L,M}$ (with $L$ even) contains an even number of edges in each coordinate direction: flipping spins $\sigma(i_1,i_2,i_3) \mapsto (-1)^{i_a}\sigma(i_1,i_2,i_3)$ along coordinate axis $a \in \{1,2,3\}$ negates $K_a$ (hence $t_a \mapsto -t_a$) while fixing the other two couplings and leaving $Z_{L,M}$ invariant. In the high-temperature thermodynamic limit $L, M \to \infty$ ($L$ even), the **bulk reduced pressure** is
```math
\Phi(x,y,z) := \lim_{L,M\to\infty}\Phi_{L,M}(x,y,z) = \sum_{m,n\ge 0} R_{m,n}(x)\, y^m z^n \in \mathbb{Q}[[x,y,z]],
```
where we show in Parts IV–V (Theorem A) that each $R_{m,1}(x)$ lies in $\mathbb{Q}(x)$ and is regular at $x = 0$ (the accompanying Lean formalization works over $\mathbb{C}[[x,y,z]]$ and $\mathbb{C}(x)$; see Remark 0.4 and §5.3). The **full per-site pressure** is
```math
p_{\mathrm{full}}(x,y,z) := \log 2 - \frac{1}{2}\bigl(\log(1-x) + \log(1-y) + \log(1-z)\bigr) + \Phi(x,y,z).
```
The **interlayer $z^1$-coefficient** (equivalently, the **2D squared correlation / overlap sum**) is
```math
B(x,y) := [z^1]\Phi(x,y,z) = \sum_{m\ge 0} R_{m,1}(x)\, y^m \in \mathbb{Q}[[x,y]].
```

### 0.2 Definition of D-Finiteness

Let $K$ be a field of characteristic $0$ (below $K = \mathbb{C}$), and let $\mathbf{x} = (x_1, \dots, x_r)$.
- **Definition 0.1 ($\partial_{x_j}$-D-finite):** A formal power series $F \in K[[\mathbf{x}]]$ is **$\partial_{x_j}$-D-finite** over $K(\mathbf{x})$ if there exists a nonzero differential operator
  ```math
  L = \sum_{i=0}^s c_i(\mathbf{x})\,\partial_{x_j}^i \in K[\mathbf{x}]\langle \partial_{x_j}\rangle \setminus \{0\}
  ```
  such that $L F = 0$ in $K[[\mathbf{x}]]$.
- **Definition 0.2 (Jointly D-finite / holonomic):** $F \in K[[\mathbf{x}]]$ is **jointly D-finite** if the $K(\mathbf{x})$-subspace of $\mathrm{Frac}(K[[\mathbf{x}]])$ spanned by all partial derivatives $\{\partial^{\boldsymbol{\alpha}} F : \boldsymbol{\alpha} \in \mathbb{N}^r\}$ has finite dimension over $K(\mathbf{x})$.

Equivalently (by linear dependence of $F, \partial_{x_j} F, \dots, \partial_{x_j}^d F$ over $K(\mathbf{x})$ and clearing denominators in $K[\mathbf{x}]$), any jointly D-finite series is $\partial_{x_j}$-D-finite for every $j \in \{1, \dots, r\}$.

### 0.3 Main Theorems and Exact Scope

#### Primary Result

**Theorem A (All-Order Primitive Root-of-Unity Poles, First-Occurrence Orders, and Residues of $`R_{m_k,1}`$):**

For every integer $`m \ge 0`$, $`R_{m,1}(x) \in \mathbb{Q}(x)`$ and is regular at $`x = 0`$. Moreover, for every integer $`k \ge 2`$, setting
```math
m_k := \left\lfloor\frac{k^2}{2}\right\rfloor, \qquad A_k := \begin{cases} 2^{2k-2}, & k\text{ odd}, \\ 2^{2k-1}, & k\text{ even}, \end{cases} \qquad T_k(x) := \frac{A_k\, x^{m_k + k}}{(1-x)^{2m_k}(1-x^k)},
```
every lower-order coefficient $`R_{m,1}(x)`$ ($`m < m_k`$) lies in $`\mathbb{Q}\bigl[x, x^{-1}, (1-x)^{-1}, \prod_{\ell=1}^{k-1}(1-x^\ell)^{-1}\bigr]`$ and is regular at every primitive $`k`$-th root of unity $`\zeta \in \mathbb{C}`$, while $`R_{m_k,1}(x) - T_k(x)`$ also belongs to $`\mathbb{Q}\bigl[x, x^{-1}, (1-x)^{-1}, \prod_{\ell=1}^{k-1}(1-x^\ell)^{-1}\bigr]`$. In particular, at every primitive $`k`$-th root of unity $`\zeta \in \mathbb{C}`$ ($`k \ge 2`$), $`R_{m_k,1}(x)`$ has its first pole—a simple pole with nonzero residue
```math
\mathrm{Res}_{x=\zeta} R_{m_k,1}(x) = -\frac{A_k\, \zeta^{m_k+1}}{k(1-\zeta)^{2m_k}} \ne 0.
```

At $`\zeta_k := e^{2\pi i/k}`$ ($`k \ge 2`$), because $`m_k`$ is always even and $`(1-\zeta_k)^{2m_k} = (2\sin(\pi/k))^{2m_k}\,\zeta_k^{m_k}`$, Theorem A predicts the explicit normalized limit $`\lim_{x\to\zeta_k}(1-x^k)R_{m_k,1}(x) = A_k / (2\sin(\pi/k))^{2m_k}`$:

| $`k`$ | First order $`m_k = \lfloor k^2/2\rfloor`$ | Fixed-slice total degree $`m_k+1`$ (vs. Tu's $`2k-1`$) | $`A_k`$ | Normalized limit $`\lim_{x\to\zeta_k}(1-x^k)R_{m_k,1}(x)`$ | Ordinary residue $`\mathrm{Res}_{x=\zeta_k} R_{m_k,1}(x)`$ | Independent check status |
|---|---|---|---|---|---|---|
| $`2`$ | $`2`$ ($`R_{2,1}`$) | $`3`$ (vs. $`3`$) | $`8`$ | $`1/2`$ | $`1/4`$ | Hansel et al. (1987, Eq. (21)); `scripts/resummation/`; Tu Table 2 |
| $`3`$ | $`4`$ ($`R_{4,1}`$) | $`5`$ (vs. $`5`$) | $`16`$ | $`16/81`$ | $`-16\zeta_3/243`$ | `r41_resummation.py` (exact $`\mathbb{Q}(x)`$); Tu Table 2 |
| $`4`$ | $`8`$ ($`R_{8,1}`$) | $`9`$ (vs. $`7`$) | $`128`$ | $`1/2`$ | $`-i/8`$ | 3D open-strip Laurent checks at one chosen root of $x^2+1$ per prime (3 primes) and approximate Cauchy quadrature around $i$ (`VerifyR81Strip3D.java`) |
| $`5`$ | $`12`$ ($`R_{12,1}`$) | $`13`$ (vs. $`9`$) | $`256`$ | $`\dfrac{256(161+72\sqrt{5})}{15625} \approx 5.27560`$ | $`-\dfrac{256(161+72\sqrt{5})}{78125}\,\zeta_5`$ | 2D open-strip transfer (`W=13-12`) with a preselected degree-72 shift polynomial, checked over 10 shifts at two distinct primitive roots in $\mathbb{F}_{1000000321}$ (`VerifyR121Strip2D.java`) |

**Remark 0.3a (Physical Interpretation and Published Benchmarks of Theorem A).**

**Weak-interlayer response of 3D stacked layers and open bilayers.** In the bulk high-temperature pressure germ, the bond term $-\frac{1}{2}\log(1-z)$ restores the zero-displacement contribution $\frac12 C_{\mathrm{2D}}(0,0)^2 = \frac12$ to the coefficient of $z$ in the full pressure.

```math
\left.\frac{\partial p_{\mathrm{full}}}{\partial z}\right|_{z=0} = \frac{1}{2} + B(x,y) = \frac{1}{2}\sum_{\mathbf{r}\in\mathbb{Z}^2} C_{\mathrm{2D}}(\mathbf{r}; t_1, t_2)^2
```

For an open bilayer, Proposition 2.1 with $M=2$ and the corresponding bond term give a coefficient of $\frac{1}{4}(1+2B)$ per site. The second derivative with respect to the dimensionless coupling $K_3$ at zero is twice the coefficient of $z$, since $z=\tanh^2 K_3=K_3^2+O(K_3^4)$. This weak-interlayer second-order identity has well-established precedents in the statistical-mechanics literature—see Abe (1970, §3–4) for the 3D stacked-layer perturbation and Oitmaa–Enting (1975, Eq. (33) and Appendix, specialized to two identical isotropic layers) for the low-order bilayer series.

**2D replica-overlap susceptibility and static structure factor.** Defining the 2D static magnetic structure factor $S(\mathbf{q}; t_1,t_2) := \sum_{\mathbf{r}\in\mathbb{Z}^2} C_{\mathrm{2D}}(\mathbf{r}; t_1,t_2)e^{-i\mathbf{q}\cdot\mathbf{r}}$, Parseval's identity gives its squared $L^2$ norm at real physical couplings.

```math
\chi_{\mathrm{ov}}^{(2\mathrm{D})}(x,y) := \sum_{\mathbf{r}\in\mathbb{Z}^2} C_{\mathrm{2D}}(\mathbf{r}; t_1,t_2)^2 = \int_{[0,2\pi]^2} \frac{d^2\mathbf{q}}{(2\pi)^2}\, \lvert S(\mathbf{q}; t_1,t_2)\rvert^2.
```

For two independent zero-field paramagnetic replicas $\sigma,\tau$, the overlap variable $Q_{\mathbf r}=\sigma_{\mathbf r}\tau_{\mathbf r}$ has $\mathrm{Cov}(Q_{\mathbf 0},Q_{\mathbf r})=C_{\mathrm{2D}}(\mathbf r)^2$, so this is their overlap susceptibility (equivalently, the polarization susceptibility $\chi_P$ at the decoupled point of the 2D Ashkin–Teller model, or the Ising bubble diagram; see Di Francesco–Saleur–Zuber 1987, Wiseman–Domany 1995, Delfino–Grinza 2004, and Duminil-Copin–Panis 2025). Near the high-temperature origin it equals $1+2B$. The uniform magnetic susceptibility for a dimensionless field is $S(\mathbf 0)$.

**Fermion-sector threshold and coefficient pole accumulation.** In the expansion around decoupled 1D Ising chains ($y=u^2\to 0$), Proposition 4.2 gives the factor $u^{(n^2-1)/2}$ for each odd $n$-particle sector. Proposition 4.4 localizes the possible finite poles of a sector pair $(p,q)$ to $x=0$ and to zeros of $1-x^\ell$ with $\ell=(p+q)/2$. By Theorem A, each primitive $k$-th root ($k\ge2$) first occurs as a pole at $m_k=\lfloor k^2/2\rfloor$, and its pole in $R_{m_k,1}$ is simple. The finite poles of the coefficients $R_{j,1}$ for $0\le j\le m$, taken together, are the roots of unity of orders up to $\lfloor\sqrt{2m+1}\rfloor$, including $x=1$ from $R_{0,1}$. These sets become dense on the unit circle as $m$ grows. The analogy with Nickel (1999) concerns the growing sets of singularities of individual terms in the expansion of the 2D uniform susceptibility; a natural boundary for $B(\cdot,y)$ at fixed nonzero $y$ requires a separate argument (Tracy–Widom 2014, Introduction).

A root that has already appeared can acquire a higher-order pole in a later coefficient. The exact low-order resummation gives $R_{3,1}(x)=P(x)/((1-x)^7(1+x)^3)$ with $P(-1+\varepsilon)=32-160\varepsilon+368\varepsilon^2+O(\varepsilon^3)$. Expanding $(2-\varepsilon)^{-7}$ gives
```math
R_{3,1}(-1+\varepsilon)
=\frac{1}{4\varepsilon^3}-\frac{3}{8\varepsilon^2}+\frac{1}{4\varepsilon}+O(1).
```
The leading coefficient $1/4$ confirms a triple pole at $x=-1$. [Exact rational expression](scripts/resummation/extended_results.json) · [Resummation code](scripts/resummation/extend_resummation.py)

**Published-literature cross-validation.** As an independent normalization and real-temperature critical-behavior check ([transfer-matrix code](scripts/theoremA-verify/VerifyLiteratureBenchmarks.java) and [benchmark output](scripts/theoremA-verify/literature_benchmarks_results.json)), the direct 3D open-strip transfer matrix ($a=9$ minus $a=8$, three 30-bit primes `998244353, 1000000009, 1004535809` with CRT reconstruction) yields signed integer representatives $B_{a,b} = [v^a]R_{b,1}(v)$ ($a\le 17, b\le 8$) satisfying $B_{a,b}=B_{b,a}$ ($a,b\le 8$) and matching the archived exact rational formulas $R_{0,1},\dots,R_{4,1}$ through $v^{17}$. On the isotropic diagonal $x=y=v$, $\chi_{\mathrm{ov}}(v,v) = 1 + 4v + 36v^2 + 236v^3 + 1556v^4 + 9956v^5 + 62796v^6 + O(v^7)$ agrees through $v^6$ with the coefficients obtained from Oitmaa–Enting (1975, §4, Eqs. (33)–(34), p. 1106, and the zero-field free-energy table in the Appendix, p. 1112). For this comparison, set their two intralayer variables equal to $t$, with $v=t^2$. The full per-spin pressure of the open bilayer has $[w^2]p_{\mathrm{full}}=\chi_{\mathrm{ov}}/4$. The interlayer bond term contributes $1/4$, so the expansion is $1+4\sum_{\ell,m}a_{\ell,m,2}t^{\ell+m}$ for $\chi_{\mathrm{ov}}$. The [reference data](scripts/theoremA-verify/oitmaa-enting-reference.json) records the table entries reconstructed from the indexed scan text, their symmetry weights, and the resulting coefficients. The coefficients through $v^9$ ($v^7,v^8,v^9 = 391724, 2423700, 14899908$) are independently verified over $\mathbb{Z}$ from the archived $R_{0,1},\dots,R_{4,1}$ via $B_{a,b}=B_{b,a}$; the higher terms $v^{10}\dots v^{17}$ are three-prime CRT integer representatives (certifying them unconditionally in characteristic zero would require an a priori coefficient height bound or an independent exact-integer computation).

Using the 18-term isotropic series, Dlog–Padé approximants $[6/6]\dots[8/8]$ (rescaled by $u=v/v_c$ with pole selection near $u=1$) yield $v_c \in [0.171565, 0.171657]$ and $\gamma_P \in [1.4992, 1.5099]$ (with $[7/8],[8/7]$ giving $v_c \approx 0.171582$, $\gamma_P \approx 1.5021$, compared with $v_c=3-2\sqrt{2}\approx 0.171573$ and $\gamma_P=3/2$). Biased Padé approximants of $(v_c-v)^{3/2}\chi_{\mathrm{ov}}(v,v)$ assuming exact $v_c$ and $\gamma_P=3/2$ yield $[6/6]\dots[9/8]$ estimates in $[0.0383641, 0.0383710]$ ($[7/8]\dots[9/8]$ in $[0.0383700, 0.0383710]$), numerically consistent with the comparison value derived below.

Delfino–Grinza (2004, Eq. (7.16) and Table 5) give $R_P=0.32104\dots$ at the Ising decoupling point, where $R_P$ is the critical limit of $\chi_P^+/(\xi_\sigma^+ M_P^-)^2$. Here $\xi_\sigma^+$ is the exponential spin correlation length above the transition and $M_P^-$ is the spontaneous polarization below it. Compare the two sides at the same leading distance $\delta=|K-K_c|$. In lattice units the $q=0$ gap in Eq. (3.1) gives $(\xi_\sigma^+)^{-1}=2(K^*-K)\sim4\delta$ above the transition. Below it, $M_P^-=M_\sigma^2$ and Yang's magnetization formula gives $M_P^-=(1-\sinh^{-4}(2K))^{1/4}\sim(8\sqrt{2}\,\delta)^{1/4}$. It follows that $\delta^{3/2}\chi_{\mathrm{ov}}\to 2^{-9/4}R_P$. Since $v=\tanh^2 K$ obeys $(dv/dK)|_{K_c}=12-8\sqrt{2}$, the amplitude in our variable is
```math
\lim_{v\uparrow v_c}(v_c-v)^{3/2}\chi_{\mathrm{ov}}(v,v)
=R_P\,2^{-9/4}(12-8\sqrt{2})^{3/2}\simeq 0.0383711 .
```
The decimal comparison uses the digits displayed in Table 5. [Delfino–Grinza, Eq. (7.16) and Table 5](https://arxiv.org/pdf/hep-th/0309129#page=26)

At the anisotropic critical point $K_2=K_1/10$ ($x_c\approx 0.643034, y_c\approx 0.0120875$, corresponding to Wiseman–Domany's 1995 pure anisotropic control $C_0$, where finite-size Monte Carlo gives $\gamma_P/\nu=1.501(1)$ and $\nu=1$), direct 3D-strip evaluation of $R_{0,1}(x_c),\dots,R_{8,1}(x_c)$ with 9-term $y$-direction Dlog–Padé gives $[3/3]: (y_c=0.0120920, \gamma_P=1.5042)$, $[3/4]: (0.0120980, 1.5062)$, and the outlier $[4/3]: (0.0120560, 1.4214, -5.24\%)$; a partial-fraction calculation for $[4/3]$ splits the critical-region weight across two nearby real poles ($1.4214/(0.9974-s) + 0.0889/(1.0772-s)$, $s=y/y_c$), whereas biasing the same 9 terms at $y_c$ gives $1.4994\text{–}1.5004$, and extending to 13 terms via the 2D strip ($W=13$ minus $W=12$, $r_{\max}=224$, Check E2) concentrates the six higher-order free-pole estimates $[4/4]\dots[6/5]$ in $1.50005\text{–}1.50217$ (with the five highest orders $[4/5]\dots[6/5]$ in $1.50005\text{–}1.50087$). These real-temperature checks test normalization and critical scaling and do not independently verify Theorem A's complex cyclotomic poles for $k\ge 4$.

#### Supplementary Consequences (Independent Non-D-Finiteness Verification)

In light of Z. C. Tu ([`arXiv:2611.37518`](https://arxiv.org/html/2611.37518v1)) and J. Li, Y. Li, Y. Qi, and H.-Y. Sun ([`arXiv:2612.02396`](https://arxiv.org/html/2612.02396v1)), who contemporaneously established stronger non-D-finiteness / differential-transcendence results in zero field (see §5.2), the two non-D-finiteness consequences below serve here as supplementary corollaries and independent form-factor / Lean 4 cross-verification (retaining `theoremB_*`/`theoremC_*`/`theoremsABC` in Lean identifier names):

- **Corollary B (Non-D-Finiteness of the 2D Squared Correlation Sum):**  
  With $y$ kept independent, the bivariate series $B(x,y) = \sum_{m\ge 0} R_{m,1}(x) y^m = \frac{1}{2}\sum_{(r,s)\in\mathbb{Z}^2\setminus\{(0,0)\}} C_{\mathrm{2D}}(r,s;t,u)^2$ is not $\partial_x$-D-finite over $\mathbb{C}(x,y)$, and with $u$ kept independent, $B(t^2,u^2)$ is not $\partial_t$-D-finite over $\mathbb{C}(t,u)$; hence neither is jointly D-finite in $(x,y)$ or in $(t,u)$.

- **Corollary C (All-Axes and Joint Non-D-Finiteness of the 3D Anisotropic Ising Pressure):**  
  With the remaining two variables kept independent, for every $i \in \{1,2,3\}$, neither the zero-field simple-cubic anisotropic 3D Ising reduced pressure $\Phi(x_1,x_2,x_3)$ nor the full per-site pressure $p_{\mathrm{full}}(x_1,x_2,x_3)$ is $\partial_{x_i}$-D-finite over $\mathbb{C}(x_1,x_2,x_3)$, and neither $\Phi(t_1^2,t_2^2,t_3^2)$ nor $p_{\mathrm{full}}(t_1^2,t_2^2,t_3^2)$ is $\partial_{t_i}$-D-finite over $\mathbb{C}(t_1,t_2,t_3)$; hence neither is **jointly D-finite** in $(x_1,x_2,x_3)$ or in $(t_1,t_2,t_3)$.

**Explicit Non-Claims:** Theorem A and Corollaries B–C do **not** imply that the isotropic specialization $\Phi(v,v,v)$ is non-D-finite (cf. Rechnitzer 2006, §4), do **not** imply that $\Lambda = e^\Phi$ is non-D-finite, and do **not** rule out nonlinear algebraic differential equations (differential transcendence).

**Remark 0.4 (Paper Proof vs. Lean 4 Formalization Scope):** While this manuscript states Theorem A over $\mathbb{Q}(x)$ and cites the published 2D finite-cylinder two-point correlation formula (External Theorem IL / Bugrij–Lisovyy Eqs. (37)–(39)), the Lean 4 formalization (Section 5.3) aligns with the following four precise boundaries:
1. Lean proves Theorem A over $\mathbb{C}(x)$ (`SectorRationality.lean`), which suffices identically for Corollaries B and C (`theoremB_*` and `theoremC_*` in Lean) in $\mathbb{C}[[x,y]]$ and $\mathbb{C}[[x,y,z]]$. The manuscript establishes rationality over $\mathbb{Q}(x)$ in Proposition 4.4 and §5.1.
2. Proposition 2.1 in the text treats open $M$-layer stacking with prefactor $(M-1)/(2M)$; Lean formalizes periodic $M$-layer stacking (coefficient $1/2$ in `InterlayerExpansion.lean`), bounds the finite-volume open-vs-periodic pressure difference on real couplings (`LayerSeamBound.lean`) and complex couplings by $(2M)^{-1}$ on $|t_i| \le r_0^{\mathrm{Lean}} := 10^{-3}$ (`CubicClusterLimit.lean`, vs. $r_0 = 1/100$ in the text), and establishes a common infinite-volume limit.
3. The Lean top-level theorems (`cubic_3d_ising_theoremsABC_of_{ferro,para}_cylinder` and `cubic_3d_ising_all_axes_not_DFinite_of_{ferro,para}_cylinder` in `CylinderAnalyticContinuation.lean`, whose names retain `theoremsABC`) take the published finite-circumference 2D cylinder correlation equality explicitly as a hypothesis (`hFerro` or `hPara`), and prove full-pressure non-D-finiteness for `fullPressurePrefactor c₀` with arbitrary constant `c₀ : ℂ` (specializing to `c₀ = log 2`).
4. The archived October 2026 symbolic strip-transfer suite in `scripts/resummation/` covers $R_{m,1}$ in $\mathbb{Q}(x)$ through $m = 4$, and `scripts/resummation/r61_certificate.py` checks $R_{6,1}$ modulo $65521$ (finding no nondivisibility witness modulo $65521$, which by itself cannot exclude a pole in characteristic zero). Independent transfer-matrix checks at $k=4$ and $k=5$ are in `scripts/theoremA-verify/`. For $k=4$, `VerifyR81Strip3D.java` compares 3D open strips ($a=9$ and $a=8$) and checks the Laurent coefficients, including the predicted residue, at one chosen root of $x^2+1$ in each of three finite fields. It also approximates the residue by Cauchy quadrature around complex $i$. For $k=5$, `VerifyR121Strip2D.java` uses the 2D open-strip width difference ($W=13$ minus $W=12$) and tests a preselected degree-72 shift polynomial over ten shifts at two distinct primitive fifth roots in $\mathbb{F}_{1000000321}$. For those shifts, the filtered values are zero for $m\le11$ and give the predicted normalized coefficient for $m=12$ after division by $Q(1)$. The script also compares the 2D and 3D strip values at $x=0.25$ (`max_rel_diff = 2.29e-13`). An infinite recurrence or characteristic-zero identity requires a separate proof. None of these scripts enter the analytical or Lean 4 proofs of Theorem A or Corollaries B–C.

---

## Part I: Purely Algebraic Layer

Every lemma in Part I is completely self-contained, characteristic-$0$ algebraic, and uses zero complex analysis.

### Lemma 1.1 (Coefficient Extraction Preserves $\partial_x$-D-Finiteness)

**Statement:** Let $F(x,y,z) = \sum_{n\ge 0} F_n(x,y)\, z^n \in \mathbb{C}[[x,y,z]]$ be $\partial_x$-D-finite over $\mathbb{C}(x,y,z)$. Then for every $n_0 \in \mathbb{N}$, the coefficient $F_{n_0}(x,y) \in \mathbb{C}[[x,y]]$ is $\partial_x$-D-finite over $\mathbb{C}(x,y)$.

**Proof:** Let $L \in \mathbb{C}[x,y,z]\langle \partial_x\rangle \setminus \{0\}$ satisfy $L F = 0$. Write $L = z^r \sum_{j=0}^d z^j L_j$ where $r, d \in \mathbb{N}$, $L_j \in \mathbb{C}[x,y]\langle\partial_x\rangle$, and $L_0 \ne 0$. Let $s := \mathrm{ord}_{\partial_x}(L_0) \in \mathbb{N}$, and write $L_0 = \sum_{i=0}^s a_i(x,y)\partial_x^i$ with $a_s \in \mathbb{C}[x,y] \setminus \{0\}$.

Embed $\mathbb{C}[[x,y]]$ into its fraction field $\mathcal{K} := \mathrm{Frac}(\mathbb{C}[[x,y]])$, viewed as a vector space over $E := \mathbb{C}(x,y) = \mathrm{Frac}(\mathbb{C}[x,y]) \subset \mathcal{K}$. Note that $\partial_x$ extends uniquely as a derivation on $\mathcal{K}$ preserving $E$ and $\mathbb{C}[[x,y]]$. For each $n \in \mathbb{N}$, define the $E$-subspace
```math
V_n := \mathrm{span}_E \bigl\{\partial_x^i F_m : 0 \le m \le n,\; i \in \mathbb{N}\bigr\} \subset \mathcal{K},
```
with the convention $V_{-1} := \{0\}$. We prove by induction on $n \in \mathbb{N}$ that $\dim_E V_n \le (n+1)s$.

Comparing the coefficient of $z^{r+n}$ in $L F = 0$ yields
```math
L_0 F_n = -\sum_{j=1}^{\min(n,d)} L_j F_{n-j}.
\tag{1.1}
```
By definition, $V_{n-1}$ is closed under multiplication by $\mathbb{C}[x,y]$ and under $\partial_x$, hence $L_j F_{n-j} \in V_{n-1}$ for all $1 \le j \le \min(n,d)$, and thus $\partial_x^k(L_0 F_n) \in V_{n-1}$ for all $k \in \mathbb{N}$. Let
```math
W_n := V_{n-1} + \mathrm{span}_E\{F_n, \partial_x F_n, \dots, \partial_x^{s-1} F_n\} \subset \mathcal{K}
```
(when $s = 0$, the second summand is $\{0\}$). We prove by inner induction on $k \in \mathbb{N}$ that $\partial_x^{s+k} F_n \in W_n$. By Leibniz's rule,
```math
\partial_x^k(L_0 F_n) = a_s\,\partial_x^{s+k} F_n + \sum_{q=0}^{s+k-1} b_{k,q}(x,y)\,\partial_x^q F_n
```
for polynomials $b_{k,q} \in \mathbb{C}[x,y]$. Since $\partial_x^k(L_0 F_n) \in V_{n-1} \subseteq W_n$, $\partial_x^q F_n \in W_n$ for all $0 \le q < s+k$ (by definition for $q < s$ and inner induction for $s \le q < s+k$), and $a_s \in E^\times$, dividing by $a_s$ gives $\partial_x^{s+k} F_n \in W_n$.

Hence $V_n = W_n$, so $\dim_E V_n \le \dim_E V_{n-1} + s \le (n+1)s$.

Applying this at $n = n_0$, the $(n_0+1)s + 1$ elements $F_{n_0}, \partial_x F_{n_0}, \dots, \partial_x^{(n_0+1)s} F_{n_0} \in V_{n_0}$ are linearly dependent over $E = \mathbb{C}(x,y)$. Clearing a common denominator in $\mathbb{C}[x,y]$ gives a nonzero operator $\widetilde{L} \in \mathbb{C}[x,y]\langle\partial_x\rangle$ with $\widetilde{L} F_{n_0} = 0$. $\square$

---

### Lemma 1.2 (Finite-Pole Lemma via Discrete Valuations)

For any $\zeta \in \mathbb{C}$, let $v_\zeta : \mathbb{C}(x) \to \mathbb{Z} \cup \{+\infty\}$ denote the discrete valuation at $x = \zeta$ (so $v_\zeta((x-\zeta)^e p/q) = e$ when $p(\zeta)q(\zeta) \ne 0$, and $v_\zeta(0) = +\infty$). Note that $v_\zeta(f) \ge 0$ iff $f$ has no pole at $\zeta$, and $v_\zeta(f) = -e < 0$ iff $f$ has a pole of order $e$ at $\zeta$.

**Sublemma 1.2a (Valuation of Derivatives):** For any $f \in \mathbb{C}(x)$ and $\zeta \in \mathbb{C}$:
1. If $v_\zeta(f) \ge 0$, then $v_\zeta(\partial_x f) \ge 0$.
2. If $v_\zeta(f) = -e$ with $e \in \mathbb{Z}_{\ge 1}$, then $v_\zeta(\partial_x^i f) = -(e + i)$ for all $i \in \mathbb{N}$.

*Proof:* If $f = 0$, (1) holds trivially ($v_\zeta(0) = +\infty$) and (2) is vacuous. For $f \ne 0$, write $f = (x-\zeta)^m p/q$ with $m \in \mathbb{Z}$ and $p(\zeta)q(\zeta) \ne 0$. Then
```math
\partial_x f = (x-\zeta)^{m-1}\frac{m p q + (x-\zeta)(p' q - p q')}{q^2}.
```
If $m \ge 1$, the numerator is divisible by $1$ and $m-1 \ge 0$; if $m = 0$, the first term vanishes and $(x-\zeta)$ cancels, giving $v_\zeta(\partial_x f) \ge 0$. If $m = -e \le -1$, then at $x = \zeta$ the numerator evaluates to $-e\,p(\zeta)q(\zeta) \ne 0$ (since $\mathrm{char}\mathbb{C} = 0$), so $v_\zeta(\partial_x f) = -(e+1)$. Induction on $i$ yields (2). $\square$

**Statement of Lemma 1.2:** Let $B(x,y) = \sum_{m\ge 0} b_m(x)\, y^m \in \mathbb{C}[[x,y]]$ where each $b_m \in \mathbb{C}(x)$ is regular at $x = 0$ (i.e., $v_0(b_m) \ge 0$, embedded into $\mathbb{C}[[x]]$ via the injective differential ring homomorphism $\mathbb{C}[x]_{(x)} \hookrightarrow \mathbb{C}[[x]]$). Suppose $B$ is $\partial_x$-D-finite over $\mathbb{C}(x,y)$. Then there exists a finite set $S \subset \mathbb{C}$ such that $v_\zeta(b_m) \ge 0$ for all $m \in \mathbb{N}$ and all $\zeta \in \mathbb{C} \setminus S$.

**Proof:** Let $M \in \mathbb{C}[x,y]\langle\partial_x\rangle \setminus \{0\}$ satisfy $M B = 0$. Factor out the largest power of $y$ dividing $M$, writing $M = y^r \sum_{j=0}^d y^j M_j$ with $M_j \in \mathbb{C}[x]\langle\partial_x\rangle$ and $M_0 = \sum_{i=0}^s a_i(x)\partial_x^i \ne 0$, where $a_s \in \mathbb{C}[x]\setminus\{0\}$ ($s \ge 0$). Define the finite set
```math
S := \{\zeta \in \mathbb{C} : a_s(\zeta) = 0\}.
```
Fix $\zeta \in \mathbb{C} \setminus S$, so $v_\zeta(a_s) = 0$ and $v_\zeta(p) \ge 0$ for all $p \in \mathbb{C}[x]$. We prove $v_\zeta(b_m) \ge 0$ by strong induction on $m \in \mathbb{N}$.

Comparing $[y^{r+m}]$ in $MB = 0$ in $\mathbb{C}[[x]]$ and pulling back along the injective differential embedding $\mathbb{C}[x]_{(x)} \hookrightarrow \mathbb{C}[[x]]$ gives in $\mathbb{C}(x)$:
```math
M_0 b_m = -\sum_{j=1}^{\min(m,d)} M_j b_{m-j}.
\tag{1.2}
```
By the induction hypothesis and Sublemma 1.2a(1), $v_\zeta(M_j b_{m-j}) \ge 0$ for all $1 \le j \le \min(m,d)$, so $v_\zeta(M_0 b_m) \ge 0$.

Suppose for contradiction that $v_\zeta(b_m) = -e < 0$. By Sublemma 1.2a(2):
- $v_\zeta(a_s \partial_x^s b_m) = v_\zeta(a_s) + v_\zeta(\partial_x^s b_m) = -(e+s)$;
- for every $0 \le i < s$, $v_\zeta(a_i \partial_x^i b_m) \ge -(e+i) > -(e+s)$.

By the strict ultrametric triangle inequality, $v_\zeta(M_0 b_m) = -(e+s) < 0$, contradicting $v_\zeta(M_0 b_m) \ge 0$. $\square$

---

### Lemma 1.3 (Variable-Squaring Parity Projection)

**Statement:** Let $r \ge 1$, let $F(x_1,\dots,x_r) \in \mathbb{C}[[x_1,\dots,x_r]]$, and define $\widetilde{F}(t_1,\dots,t_r) := F(t_1^2,\dots,t_r^2) \in \mathbb{C}[[t_1,\dots,t_r]]$. If $\widetilde{F}$ is $\partial_{t_1}$-D-finite over $\mathbb{C}(t_1,\dots,t_r)$, then $F$ is $\partial_{x_1}$-D-finite over $\mathbb{C}(x_1,\dots,x_r)$.

**Proof:** Let $L \in \mathbb{C}[t_1,\dots,t_r]\langle\partial_{t_1}\rangle \setminus \{0\}$ satisfy $L \widetilde{F} = 0$. Give $t_1$ and $\partial_{t_1}$ $\mathbb{Z}/2\mathbb{Z}$-degree $1$ in the first component, and each $t_j$ ($j \ge 2$) degree $1$ in the $j$-th component. Decompose $L = \sum_{\varepsilon \in (\mathbb{Z}/2\mathbb{Z})^r} L_\varepsilon$ into homogeneous parity components. Since $\widetilde{F}$ has parity $(0,\dots,0)$, $L_\varepsilon \widetilde{F}$ has pure parity $\varepsilon$; hence $L_\varepsilon \widetilde{F} = 0$ for every $\varepsilon$. Choose $\varepsilon$ with $L_\varepsilon \ne 0$.

Factor out $\prod_{j=2}^r t_j^{\varepsilon_j}$ (a non-zero-divisor in $\mathbb{C}[[t_1,\dots,t_r]]$) and, if $\varepsilon_1 = 1$, multiply on the left by $t_1$. We obtain a nonzero operator
```math
\widetilde{L} = \sum_{k=0}^s c_k(t_1, x_2, \dots, x_r)\,\partial_{t_1}^k \in \mathbb{C}[t_1, x_2, \dots, x_r]\langle\partial_{t_1}\rangle \setminus \{0\}
```
with $\widetilde{L}\widetilde{F} = 0$, $c_s \ne 0$, and each $c_k(t_1, x_2,\dots,x_r)$ having parity $k \pmod 2$ in $t_1$.

By induction on $k \in \mathbb{N}$, on any series of the form $G(t_1^2, x_2, \dots, x_r)$ the chain rule $\partial_{t_1} = 2t_1\partial_{x_1}$ yields
```math
\partial_{t_1}^k \bigl(G(t_1^2, x_2, \dots, x_r)\bigr) = \sum_{j=0}^k p_{k,j}(t_1)\,(\partial_{x_1}^j G)(t_1^2, x_2, \dots, x_r),
```
where $p_{k,j} \in \mathbb{Q}[t_1]$ has pure parity $k \pmod 2$ and $p_{k,k}(t_1) = (2t_1)^k$. Substituting into $\widetilde{L}\widetilde{F} = 0$, every product $c_k(t_1, x_2,\dots,x_r) p_{k,j}(t_1)$ is even in $t_1$, hence lies in $\mathbb{C}[x_1,\dots,x_r]$ (with $x_1 = t_1^2$), and the coefficient of $\partial_{x_1}^s F$ is $c_s(t_1, x_2,\dots,x_r)(2t_1)^s \ne 0$. Since $G(t_1^2,\dots,t_r^2) = 0 \implies G(x_1,\dots,x_r) = 0$ in $\mathbb{C}[[x_1,\dots,x_r]]$, this yields a nonzero operator in $\mathbb{C}[x_1,\dots,x_r]\langle\partial_{x_1}\rangle$ annihilating $F$. $\square$

---

### Lemma 1.4 (Additive Invariance with Respect to $-\frac{1}{2}\log(1-x_i)$)

**Statement:** For each coordinate $i \in \{1,2,3\}$ (identifying $(x_1, x_2, x_3) = (x, y, z)$), the set of $\partial_{x_i}$-D-finite series in $\mathbb{C}[[x_1,x_2,x_3]]$ is a $\mathbb{C}$-vector space, and $H(x_1,x_2,x_3) := \log 2 - \frac{1}{2}\bigl(\log(1-x_1) + \log(1-x_2) + \log(1-x_3)\bigr)$ is $\partial_{x_i}$-D-finite. Consequently, for each $i \in \{1,2,3\}$, $p_{\mathrm{full}} = H + \Phi$ is $\partial_{x_i}$-D-finite over $\mathbb{C}(x_1,x_2,x_3)$ iff $\Phi$ is $\partial_{x_i}$-D-finite over $\mathbb{C}(x_1,x_2,x_3)$.

**Proof:** Fix $i \in \{1,2,3\}$. By the $n = 0$ Leibniz-division argument of Lemma 1.1 (with $x_i$ as the differentiated variable), $F \in \mathbb{C}[[x_1,x_2,x_3]]$ is $\partial_{x_i}$-D-finite iff $\mathrm{span}_{\mathbb{C}(x_1,x_2,x_3)}\{\partial_{x_i}^k F : k \in \mathbb{N}\}$ is finite-dimensional over $\mathbb{C}(x_1,x_2,x_3)$ (with dimension $\le \mathrm{ord}_{\partial_{x_i}}(L)$). For any $F_1, F_2$ with spans of dimensions $\le d_1, d_2$, the span for $F_1 + F_2$ lies in their sum and has dimension $\le d_1 + d_2$, hence is $\partial_{x_i}$-D-finite. Direct differentiation gives $((1-x_i)\partial_{x_i}^2 - \partial_{x_i}) H = 0$, so $H$ is $\partial_{x_i}$-D-finite. $\square$

---

### Lemma 1.5 (Vandermonde Laurent Constant Term)

**Statement:** For any integers $n \ge 1$ and $s \in \mathbb{Z}$, in the Laurent polynomial ring $\mathbb{Z}[\omega_1^{\pm 1}, \dots, \omega_n^{\pm 1}]$,
```math
[\omega_1^0 \cdots \omega_n^0]\left((\omega_1\cdots\omega_n)^s \prod_{1\le i \lt j\le n} \left(-\frac{(\omega_i - \omega_j)^2}{\omega_i \omega_j}\right)\right) = \delta_{s,0}\, n!.
```

**Proof:** Note the identity $-\frac{(\omega_i - \omega_j)^2}{\omega_i \omega_j} = (\omega_j - \omega_i)(\omega_j^{-1} - \omega_i^{-1})$. Hence the product equals $\Delta(\boldsymbol{\omega})\,\Delta(\boldsymbol{\omega}^{-1})$, where $\Delta(\boldsymbol{\omega}) := \prod_{1\le i \lt j\le n}(\omega_j - \omega_i) = \sum_{\pi \in S_n} \mathrm{sgn}(\pi)\prod_{j=1}^n \omega_j^{\pi(j)-1}$ (the standard Vandermonde determinant). Therefore
```math
(\omega_1\cdots\omega_n)^s \Delta(\boldsymbol{\omega})\Delta(\boldsymbol{\omega}^{-1}) = \sum_{\pi,\sigma \in S_n} \mathrm{sgn}(\pi)\mathrm{sgn}(\sigma) \prod_{j=1}^n \omega_j^{s + \pi(j) - \sigma(j)}.
```
A term contributes to $[\omega_1^0\cdots\omega_n^0]$ iff $s + \pi(j) - \sigma(j) = 0$ for all $j = 1,\dots,n$. Summing over $j$ gives $ns + \sum_j \pi(j) - \sum_j \sigma(j) = ns = 0$, forcing $s = 0$ and then $\pi = \sigma$. For $s = 0$, the constant term is $\sum_{\pi \in S_n} \mathrm{sgn}(\pi)^2 = n!$. $\square$

---

### Lemma 1.6 (Extremal Partition Lemma)

For odd integers $p, q \ge 1$, define
```math
a_n := \frac{n^2 - 1}{2} \in 2\mathbb{Z}_{\ge 0} \quad (n \ge 1\text{ odd}), \qquad m(p,q) := \frac{a_p + a_q}{2} = \frac{p^2 + q^2 - 2}{4} \in 2\mathbb{Z}_{\ge 0}.
```
For any integer $\ell \ge 1$, set $m_\ell := \lfloor \ell^2/2 \rfloor$.

**Statement:**
1. For all odd $p, q \ge 1$ with $\ell := (p+q)/2$, we have $m(p,q) \ge m_\ell$, with equality **if and only if**:
   - $(p,q) = (\ell, \ell)$ when $\ell$ is odd;
   - $(p,q) \in \{(\ell-1, \ell+1), (\ell+1, \ell-1)\}$ when $\ell \ge 2$ is even.
2. The sequence $(m_\ell)_{\ell \ge 1}$ is strictly increasing: $m_{\ell+1} - m_\ell \ge 2$ for all $\ell \ge 1$.

**Proof:** Write $d := (p - q)/2 \in \mathbb{Z}$, so $p = \ell + d$, $q = \ell - d$, $d \equiv \ell + 1 \pmod 2$, and $|d| \le \ell - 1$. Then
```math
m(p,q) = \frac{(\ell+d)^2 + (\ell-d)^2 - 2}{4} = \frac{\ell^2 + d^2 - 1}{2}.
```
- If $\ell$ is odd, then $d$ is even, so $d^2 \ge 0$ with unique equality at $d = 0$, giving $m(p,q) \ge (\ell^2 - 1)/2 = m_\ell$ and $(p,q) = (\ell,\ell)$.
- If $\ell \ge 2$ is even, then $d$ is odd, so $d^2 \ge 1$ with equality iff $d = \pm 1$, giving $m(p,q) \ge \ell^2/2 = m_\ell$ and $(p,q) \in \{(\ell-1,\ell+1), (\ell+1,\ell-1)\}$.
- For (2): if $\ell = 2j \ge 2$, $m_{2j+1} - m_{2j} = (2j^2+2j) - 2j^2 = 2j \ge 2$; if $\ell = 2j - 1 \ge 1$, $m_{2j} - m_{2j-1} = 2j^2 - (2j^2 - 2j) = 2j \ge 2$. $\square$

---

### Lemma 1.7 (Rational Pole and Residue Isolation)

**Statement:** Let $k \ge 2$ and let $\zeta \in \mathbb{C}$ be a primitive $k$-th root of unity (so $\zeta^k = 1$, $\zeta \ne 0, 1$, and $\zeta^\ell \ne 1$ for $1 \le \ell < k$). Let $T_k(x) := \frac{A_k x^{m_k+k}}{(1-x)^{2m_k}(1-x^k)}$ with $A_k \in \mathbb{Z}_{>0}$, and suppose $R(x) \in \mathbb{Q}(x)$ satisfies
```math
R(x) - T_k(x) \in \mathbb{Q}\!\left[x, x^{-1}, (1-x)^{-1}, \prod_{\ell=1}^{k-1}(1-x^\ell)^{-1}\right].
```
Then $v_\zeta(R) = -1$ (simple pole at $x = \zeta$) with residue
```math
\mathrm{Res}_{x=\zeta} R(x) = -\frac{A_k\, \zeta^{m_k+1}}{k(1-\zeta)^{2m_k}} \ne 0.
```

**Proof:** Every factor $x$, $1-x$, and $1-x^\ell$ ($1 \le \ell < k$) is nonzero at $x = \zeta$, so $v_\zeta(R - T_k) \ge 0$. For $T_k(x)$, $x^{m_k+k}$ and $(1-x)^{2m_k}$ are nonzero at $x = \zeta$, while $\frac{d}{dx}(1-x^k)\big|_{x=\zeta} = -k\zeta^{k-1} \ne 0$, so $v_\zeta(1 - x^k) = 1$. Hence $v_\zeta(T_k) = -1$, and by the ultrametric inequality $v_\zeta(R) = -1$. The residue is
```math
\mathrm{Res}_{x=\zeta} R(x) = \mathrm{Res}_{x=\zeta} T_k(x) = \frac{A_k \zeta^{m_k+k}}{(1-\zeta)^{2m_k}(-k\zeta^{k-1})} = -\frac{A_k \zeta^{m_k+1}}{k(1-\zeta)^{2m_k}} \ne 0. \qquad \square
```

---

## Part II: Bridge from 3D Anisotropic Pressure to 2D Squared Correlation Sum

### Proposition 2.1 (Finite-Volume Interlayer Expansion)

**Statement:** For all $L \in 2\mathbb{Z}_{\ge 1}$, $M \in \mathbb{Z}_{\ge 1}$, and all $t, u \in [0, 1)$,
```math
[w^2]\,\Phi_{L,M}(t^2, u^2, w^2) = \frac{M-1}{2M} \sum_{r \in \mathbb{T}_L^2 \setminus \{0\}} C_L(0, r; t, u)^2,
```
where $C_L(v, v'; t, u) := \langle \sigma_v \sigma_{v'} \rangle_{\mathbb{T}_L^2; t, u}$ is the two-point spin correlation of the 2D Ising model on $\mathbb{T}_L^2$.

**Proof:** By $\exp(K_3 \sigma\sigma') = (\cosh K_3)(1 + w\sigma\sigma')$, the ratio $Z_{L,M}^{\mathrm{norm}}(t,u,w)/Z_{L,M}^{\mathrm{norm}}(t,u,0)$ equals the expectation over $M$ independent 2D Ising layers on $\mathbb{T}_L^2$ of
```math
\prod_{\ell=1}^{M-1}\prod_{v \in \mathbb{T}_L^2} (1 + w\,\sigma_{\ell,v}\sigma_{\ell+1,v}).
```
Expanding in powers of $w$:
- At order $w^1$: each term $\langle \sigma_{\ell,v}\sigma_{\ell+1,v}\rangle_0 = \langle\sigma_{\ell,v}\rangle_0\langle\sigma_{\ell+1,v}\rangle_0 = 0$ by global spin-flip symmetry of each independent layer.
- At order $w^2$: only unordered pairs of distinct interlayer bonds contribute. If the two bonds connect different layer pairs, at least one layer carries a single spin, giving expectation $0$. If they connect the same layer pair $(\ell, \ell+1)$ at distinct sites $v \ne v'$, layer independence gives $\langle \sigma_{\ell,v}\sigma_{\ell,v'}\rangle_0 \langle\sigma_{\ell+1,v}\sigma_{\ell+1,v'}\rangle_0 = C_L(v,v';t,u)^2$.

Hence $[w^1](Z_{L,M}^{\mathrm{norm}}/Z_{L,M,0}^{\mathrm{norm}}) = 0$ and
```math
[w^2]\log\frac{Z_{L,M}^{\mathrm{norm}}(t,u,w)}{Z_{L,M}^{\mathrm{norm}}(t,u,0)} = \frac{M-1}{2}\sum_{\substack{v,v'\in\mathbb{T}_L^2\\ v\ne v'}} C_L(v,v';t,u)^2 = \frac{(M-1)L^2}{2}\sum_{r\in\mathbb{T}_L^2\setminus\{0\}} C_L(0,r;t,u)^2.
```
Dividing by $ML^2$ completes the proof. $\square$

**Remark 2.1a (Periodic Interlayer Stacking):** Under periodic stacking across **even** $M \ge 4$ layers ($\mathbb{T}_L^2 \times (\mathbb{Z}/M\mathbb{Z})$), the alternating-layer spin flip $\sigma(\ell, v) \mapsto (-1)^\ell \sigma(\ell, v)$ maps $w \mapsto -w$ while leaving every intralayer coupling unchanged (and excluding odd winding powers $w^M$), so $\Phi_{L,M}^{\mathrm{cyc}}$ is even in $w$ and remains a function of $(x,y,z) = (t^2,u^2,w^2)$. Because all $M$ interlayer interfaces appear symmetrically in the sum over $\ell \in \mathbb{Z}/M\mathbb{Z}$, the $w^2$ Taylor coefficient is
```math
[w^2]\,\Phi_{L,M}^{\mathrm{cyc}}(t^2,u^2,w^2) = \frac{1}{2}\,\partial_w^2 \Phi_{L,M}^{\mathrm{cyc}}\big|_{w=0} = \frac{1}{2}\sum_{r \in \mathbb{T}_L^2\setminus\{0\}} C_L(0,r;t,u)^2,
```
where $\frac{1}{2}$ is the factor multiplying $\sum_{r\ne 0} C_L(0,r;t,u)^2$ in this Taylor coefficient (as a $w$-derivative formula $\frac{1}{2}\partial_w^2\Phi_{L,M}^{\mathrm{cyc}}\big|_{w=0}$, the same relation already holds for any layer count $M \ge 3$). In Lean 4, `InterlayerExpansion.lean` proves this exact second-derivative coefficient identity in `finiteVolumePhi_second_deriv_transInv` (whose layer-count parameter `L ≥ 3` corresponds to $M \ge 3$ here), while `CubicPolymers.lean` / `CubicClusterLimit.lean` specialize to even periodic boxes `Box3D L M` ($L, M \ge 4$ even), `LayerSeamBound.lean` bounds the real-parameter open-vs-periodic seam difference, and `CubicClusterLimit.lean` proves the complex $(2M)^{-1}$ seam bound and convergence to the common bulk pressure.

---

### Lemma 2.2 (Elementary Self-Avoiding Walk Bound for $C_L$)

**Statement:** For all $L \in 2\mathbb{Z}_{\ge 1}$, all $t, u \in [0, \frac{1}{8}]$, and all $r \in \mathbb{T}_L^2$ (identified with its minimum-$\ell^1$-norm representative in $\mathbb{Z}^2$),
```math
0 \le C_L(0, r; t, u) \le 2\cdot 2^{-\|r\|_1}.
```

**Proof:** For $r = 0$, $C_L(0,0;t,u) = 1 \le 2$ trivially. For $r \ne 0$, in the high-temperature even-subgraph expansion on $\mathbb{T}_L^2$,
```math
C_L(0, r; t, u) = \frac{\sum_{\Gamma : \partial\Gamma = \{0,r\}} t^{|\Gamma_1|} u^{|\Gamma_2|}}{\sum_{\Gamma : \partial\Gamma = \emptyset} t^{|\Gamma_1|} u^{|\Gamma_2|}}.
```
Every edge-set $\Gamma$ with $\partial\Gamma = \{0,r\}$ contains a simple (self-avoiding) path $\gamma$ from $0$ to $r$, and $\Gamma' := \Gamma \setminus \gamma$ satisfies $\partial\Gamma' = \emptyset$. Since $t, u \ge 0$, every term is nonnegative, so summing over all pairs $(\gamma, \Gamma')$ gives an upper bound (each vertex of $\mathbb{T}_L^2$ has degree $4$, including parallel edges at $L=2$):
```math
0 \le C_L(0, r; t, u) \le \sum_{\gamma : 0 \to r \text{ SAW}} t^{|\gamma_1|} u^{|\gamma_2|} \le \sum_{\ell = \|r\|_1}^\infty 4^\ell \left(\frac{1}{8}\right)^\ell = \frac{2^{-\|r\|_1}}{1 - 1/2} = 2\cdot 2^{-\|r\|_1}. \qquad \square
```

---

### Proposition 2.3 (High-Temperature Convergence & Analytic Bridge)

**Combinatorial Polymer Bound and High-Temperature Cluster Expansion:** Let polymers be finite connected nonempty even subgraphs $\gamma$ of $\mathbb{Z}^3$ (with vertex set $V(\gamma)$ and edge set $E(\gamma)$, $|E(\gamma)| = n \ge 4$), carrying activity $z(\gamma) = t^{|E_1(\gamma)|} u^{|E_2(\gamma)|} w^{|E_3(\gamma)|}$. Every $n$-edge connected even subgraph containing a fixed vertex $v_0$ admits an Eulerian tour starting at $v_0$; since $\mathbb{Z}^3$ has degree $6$, at most $6^n$ polymers of $n$ edges contain $v_0$, and each satisfies $|V(\gamma)| \le n$. On the tridisk $\mathcal{D}_{r_0} := \{(t,u,w)\in\mathbb{C}^3 : |t|, |u|, |w| \le r_0\}$ with $r_0 = \frac{1}{100} < \frac{1}{8}$, choosing Kotecký–Preiss weight $a(\gamma) = |V(\gamma)| \le n$ gives the exponentially strengthened weighted sum
```math
\sum_{\gamma \ni v_0} |z(\gamma)|\, e^{a(\gamma) + |V(\gamma)|} \le \sum_{n=4}^\infty (6 e^2 r_0)^n < 1,
```
which (upon summing over $v_0 \in V(\gamma_0)$) strictly implies the standard polymer-level Kotecký–Preiss criterion $\sum_{\gamma \not\sim \gamma_0}|z(\gamma)| e^{a(\gamma) + |V(\gamma)|} \le |V(\gamma_0)| = a(\gamma_0)$ with extra tail weight $e^{|V(\gamma)|}$. By the Kotecký–Preiss cluster expansion theorem (Kotecký–Preiss 1986) and Dobrushin's uniqueness theorem (Dobrushin 1968):
1. On $\mathcal{D}_{r_0}$, the finite-volume cluster expansion for $\Phi_{L,M}(t^2,u^2,w^2)$ ($L$ even) converges absolutely and uniformly with exponential cluster tails (and uniformly bounded pinned sums over clusters containing any given vertex). Distributing each cluster's Ursell weight equally among its vertices expresses $\Phi_{L,M}$ as a volume average of rooted cluster sums; truncating to diameter $\le R$, vertices at distance $> R$ from the open boundary (with $L > 2R$ so periodic winding along $\mathbb{T}_L^2$ requires diameter $> R$) agree identically with the infinite-lattice truncated sum up to tail $e^{-R}$, while the boundary fraction within distance $R$ of the open faces is $O(R/M)$ and seam/winding clusters contribute at most $O(M^{-1})$ plus exponential tails in $L$. Taking $L, M \to \infty$ ($L$ even; e.g., $R \asymp \log M$ or uniform Cauchy bounds on $L, M \to \infty$) yields uniform convergence to the bulk reduced pressure $\Phi(t^2,u^2,w^2)$, which is holomorphic on $\mathcal{D}_{r_0}$ and invariant under all $S_3$ permutations of $(t^2, u^2, w^2)$. Moreover, at each fixed total degree $d$ in $(x,y,z)$, every contributing Mayer cluster has total edge multiplicity $2d$ and stabilizes on periodic tori for $L, M > 2d$ (up to the $O(M^{-1})$ open-boundary correction as $M \to \infty$) as a finite rational sum, whence $\Phi(x,y,z) \in \mathbb{Q}[[x,y,z]]$.
2. For $(t,u) \in (0, r_0)^2$, Dobrushin uniqueness implies that both the finite-torus correlations $C_L(0,r;t,u)$ ($L \to \infty$) and the infinite-cylinder correlations $C^{(N)}(r,s;t,u)$ ($N \to \infty$) converge pointwise to the unique infinite-volume high-temperature 2D Ising correlation function $C_{\mathrm{2D}}(r,s;t,u)$.

**Remark 2.3a (Lean Verification Radius and Direct Finite-Volume Coupling):** In the Lean 4 formalization, `CubicPolymers.lean` and `CubicClusterLimit.lean` verify the complex 3D Kotecký–Preiss cluster expansion via a doubled-walk bound ($36^n$) on the concrete smaller tridisk $|t|, |u|, |w| \le r_0^{\mathrm{Lean}} := 10^{-3}$ (squared-variable radius $10^{-6}$). Furthermore, rather than formalizing abstract infinite-volume Dobrushin uniqueness, `TorusCylinderLocality.lean` proves $|C_{N\times N}(r,s) - C^{(N)}(r,s)| \to 0$ ($N \to \infty$, $N$ even) directly on $2(t+u) < 1$ via a finite-round heat-bath coupling bound $4[2(t+u)]^{R - \max(|r|,|s|) + 1}$.

**Corollary 2.4:** For all real $t, u \in (0, r_0)$,
```math
B(t^2, u^2) = \frac{1}{2}\sum_{(r,s)\in\mathbb{Z}^2\setminus\{(0,0)\}} C_{\mathrm{2D}}(r,s;t,u)^2,
```
where $u \mapsto B(t^2, u^2)$ is holomorphic on $|u| \le r_0$ with Taylor expansion $B(t^2, u^2) = \sum_{m\ge 0} R_{m,1}(t^2)\, u^{2m}$, and each $R_{m,1}(x)$ is holomorphic on $|x| < r_0^2$.

**Proof:** By uniform convergence on $\mathcal{D}_{r_0}$ and Cauchy's integral formula in $w$, $[w^2]\Phi_{L,M}(t^2,u^2,w^2) \to B(t^2,u^2)$ uniformly on $|t|,|u| \le r_0$, and $[u^{2m}]B(t^2,u^2) = R_{m,1}(t^2)$ is holomorphic on $|t| < r_0$ (hence $R_{m,1}(x)$ is holomorphic on $|x| < r_0^2$). For real $t, u \in (0, r_0)$, Proposition 2.1, Lemma 2.2 (providing the $L$-independent summable bound $4\cdot 4^{-\|r\|_1}$), and the Dominated Convergence Theorem as $L, M \to \infty$ ($L$ even) yield the stated identity. $\square$

---

## Part III: Rigorous Derivation of the Infinite-Plane High-Temperature Form-Factor Formula (PF)

This part eliminates any unverified black-box dependence on Yamada (1984) by deriving `(PF)` directly from the published theorem of Iorgov–Lisovyy (2011).

### External Theorem IL (Iorgov–Lisovyy 2011, *J. Stat. Phys.* 143, 33–59, `arXiv:1012.2856v2`, Theorem 6.1 & §2; Bugrij–Lisovyy 2004, `arXiv:0708.3643`, Eqs. (37)–(39))

Consider the anisotropic 2D Ising model on an infinite cylinder of periodic circumference $N \ge 1$ (infinite along axis $r \in \mathbb{Z}$ with coupling $K_1 > 0$, periodic of length $N$ along $s \in \mathbb{Z}/N\mathbb{Z}$ with coupling $K_2 > 0$). Let $\mathcal{K}_1^* := \mathrm{arctanh}(e^{-2K_1}) > 0$, $\boldsymbol{\theta}_p^{(N)} := \{\frac{2\pi j}{N} : 0 \le j < N\}$, $\boldsymbol{\theta}_a^{(N)} := \{\frac{2\pi(j+1/2)}{N} : 0 \le j < N\}$, and define $\gamma(q) > 0$ by
```math
\cosh\gamma(q) = \cosh 2\mathcal{K}_1^* \cosh 2K_2 - \sinh 2\mathcal{K}_1^* \sinh 2K_2 \cos q = \frac{(1+t^2)(1+u^2) - 2u(1-t^2)\cos q}{2t(1-u^2)}.
\tag{3.1}
```
Theorem 6.1 of Iorgov–Lisovyy (2011) proves the factorized finite-width spin-operator matrix elements between transfer-matrix eigenstates (with Remark 6.2 and eqs. (6.8)–(6.10) describing the zero-mode sign/sector transformation across $\mathcal{K}_1^* = K_2$). Inserting these matrix elements into the transfer-matrix spectral decomposition of Iorgov–Lisovyy §2 (with Perron vacuum sector and circumferential translation phases $e^{is\sum q_j}$, equivalent to $e^{-is\sum q_j}$ in Iorgov–Lisovyy Eq. (2.14) by momentum reflection $q_j \mapsto -q_j \pmod{2\pi}$ on $\boldsymbol{\theta}_p^{(N)}$; note $\nu_N = \eta_N + \Lambda_N^{-1}$ aligns notation with Bugrij–Lisovyy 2004, `arXiv:0708.3643`, §4 Eqs. (37)–(39), where both the ferromagnetic and paramagnetic finite-cylinder formulas are written explicitly) yields, in the ferromagnetic phase $\mathcal{K}_1^* < K_2$ (equivalently $\sinh 2K_1 \sinh 2K_2 > 1$), the exact cylinder two-point correlation function for all $(r,s) \in \mathbb{Z} \times (\mathbb{Z}/N\mathbb{Z})$:
```math
C^{(N)}(r,s;t,u) = \xi\,\xi_T^{(N)}\, e^{-|r|/\Lambda_N} \sum_{\substack{0 \le n \le N \\ n\text{ even}}} g_n^{(N)}(r,s),
\tag{3.2}
```
where
```math
g_n^{(N)}(r,s) := \frac{1}{n! N^n} \left[\frac{u(1-t^2)}{t(1-u^2)}\right]^{n^2/2} \sum_{q_1,\dots,q_n \in \boldsymbol{\theta}_p^{(N)}} \prod_{j=1}^n \frac{e^{-|r|\gamma(q_j) + is q_j - \nu_N(q_j)}}{\sinh\gamma(q_j)} \prod_{1\le i \lt j\le n} \frac{\sin^2\frac{q_i - q_j}{2}}{\sinh^2\frac{\gamma(q_i)+\gamma(q_j)}{2}},
```
with $g_0^{(N)} \equiv 1$, and
```math
\xi := \bigl|1 - (\sinh 2K_1\sinh 2K_2)^{-2}\bigr|^{1/4}, \qquad \Lambda_N^{-1} := \frac{1}{2}\sum_{\theta\in\boldsymbol{\theta}_a^{(N)}}\gamma(\theta) - \frac{1}{2}\sum_{\theta\in\boldsymbol{\theta}_p^{(N)}}\gamma(\theta),
```
```math
e^{\nu_N(\theta)} := \frac{\prod_{\theta'\in\boldsymbol{\theta}_a^{(N)}}\sinh\frac{\gamma(\theta)+\gamma(\theta')}{2}}{\prod_{\theta'\in\boldsymbol{\theta}_p^{(N)}}\sinh\frac{\gamma(\theta)+\gamma(\theta')}{2}}, \qquad \xi_T^{(N)} := \prod_{\theta\in\boldsymbol{\theta}_p^{(N)}} e^{\nu_N(\theta)/4} \prod_{\theta\in\boldsymbol{\theta}_a^{(N)}} e^{-\nu_N(\theta)/4}.
```

---

### Proposition 3.1 (Rigorous Analytic Continuation to the Paramagnetic Phase on the Finite Cylinder)

**Statement:** In the paramagnetic phase $\mathcal{K}_1^* > K_2$ (equivalently $\sinh 2K_1\sinh 2K_2 < 1$), for every $N \ge 1$ and every $(r,s) \in \mathbb{Z} \times (\mathbb{Z}/N\mathbb{Z})$, the exact cylinder correlation function is
```math
C^{(N)}(r,s;t,u) = \xi\,\xi_T^{(N)}\, e^{-|r|/\Lambda_N} \sum_{\substack{1 \le n \le N \\ n\text{ odd}}} g_n^{(N)}(r,s),
\tag{3.3}
```
with the exact same definitions of $\gamma(q) > 0$, $\xi$, $\Lambda_N^{-1}$, $\nu_N$, $\xi_T^{(N)}$, and $g_n^{(N)}(r,s)$ as above.

**Proof:** Fix $N \ge 1$, $K_2 > 0$, and $(r,s)$. By Perron–Frobenius, the $2^N\times 2^N$ transfer matrix $V(K_1,K_2)$ has strictly positive entries for all $\mathcal{K}_1^* > 0$, hence a simple top eigenvalue $\lambda_0(\mathcal{K}_1^*)$ depending real-analytically on $\mathcal{K}_1^* \in (0,\infty)$. Therefore $C^{(N)}(r,s;K_1,K_2)$ is real-analytic in $\mathcal{K}_1^* \in (0,\infty)$.

Define $\tilde{\gamma}_0(\mathcal{K}_1^*) := 2(K_2 - \mathcal{K}_1^*)$, which equals $+\gamma(0) > 0$ for $\mathcal{K}_1^* < K_2$ and $-\gamma(0) < 0$ for $\mathcal{K}_1^* > K_2$. For all $\theta \in (\boldsymbol{\theta}_a^{(N)} \cup \boldsymbol{\theta}_p^{(N)})\setminus\{0\}$, Eq. (3.1) gives $\cosh\gamma(\theta) - \cosh\tilde{\gamma}_0 = \sinh 2\mathcal{K}_1^*\sinh 2K_2(1-\cos\theta) > 0$, hence $\gamma(\theta) > |\tilde{\gamma}_0|$ strictly on all of $(0,\infty)$, so $\gamma(\theta)$ and $\sinh\frac{\gamma(\theta)+\tilde{\gamma}_0}{2} > 0$ are strictly positive and real-analytic on $(0,\infty)$.

Rewrite the two factors in (3.2) that appear singular at $\tilde{\gamma}_0 = 0$:
1. In $(\xi\,\xi_T^{(N)})^4$, the single denominator factor $\sinh\tilde{\gamma}_0$ (from $\theta=\theta'=0$ in $\xi_T^{(N)}$) cancels the zero of $\xi^4$:
   ```math
   \frac{1 - (\sinh 2K_1\sinh 2K_2)^{-2}}{\sinh\tilde{\gamma}_0} = \frac{\sinh^2 2K_2 - \sinh^2 2\mathcal{K}_1^*}{\sinh^2 2K_2\,\sinh 2(K_2 - \mathcal{K}_1^*)} = \frac{\sinh 2(K_2 + \mathcal{K}_1^*)}{\sinh^2 2K_2} > 0.
   ```
   All remaining hyperbolic sine factors in $(\xi\,\xi_T^{(N)})^4$ are strictly positive and real-analytic across $\tilde{\gamma}_0 = 0$.
2. In $e^{-\nu_N(0)}/\sinh\tilde{\gamma}_0$, the denominator $\sinh\tilde{\gamma}_0$ cancels the $\theta'=0$ factor of $e^{-\nu_N(0)}$, leaving
   ```math
   \frac{e^{-\nu_N(0)}}{\sinh\tilde{\gamma}_0} = \frac{\prod_{\theta'\in\boldsymbol{\theta}_p^{(N)}\setminus\{0\}}\sinh\frac{\tilde{\gamma}_0+\gamma(\theta')}{2}}{\prod_{\theta'\in\boldsymbol{\theta}_a^{(N)}}\sinh\frac{\tilde{\gamma}_0+\gamma(\theta')}{2}} > 0,
   ```
   strictly positive and real-analytic across $\tilde{\gamma}_0 = 0$.

In $g_n^{(N)}(r,s)$, any tuple $(q_1,\dots,q_n)$ with a repeated entry $q_i = q_j$ ($i \ne j$) vanishes identically via $\sin^2\frac{q_i - q_j}{2} = 0$. Rewriting the sum as a sum over subsets $Q \subset \boldsymbol{\theta}_p^{(N)}$ of cardinality $n$ (absorbing the $n!$ permutations), the value $q = 0$ appears at most once in any summand, so no $0/0$ arises from $q_i = q_j = 0$ at $\tilde{\gamma}_0 = 0$.

Thus every single subset summand of the finite sum (3.2) is individually real-analytic on $\mathcal{K}_1^* \in (0,\infty)$. By the identity principle, (3.2) continues identically to $\mathcal{K}_1^* > K_2$ by replacing $\gamma(0)$ with $-\gamma(0)$.

Now set $\tilde{\gamma}_0 = -\gamma(0)$ ($\gamma(0) > 0$) and apply the identity
```math
\sinh\frac{\gamma(\theta) - \gamma(0)}{2} = \frac{\cosh\gamma(\theta) - \cosh\gamma(0)}{2\sinh\frac{\gamma(\theta)+\gamma(0)}{2}} = \frac{\sinh 2K_2}{\sinh 2K_1}\frac{\sin^2\frac{\theta}{2}}{\sinh\frac{\gamma(\theta)+\gamma(0)}{2}} \qquad (\theta \in (0,2\pi)),
```
together with the cyclotomic products $\prod_{\theta'\in\boldsymbol{\theta}_a^{(N)}}\sin^2\frac{\theta'}{2} = 4^{-(N-1)}$ and $\prod_{\theta'\in\boldsymbol{\theta}_p^{(N)}\setminus\{0\}}\sin^2\frac{\theta'}{2} = N^2 4^{-(N-1)}$. Direct substitution yields Iorgov–Lisovyy's Remark 6.2 transformations:
```math
e^{-\nu_N(\theta)}\big|_{\tilde\gamma_0=-\gamma(0)} = e^{-\nu_N(\theta)}\,\frac{\sinh 2K_2}{\sinh 2K_1}\frac{\sin^2\frac{\theta}{2}}{\sinh^2\frac{\gamma(\theta)+\gamma(0)}{2}} \qquad (\theta \ne 0),
```
```math
\frac{e^{-\nu_N(0)}}{N\sinh\tilde\gamma_0}\bigg|_{\tilde\gamma_0=-\gamma(0)} = \frac{\sinh 2K_1}{\sinh 2K_2}\left(\frac{e^{-\nu_N(0)}}{N\sinh\gamma(0)}\right)^{-1}, \qquad (\xi\,\xi_T^{(N)})\big|_{\tilde\gamma_0=-\gamma(0)} = \xi\,\xi_T^{(N)}\sqrt{\frac{\sinh 2K_2}{\sinh 2K_1}}\frac{e^{-\nu_N(0)}}{N\sinh\gamma(0)},
```
and $\Lambda_N^{-1}\big|_{\tilde\gamma_0=-\gamma(0)} = \Lambda_N^{-1} + \gamma(0)$. Splitting each even-cardinality subset $Q \subset \boldsymbol{\theta}_p^{(N)}$ into the two disjoint cases $0 \notin Q$ ($|Q|=2l$) and $0 \in Q$ ($|Q|=2l+2$), the bijection $Q \mapsto Q \triangle \{0\}$ maps even subsets bijectively onto odd subsets of $\boldsymbol{\theta}_p^{(N)}$:
- If $0 \notin Q$ ($|Q|=2l$): the anisotropy exponent becomes $\frac{(2l)^2}{2} + \frac{1}{2} + 2l = \frac{(2l+1)^2}{2}$, the factor $\frac{e^{-\nu_N(0)}}{N\sinh\gamma(0)}$ and pair factors with $0$ are created, and the decay exponent becomes $-|r|(\Lambda_N^{-1} + \gamma(0) + \sum_{q\in Q}\gamma(q)) = -|r|(\Lambda_N^{-1} + \sum_{q\in Q\cup\{0\}}\gamma(q))$.
- If $0 \in Q$ ($|Q|=2l+2$): the anisotropy exponent becomes $\frac{(2l+2)^2}{2} + \frac{1}{2} - 1 - (2l+1) = \frac{(2l+1)^2}{2}$, the factor $\frac{e^{-\nu_N(0)}}{N\sinh\gamma(0)}$ and all pair factors with $0$ cancel identically, and the decay exponent becomes $-|r|(\Lambda_N^{-1} + \gamma(0) - \gamma(0) + \sum_{q\in Q\setminus\{0\}}\gamma(q))$.

Re-indexing the sum over all odd-cardinality tuples yields (3.3). $\square$

---

<a id="proposition-32-thermodynamic-limit-n-to-infty-to-infinite-plane-formula-pf"></a>

### Proposition 3.2 (Thermodynamic Limit $N\to\infty$ to Infinite-Plane Formula PF)

**Statement:** Fix $t \in (0, r_0)$. There exists $u_*(t) \in (0, r_0]$ such that for all real $u \in (0, u_*(t))$ and all $(r,s) \in \mathbb{Z}^2$,
```math
C_{\mathrm{2D}}(r,s;t,u) = \sum_{\substack{n \ge 1 \\ n\text{ odd}}} C_n(r,s;t,u),
\tag{PF}
```
where
```math
C_n(r,s;t,u) := \frac{\Xi(t,u)}{n!}\left[\frac{u(1-t^2)}{t(1-u^2)}\right]^{n^2/2} \int_{\mathbb{T}^n} \prod_{j=1}^n \frac{e^{-|r|\gamma(q_j)+is q_j}}{\sinh\gamma(q_j)} \prod_{1\le i \lt j\le n} \frac{\sin^2\frac{q_i - q_j}{2}}{\sinh^2\frac{\gamma(q_i)+\gamma(q_j)}{2}} \prod_{j=1}^n \frac{dq_j}{2\pi},
```
and $\Xi(t,u) := \bigl[(\sinh 2K_1\sinh 2K_2)^{-2} - 1\bigr]^{1/4} > 0$.

**Proof:** Fix $t \in (0, r_0)$ and choose $u_*(t) \in (0, r_0]$ small enough that for all $u \in (0, u_*(t))$:
1. $\sinh 2K_1\sinh 2K_2 < 1$ (paramagnetic phase; by Proposition 2.3(2), $\lim_{N\to\infty} C^{(N)}(r,s;t,u) = C_{\mathrm{2D}}(r,s;t,u)$);
2. $\gamma(q) \ge \gamma(0) \ge \frac{1}{2}\log(1/t) > 0$, whence $c_1 := \sinh\gamma(0) > 0$;
3. $\frac{u(1-t^2)}{c_1^2\, t(1-u^2)} \le \frac{1}{2}$.

To control the finite-circumference factors $\Lambda_N^{-1}, \nu_N(q), \xi_T^{(N)}$ self-containedly (without external integral formulas), observe that for any $2\pi$-periodic $C^3$ function $g(\theta) = \sum_{k\in\mathbb{Z}} \hat{g}(k) e^{ik\theta}$, the discrete sums over $\boldsymbol{\theta}_p^{(N)}$ and $\boldsymbol{\theta}_a^{(N)}$ satisfy
```math
\sum_{\theta\in\boldsymbol{\theta}_a^{(N)}} g(\theta) - \sum_{\theta\in\boldsymbol{\theta}_p^{(N)}} g(\theta) = -2N \sum_{m\in\mathbb{Z}\text{ odd}} \hat{g}(mN).
```
Three-fold integration by parts gives $|\hat{g}(k)| \le \|g'''\|_\infty / |k|^3$ ($k \ne 0$), whence
```math
\left|\sum_{\theta\in\boldsymbol{\theta}_a^{(N)}} g(\theta) - \sum_{\theta\in\boldsymbol{\theta}_p^{(N)}} g(\theta)\right| \le \frac{2\|g'''\|_\infty}{N^2}\sum_{m\text{ odd}} \frac{1}{|m|^3} \le \frac{6\|g'''\|_\infty}{N^2}.
```
Since $\gamma(\theta) \ge \gamma(0) > 0$ is smooth and $2\pi$-periodic, both $g(\theta) = \gamma(\theta)$ and $f_q(\theta') := \ln\sinh\frac{\gamma(q)+\gamma(\theta')}{2}$ have $C^3$-norms bounded uniformly in $q \in [0,2\pi]$. Therefore, as $N \to \infty$,
```math
\Lambda_N^{-1} = O(N^{-2}) \to 0, \qquad \sup_{q\in[0,2\pi]} |\nu_N(q)| = O(N^{-2}) \to 0, \qquad |\ln\xi_T^{(N)}| \le \frac{N}{2}\sup_q |\nu_N(q)| = O(N^{-1}) \to 0.
```
In particular, $\xi_T^{(N)} \to 1$ and there is a constant $C_0 = C_0(t,u) < \infty$ independent of $N$ and $q$ such that $e^{-\nu_N(q)} \le C_0$.

For every $N \ge 1$ and odd $n \le N$, using $|e^{-|r|\gamma(q_j)+is q_j}| \le 1$, $\sinh\gamma(q_j) \ge c_1$, $\sinh\frac{\gamma(q_i)+\gamma(q_j)}{2} \ge c_1$, and $\sin^2\frac{q_i-q_j}{2} \le 1$:
```math
|g_n^{(N)}(r,s)| \le \frac{1}{n!}\left[\frac{u(1-t^2)}{t(1-u^2)}\right]^{n^2/2} \left(\frac{C_0}{c_1}\right)^n c_1^{-n(n-1)} = \frac{C_0^n}{n!}\left[\frac{u(1-t^2)}{c_1^2\, t(1-u^2)}\right]^{n^2/2} \le \frac{C_0^n}{n!}\, 2^{-n^2/2}.
```
The right-hand side is independent of $N$ and summable over odd $n \ge 1$. For each fixed odd $n$, the Riemann sum $g_n^{(N)}(r,s)$ converges as $N\to\infty$ to $\Xi(t,u)^{-1} C_n(r,s;t,u)$. By the Dominated Convergence Theorem on $\ell^1(\mathbb{N}_{\mathrm{odd}})$ applied to (3.3), we obtain (PF). $\square$

---

## Part IV: Holomorphic Extension, Normal Convergence, and Coefficient Rationality

### Lemma 4.1 (Explicit Algebraic Factorization and Uniform Contraction of $\rho$)

Fix $t \in (0,1)$. For $u \in \mathbb{C}\setminus\{\pm 1\}$ and $\omega \in \mathbb{C}\setminus\{0\}$, define
```math
\tilde{\alpha} := \frac{1+t}{1-t}\,u, \qquad \beta := \frac{1-t}{1+t}\,u, \qquad A(\omega; t, u) := \frac{(1+t^2)(1+u^2) - u(1-t^2)(\omega + \omega^{-1})}{2t(1-u^2)}.
```

**Statement:**
1. *(Algebraic identity)* Identically in $\mathbb{Q}(t, u, \omega)$:
   ```math
   A(\omega;t,u) - 1 = \frac{(1-t)^2}{2t(1-u^2)}(1-\tilde{\alpha}\omega)(1-\tilde{\alpha}\omega^{-1}), \qquad A(\omega;t,u) + 1 = \frac{(1+t)^2}{2t(1-u^2)}(1-\beta\omega)(1-\beta\omega^{-1}),
   ```
   and hence
   ```math
   A(\omega;t,u)^2 - 1 = \left(\frac{1-t^2}{2t(1-u^2)}\right)^2 (1-\tilde{\alpha}\omega)(1-\tilde{\alpha}\omega^{-1})(1-\beta\omega)(1-\beta\omega^{-1}).
   \tag{4.1}
   ```
2. *(Explicit holomorphic branches and bounds)* Define
   ```math
   \epsilon_0(t) := \min\!\left(\frac{1-t}{5(1+t)},\; \frac{t(1-t)}{92},\; \frac{1}{2}\left(2 + \frac{16t^2}{(1-t^2)^2} + 1\right)^{-1/2}\right) > 0, \qquad t_1 := \frac{1+t}{2} \in (0,1).
   ```
   On the open neighborhood $\Omega_t^\circ := \{(u,\omega) \in \mathbb{C}^2 : |u| < \frac{6}{5}\epsilon_0(t),\; \frac{2}{5} < |\omega| < \frac{5}{2}\}$ (which strictly contains the closed domain $\Omega_t := \{|u| \le \epsilon_0(t),\; \frac{1}{2} \le |\omega| \le 2\}$):
   - Each of the four quantities $\tilde{\alpha}\omega, \tilde{\alpha}\omega^{-1}, \beta\omega, \beta\omega^{-1}$ has modulus $< \frac{3}{5} < 1$ on $\Omega_t^\circ$ and $\le \frac{2}{5} < \frac{1}{2}$ on $\Omega_t$.
   - Using the principal binomial square root $\sqrt{1-\zeta} = \sum_{k=0}^\infty \binom{1/2}{k}(-\zeta)^k$ on $|\zeta| < 1$, the functions
     ```math
     S(\omega;t,u) := \frac{1-t^2}{2t(1-u^2)}\sqrt{1-\tilde{\alpha}\omega}\sqrt{1-\tilde{\alpha}\omega^{-1}}\sqrt{1-\beta\omega}\sqrt{1-\beta\omega^{-1}},
     ```
     ```math
     \rho(\omega;t,u) := A(\omega;t,u) - S(\omega;t,u)
     ```
     are jointly holomorphic in $(u,\omega)$ on $\Omega_t^\circ$, satisfy $S^2 = A^2 - 1$, $\rho + \rho^{-1} = 2A$, $S = \frac{1-\rho^2}{2\rho}$, and $\rho(\omega;t,0) = t$.
   - For real $u \in (0, \epsilon_0(t))$ and $|\omega| = 1$ ($\omega = e^{iq}$), $S(e^{iq};t,u) = \sinh\gamma(q) > 0$ and $\rho(e^{iq};t,u) = e^{-\gamma(q)} \in (0,1)$.
   - Uniformly on $\Omega_t$:
     ```math
     |S(\omega;t,u)| \ge \frac{2(1-t^2)}{17t} > 0, \qquad |\rho(\omega;t,u)| \le t_1 < 1, \qquad |1 - \rho(\omega_1;t,u)\rho(\omega_2;t,u)| \ge 1 - t_1^2 > 0.
     \tag{4.2}
     ```

**Proof:** Part (1) is direct polynomial expansion using $\tilde{\alpha} = \frac{1+t}{1-t}u$ and $\beta = \frac{1-t}{1+t}u$. For Part (2), $|u| \le \frac{1-t}{5(1+t)} \le \frac{1}{5}$ and $|\omega|^{\pm 1} \le 2$ imply $|\tilde{\alpha}\omega^{\pm 1}| \le \frac{2}{5} < \frac{1}{2}$, $|\beta\omega^{\pm 1}| \le \frac{2}{5} < \frac{1}{2}$, and $|1-u^2| \in [\frac{15}{16}, \frac{17}{16}]$ on $\Omega_t$ (while on $\Omega_t^\circ$, $|\tilde{\alpha}\omega^{\pm 1}|, |\beta\omega^{\pm 1}| < \frac{6}{5}\cdot\frac{1}{5}\cdot\frac{5}{2} = \frac{3}{5} < 1$ and $|u| < \frac{6}{25} < 1$). For $|\zeta| \le \frac{1}{2}$, $|\sqrt{1-\zeta}| \in [\frac{1}{\sqrt{2}}, \sqrt{\frac{3}{2}}]$ and $|\sqrt{1-\zeta}-1| = \frac{|\zeta|}{|\sqrt{1-\zeta}+1|} \le |\zeta|$ (since $\mathrm{Re}(1-\zeta) \ge \frac{1}{2} > 0 \implies \mathrm{Re}\sqrt{1-\zeta} > 0 \implies |\sqrt{1-\zeta}+1| > 1$). Thus
```math
|S(\omega;t,u)| \ge \frac{1-t^2}{2t}\cdot\frac{16}{17}\cdot\left(\frac{1}{\sqrt{2}}\right)^4 = \frac{2(1-t^2)}{17t}.
```
Letting $\tau := \frac{2(1+t)}{1-t}\epsilon_0(t) \le \frac{2}{5} < \frac{1}{2}$ and $A_0 := A(\omega; t, 0) = \frac{1+t^2}{2t}$, we have $\bigl|\prod_{j=1}^4\sqrt{1-\zeta_j} - 1\bigr| \le \tau(1 + \frac{3}{2} + \frac{9}{4} + \frac{27}{8}) < 9\tau$. Since $A - A_0 = \frac{2(1+t^2)u^2 - u(1-t^2)(\omega+\omega^{-1})}{2t(1-u^2)}$ with $|2(1+t^2)u^2| \le 4\epsilon_0^2 \le \epsilon_0$ (as $\epsilon_0 \le \frac{1}{4}$),
```math
|A - A_0| \le \frac{16}{15}\cdot\frac{4\epsilon_0^2 + \frac{5}{2}\epsilon_0}{2t} \le \frac{28}{15}\frac{\epsilon_0}{t} \le \frac{2\epsilon_0}{t}, \qquad \left|S - \frac{1-t^2}{2t}\right| \le \frac{1-t^2}{2t}\cdot\frac{16}{15}(9\tau + \epsilon_0^2) \le \frac{44\epsilon_0}{t}.
```
Hence $|\rho - t| \le |A - A_0| + |S - \frac{1-t^2}{2t}| \le \frac{46\epsilon_0(t)}{t} \le \frac{1-t}{2}$, giving $|\rho| \le t + \frac{1-t}{2} = t_1$. The remaining identities follow from $(A-S)(A+S) = A^2 - S^2 = 1$. $\square$

---

### Lemma 4.2 (Single-Valued Holomorphic Prefactor and Gauge Symmetries)

**Statement:** For any $t \in (0,1)$ and any odd integer $n \ge 1$ (with $a_n = (n^2-1)/2 \in 2\mathbb{Z}_{\ge 0}$), define
```math
P_n(t,u) := \frac{1}{2}\left(\frac{1-t^2}{t}\right)^{a_n+1} u^{a_n}\,(1-u^2)^{-n^2/2}\,\psi(t,u), \qquad \psi(t,u) := \left[1 - \left(2 + \frac{16t^2}{(1-t^2)^2}\right)u^2 + u^4\right]^{1/4},
\tag{4.3}
```
using principal binomial branches with value $1$ at $u = 0$.
1. On the open disk $|u| < \frac{6}{5}\epsilon_0(t)$, $P_n(t,u)$ is single-valued and holomorphic, has a zero of order $a_n$ at $u = 0$, coincides with $\Xi(t,u)\left[\frac{u(1-t^2)}{t(1-u^2)}\right]^{n^2/2}$ for real $u \in (0, \epsilon_0(t))$, and on $|u| \le \epsilon_0(t)$ satisfies
   ```math
   |P_n(t,u)| \le \frac{1-t^2}{t} \left(2\max\!\left(1,\frac{1-t^2}{t}\right)\right)^{n^2} |u|^{a_n}.
   ```
2. Defining for $u \in \mathbb{C}$ with $|u| < \frac{6}{5}\epsilon_0(t)$ and $(r,s) \in \mathbb{Z}^2$ the holomorphic function
   ```math
   C_n(r,s;t,u) := \frac{P_n(t,u)}{n!} \oint_{|\omega_1|=1}\!\cdots\!\oint_{|\omega_n|=1} \prod_{j=1}^n \frac{\rho(\omega_j;t,u)^{|r|}\,\omega_j^s}{S(\omega_j;t,u)} \prod_{1\le i \lt j\le n} \left(-\frac{(\omega_i-\omega_j)^2}{\omega_i\omega_j}\frac{\rho(\omega_i)\rho(\omega_j)}{(1-\rho(\omega_i)\rho(\omega_j))^2}\right)\prod_{j=1}^n\frac{d\omega_j}{2\pi i\omega_j},
   \tag{4.4}
   ```
   this extends $C_n$ holomorphically to $|u| < \frac{6}{5}\epsilon_0(t)$ and obeys the exact $u$-parity law
   ```math
   C_n(r,s;t,-u) = (-1)^s C_n(r,s;t,u).
   \tag{4.5}
   ```

**Proof:** For (1), $\Xi(t,u) = \frac{1}{2}\left(\frac{1-t^2}{t}\right)^{1/2} u^{-1/2}\psi(t,u)$ for real $u \in (0,\epsilon_0(t))$, and multiplying by $\left[\frac{u(1-t^2)}{t(1-u^2)}\right]^{a_n+1/2}$ cancels all half-integer powers of $u, t, (1-t^2)$ into integer powers. By definition of $\epsilon_0(t)$, $|(2+\frac{16t^2}{(1-t^2)^2})u^2 - u^4| \le \frac{1}{2}$ on $|u|\le\epsilon_0(t)$ (and $< \frac{9}{25} < 1$ on $|u| < \frac{6}{5}\epsilon_0(t)$, ensuring single-valued holomorphicity of $\psi$ there), so $|\psi(t,u)| \le (3/2)^{1/4} < 2$, while $|(1-u^2)^{-n^2/2}| \le (16/15)^{n^2/2} < 2^{n^2}$.

For (2), under $(u, \omega_j) \mapsto (-u, -\omega_j)$, $A, S, \rho$, and $-(\omega_i-\omega_j)^2/(\omega_i\omega_j)$ are invariant, $P_n(t,-u) = P_n(t,u)$ (since $a_n$ is even), and $\prod_{j=1}^n (-\omega_j)^s = (-1)^{ns}\prod_j\omega_j^s = (-1)^s\prod_j\omega_j^s$ (since $n$ is odd). $\square$

---

### Proposition 4.3 (Contour-Shifted Uniform Bound and Normal Convergence)

**Statement:** Fix $t \in (0,1)$. There exist explicit constants $C(t) > 0$ and $A(t) \ge 1$ such that for every odd $n \ge 1$, every $(r,s) \in \mathbb{Z}^2$, and every $u \in \mathbb{C}$ with $|u| \le \epsilon_0(t)$,
```math
|C_n(r,s;t,u)| \le \frac{C(t)\, A(t)^{n^2}}{n!}\, |u|^{a_n}\, t_1^{n|r|}\, 2^{-n|s|}.
\tag{4.6}
```
Consequently, setting $\epsilon_1(t) := \min\bigl(\epsilon_0(t),\; (4A(t)^2)^{-1}\bigr) > 0$:
1. The quadruple series $\frac{1}{2}\sum_{(r,s)\ne(0,0)}\sum_{p,q\ge 1,\text{ odd}} C_p(r,s;t,u)\,C_q(r,s;t,u)$ converges absolutely and uniformly on $|u| \le \epsilon_1(t)$ to a function $G_t(u)$ that is continuous on $|u| \le \epsilon_1(t)$ and holomorphic on $|u| < \epsilon_1(t)$.
2. For every $t \in (0, r_0)$ and every integer $m \ge 0$,
   ```math
   R_{m,1}(t^2) = \sum_{\substack{p,q \ge 1\text{ odd} \\ p^2 + q^2 \le 4m + 2}} \widetilde{S}_{p,q}^{(m)}(t), \qquad \widetilde{S}_{p,q}^{(m)}(t) := \frac{1}{2}\sum_{(r,s)\in\mathbb{Z}^2\setminus\{(0,0)\}} [u^{2m}]\Bigl(C_p(r,s;t,u)\,C_q(r,s;t,u)\Bigr).
   \tag{4.7}
   ```

**Proof:** For fixed $|u| \le \epsilon_0(t)$, Lemma 4.1(2) ensures that $S(\omega;t,u)$ and $\rho(\omega;t,u)$ are holomorphic on the open annulus $\{\frac{2}{5} < |\omega| < \frac{5}{2}\}$ with $S \ne 0$ throughout, and satisfy $|\rho(\omega;t,u)| \le t_1 < 1$ on the compact subannulus $\{\frac{1}{2} \le |\omega| \le 2\}$. By continuity of $\rho$ and compactness of $\{\frac{1}{2} \le |\omega| \le 2\}$ (and indeed explicitly on $\frac{9}{20} \le |\omega| \le \frac{9}{4}$ in `ContourBounds.lean`), there exists an open annulus $U \subset \{\frac{2}{5} < |\omega| < \frac{5}{2}\}$ strictly containing $\{\frac{1}{2} \le |\omega| \le 2\}$ on which $|\rho(\omega;t,u)| < 1$, whence $1 - \rho(\omega_i;t,u)\rho(\omega_j;t,u) \ne 0$ and the integrand of (4.4) is holomorphic throughout the open polyannulus $U^n$. Set $r_s := \frac{1}{2}$ if $s > 0$, $r_s := 2$ if $s < 0$, and $r_s := 1$ if $s = 0$. By iterated Cauchy contour deformation inside $U^n$, shift every circle $|\omega_j| = 1$ simultaneously to $|\omega_j| = r_s$. Writing $\omega_j = r_s e^{i\theta_j}$:
- $|\omega_j^s| = 2^{-|s|}$ and $\left|\frac{d\omega_j}{2\pi i\omega_j}\right| = \frac{d\theta_j}{2\pi}$;
- $-\frac{(\omega_i - \omega_j)^2}{\omega_i\omega_j} = 4\sin^2\frac{\theta_i-\theta_j}{2} \in [0, 4]$ (the radius $r_s$ cancels identically!);
- By (4.2), $|\rho(\omega_j)|^{|r|} \le t_1^{|r|}$, $|S(\omega_j)|^{-1} \le M_1(t) := \frac{17t}{2(1-t^2)}$, and $\left|\frac{\rho(\omega_i)\rho(\omega_j)}{(1-\rho(\omega_i)\rho(\omega_j))^2}\right| \le \frac{t_1^2}{(1-t_1^2)^2}$.

Setting $M_2(t) := \frac{4t_1^2}{(1-t_1^2)^2}$, $C(t) := \frac{1-t^2}{t}$, and $A(t) := 2\max(1,\frac{1-t^2}{t})\max(1,M_1(t))\max(1,M_2(t))^{1/2}$ yields (4.6).

On $|u| \le \epsilon_1(t)$, since $n^2 = 1 + 2a_n$, we have $A(t)^{n^2}|u|^{a_n} = A(t)(A(t)^2|u|)^{a_n} \le A(t)\cdot 4^{-a_n}$. Hence
```math
\sum_{\substack{p,q\ge 1\\\text{odd}}}\sum_{(r,s)\ne(0,0)} \sup_{|u|\le\epsilon_1(t)} |C_p C_q| \le \left(\sum_{r\in\mathbb{Z}} t_1^{2|r|}\right)\left(\sum_{s\in\mathbb{Z}} 2^{-2|s|}\right)\left(\sum_{\substack{n\ge 1\\\text{odd}}} \frac{C(t)A(t)}{n!}\,4^{-a_n}\right)^2 < \infty.
```
By the Weierstrass M-test, $G_t(u)$ is holomorphic on $|u| < \epsilon_1(t)$ and its Taylor coefficients at $u = 0$ are obtained termwise. For $t \in (0, r_0)$, Proposition 3.2 and Corollary 2.4 imply $G_t(u) = B(t^2,u^2)$ on the real interval $(0, \min(r_0, u_*(t), \epsilon_1(t)))$. By the identity theorem for holomorphic functions, $[u^{2m}]B(t^2,u^2) = [u^{2m}]G_t(u)$ for all $m \ge 0$. Since $C_p C_q = O(u^{a_p+a_q})$, terms with $a_p + a_q > 2m$ (i.e. $p^2 + q^2 > 4m + 2$) vanish identically, giving (4.7). $\square$

---

### Proposition 4.4 (Fixed-Sector Rationality and Pole Localization)

Let $\mathcal{R} := \mathbb{Q}[t, t^{-1}, (1-t^2)^{-1}]$.

**Statement:** For any integer $m \ge 0$ and any odd integers $p, q \ge 1$ with $\ell := (p+q)/2$ and $a_p + a_q \le 2m$:
1. $[u^{2m}](C_p(r,s;t,u)\,C_q(r,s;t,u)) = 0$ identically whenever $(p+q)|s| > 2m - a_p - a_q$.
2. There exists a unique rational function $S_{p,q}^{(m)}(x)$ such that $\widetilde{S}_{p,q}^{(m)}(t) = S_{p,q}^{(m)}(t^2)$ for all $t \in (0,1)$, and it belongs to the localized ring
   ```math
   S_{p,q}^{(m)}(x) \in \mathbb{Q}\!\left[x, x^{-1}, (1-x)^{-1}, (1-x^\ell)^{-1}\right].
   ```

**Proof:** In the $u$-expansion of Lemma 4.1(2), since $\frac{1+t}{1-t} = \frac{(1+t)^2}{1-t^2} \in \mathcal{R}$ and $\frac{1-t}{1+t} = \frac{(1-t)^2}{1-t^2} \in \mathcal{R}$, each power $u^k$ in $\rho(\omega;t,u) = t(1 + \Delta(\omega;t,u))$ has coefficient in $\mathcal{R}[\omega,\omega^{-1}]$ of Laurent degree $\le k$ in $\omega$. Consequently:
- $[u^k]\,\rho(\omega;t,u)^{|r|} = t^{|r|}\sum_{j=0}^k \binom{|r|}{j}[u^k](\Delta^j) = t^{|r|}\sum_{j=0}^k |r|^j Q_{k,j}(\omega;t)$ with $Q_{k,j} \in \mathcal{R}[\omega,\omega^{-1}]$ of Laurent degree $\le k$.
- In $S(\omega_j;t,u)^{-1} = \frac{2\rho_j}{1-\rho_j^2}$ and $\frac{\rho_i\rho_j}{(1-\rho_i\rho_j)^2}$, expanding around $\rho = t$ divides only by powers of $1-t^2$, so the $u^k$-coefficient lies in $\mathcal{R}[\omega_i^{\pm 1}, \omega_j^{\pm 1}]$ of total Laurent degree $\le k$.
- In $P_n(t,u)$, every $[u^{a_n+k}]P_n(t,u) \in \mathcal{R}$.
- Each factor $-(\omega_i-\omega_j)^2/(\omega_i\omega_j)$ has total homogeneous degree $0$ in $(\omega_1,\dots,\omega_n)$.

Hence every monomial $\omega_1^{e_1}\cdots\omega_n^{e_n}$ appearing in $[u^{a_n+d}]$ of the integrand of (4.4) (excluding $(\omega_1\cdots\omega_n)^s$) satisfies $|e_1+\cdots+e_n| \le d$. The constant term vanishes unless $e_j = -s$ for all $j$, which requires $n|s| \le d$. For a product $C_p C_q$ at order $u^{2m}$, choosing $d_1 + d_2 = 2m - a_p - a_q$ forces $(p+q)|s| \le d_1 + d_2 = 2m - a_p - a_q$, proving (1).

For each of the finitely many surviving $s$, the coefficient $[u^{2m}](C_p C_q)$ has the exact form
```math
[u^{2m}]\bigl(C_p(r,s;t,u)\,C_q(r,s;t,u)\bigr) = t^{2\ell|r|}\sum_{j=0}^{2m-a_p-a_q} |r|^j\, c_{p,q,m,s,j}(t), \qquad c_{p,q,m,s,j} \in \mathcal{R}.
```
Summing over $r \in \mathbb{Z}$ (excluding $r=0$ if $s=0$) via $\sum_{r=1}^\infty r^j v^r = (v\partial_v)^j\frac{v}{1-v} \in \mathbb{Z}[v, (1-v)^{-1}]$ with $v = t^{2\ell} = x^\ell$ gives $\widetilde{S}_{p,q}^{(m)}(t) \in \mathcal{R}[(1-t^{2\ell})^{-1}]$.

Finally, apply the ring automorphism $t \mapsto -t$ of $\mathcal{R}[\omega_1^{\pm 1},\dots,\omega_n^{\pm 1}][[u]]$: it swaps $\tilde{\alpha} \leftrightarrow \beta$ (leaving $\prod_{j=1}^4\sqrt{1-\zeta_j}$ invariant), flips the signs of $A, S, \rho$, and $P_n$ (since $a_n+1$ is odd), multiplies $\prod_{j=1}^n(\rho_j^{|r|}/S_j)$ by $(-1)^{n(|r|+1)} = (-1)^{|r|+1}$ (since $n$ is odd), and fixes the pair factors. Hence $[u^k]C_n(r,s;-t,u) = (-1)^{|r|}[u^k]C_n(r,s;t,u)$ in $\mathcal{R}$, so $[u^{2m}](C_p C_q)$ is invariant under $t \mapsto -t$ (factor $(-1)^{2|r|}=1$). Thus $\widetilde{S}_{p,q}^{(m)}(t)$ is even in $t$, hence equals $S_{p,q}^{(m)}(t^2)$ for a unique $S_{p,q}^{(m)}(x) \in \mathbb{Q}[x, x^{-1}, (1-x)^{-1}, (1-x^\ell)^{-1}]$. $\square$

**Remark 4.4a (Complex Coefficient Field in Lean):** While the algebraic induction above operates over $\mathcal{R} = \mathbb{Q}[t, t^{-1}, (1-t^2)^{-1}]$ and establishes $S_{p,q}^{(m)}(x) \in \mathbb{Q}(x)$, the Lean 4 module `SectorRationality.lean` extracts coefficients from holomorphic `taylorCoeff` series over $\mathbb{C}$ and therefore proves fixed-sector rationality over $\mathbb{C}(x)$ (`InBaseRingT` / `InSectorRingT` over $\mathbb{C}$). This suffices for the supplementary non-D-finiteness Corollaries B and C (`theoremB_*` and `theoremC_*` in Lean) in $\mathbb{C}[[x,y]]$ and $\mathbb{C}[[x,y,z]]$.

---

### Proposition 4.5 (Exact Leading-Order Evaluation)

**Statement:** For every odd $n \ge 1$ and every $(r,s) \in \mathbb{Z}^2$,
```math
[u^{a_n}]\, C_n(r,s;t,u) = \delta_{s,0}\, 2^{n-1} \left(\frac{t}{1-t^2}\right)^{a_n} t^{n|r|}.
\tag{4.8}
```
Consequently, for every integer $k \ge 2$ and every minimizing pair $(p,q)$ with $p+q=2k$ and $m(p,q)=m_k$:
```math
S_{p,q}^{(m_k)}(x) = \frac{2^{2k-2}\, x^{m_k+k}}{(1-x)^{2m_k}(1-x^k)}, \qquad \sum_{\substack{p,q\ge 1\text{ odd}\\ p+q=2k,\; m(p,q)=m_k}} S_{p,q}^{(m_k)}(x) = T_k(x).
\tag{4.9}
```

**Proof:** Setting $u = 0$ inside the non-$u^{a_n}$ factors of (4.4) gives $[u^{a_n}]P_n(t,u) = \frac{1}{2}\left(\frac{1-t^2}{t}\right)^{a_n+1}$, $\rho(\omega_j;t,0) = t$, $S(\omega_j;t,0)^{-1} = \frac{2t}{1-t^2}$, and pair factor $\left(\frac{t}{1-t^2}\right)^2\left(-\frac{(\omega_i-\omega_j)^2}{\omega_i\omega_j}\right)$. The integral over the unit torus equals the Laurent constant term evaluated by Lemma 1.5 as $\delta_{s,0}\,n!$, cancelling $1/n!$. Collecting powers gives $2^{n-1}$, $t^{n|r|}$, and $(t/(1-t^2))^{-(a_n+1)+n+n(n-1)} = (t/(1-t^2))^{a_n}$, proving (4.8).

For any minimizing pair $(p,q)$ at $m = m_k$, we have $a_p + a_q = 2m_k$, so $[u^{2m_k}](C_p C_q) = ([u^{a_p}]C_p)([u^{a_q}]C_q) = \delta_{s,0}\, 2^{2k-2} \frac{x^{m_k}}{(1-x)^{2m_k}} x^{k|r|}$. Summing $\frac{1}{2}\sum_{r\in\mathbb{Z}\setminus\{0\}} x^{k|r|} = \frac{x^k}{1-x^k}$ gives the first formula of (4.9). By Lemma 1.6(1), there is $1$ minimizing pair when $k$ is odd and $2$ minimizing pairs when $k$ is even, yielding $T_k(x)$. $\square$

---

## Part V: Proofs of Main Theorems, Literature Positioning, and Formalization Boundary

### 5.1 Proofs of Main Theorem A and Supplementary Corollaries B and C

**Proof of Theorem A:** First, fix any integer $m \ge 0$ and define the rational function
```math
Q_m(x) := \sum_{\substack{p,q \ge 1\text{ odd}\\ m(p,q) \le m}} S_{p,q}^{(m)}(x) \in \mathbb{Q}(x)
```
(by Proposition 4.4(2)). By Corollary 2.4, $R_{m,1}(x)$ is holomorphic on $|x| < r_0^2$; by Proposition 4.3(2), $R_{m,1}(x) = Q_m(x)$ for all real $x = t^2 \in (0, r_0^2)$. Writing $Q_m(x) = P_m(x)/D_m(x)$ with $P_m, D_m \in \mathbb{Q}[x]$ ($D_m \ne 0$), the holomorphic function $D_m(x)R_{m,1}(x) - P_m(x)$ vanishes on $(0, r_0^2)$, hence vanishes identically on $|x| < r_0^2$ by the identity theorem. Thus $R_{m,1}(x) = Q_m(x) \in \mathbb{Q}(x)$ for every $m \ge 0$, and because $R_{m,1}(x)$ is holomorphic at $x = 0$, we automatically have $v_0(R_{m,1}) \ge 0$ (no external finite-strip rationality lemma is needed).

Next, fix $k \ge 2$ and a primitive $k$-th root of unity $\zeta \in \mathbb{C}$. For any lower order $m < m_k$ and any pair $(p,q)$ entering $Q_m(x)$ (so $m(p,q) \le m < m_k$), letting $\ell := (p+q)/2$, Lemma 1.6(1)–(2) implies $\ell < k$ (for otherwise $m(p,q) \ge m_\ell \ge m_k > m$, a contradiction). By Proposition 4.4(2), each $S_{p,q}^{(m)}(x)$ belongs to $\mathbb{Q}[x, x^{-1}, (1-x)^{-1}, (1-x^\ell)^{-1}]$ with $1 \le \ell < k$, so $R_{m,1}(x) \in \mathbb{Q}[x, x^{-1}, (1-x)^{-1}, \prod_{\ell=1}^{k-1}(1-x^\ell)^{-1}]$ and is regular at $x = \zeta$.

Now set $m = m_k$ and partition the finite index set of $Q_{m_k}(x)$ by $\ell = (p+q)/2$:
- By Lemma 1.6(2), if $\ell > k$ then $m(p,q) \ge m_\ell > m_k$, so no such pair enters the sum.
- If $\ell = k$, then by Lemma 1.6(1), $m(p,q) \le m_k$ holds iff $(p,q)$ is a minimizing pair, and their sum is $T_k(x)$ by Proposition 4.5.
- If $1 \le \ell < k$, then $S_{p,q}^{(m_k)}(x) \in \mathbb{Q}[x, x^{-1}, (1-x)^{-1}, (1-x^\ell)^{-1}]$ by Proposition 4.4(2).

Hence $R_{m_k,1}(x) - T_k(x) \in \mathbb{Q}[x, x^{-1}, (1-x)^{-1}, \prod_{\ell=1}^{k-1}(1-x^\ell)^{-1}]$. Applying Lemma 1.7 completes the proof of Theorem A. $\square$

**Proof of Corollary B:** Suppose for contradiction that $B(x,y) = \sum_{m\ge 0} R_{m,1}(x) y^m$ is $\partial_x$-D-finite over $\mathbb{C}(x,y)$. By the first paragraph of the proof of Theorem A, every $R_{m,1} \in \mathbb{Q}(x)$ satisfies $v_0(R_{m,1}) \ge 0$. By Lemma 1.2, there is a finite set $S \subset \mathbb{C}$ containing all poles of all $R_{m,1}(x)$. However, Theorem A shows that $\zeta_k := e^{2\pi i/k}$ is a pole of $R_{m_k,1}(x)$ for every $k \ge 2$. Since $\{\zeta_k : k \ge 2\}$ is infinite, this contradicts the finiteness of $S$. By Lemma 1.3 (with $r = 2$), $B(t^2,u^2)$ is not $\partial_t$-D-finite either. $\square$

**Proof of Corollary C:** If $\Phi(x_1,x_2,x_3)$ were $\partial_{x_1}$-D-finite over $\mathbb{C}(x_1,x_2,x_3)$ (with $(x_1,x_2,x_3) = (x,y,z)$), then Lemma 1.1 (with $n_0 = 1$) would imply that $B(x,y) = [z^1]\Phi(x,y,z)$ is $\partial_x$-D-finite over $\mathbb{C}(x,y)$, contradicting Corollary B. Hence $\Phi(x_1,x_2,x_3)$ is not $\partial_{x_1}$-D-finite over $\mathbb{C}(x_1,x_2,x_3)$, and by the $S_3$ permutation symmetry of $\Phi$ (Proposition 2.3(1)) it is not $\partial_{x_i}$-D-finite over $\mathbb{C}(x_1,x_2,x_3)$ for any $i \in \{1,2,3\}$. Applying Lemma 1.4 in each coordinate $x_i$ ($i \in \{1,2,3\}$; equivalently Lemma 1.4 in $x_1$ together with the $S_3$ permutation invariance of both $H$ and $\Phi$) shows that $p_{\mathrm{full}}(x_1,x_2,x_3) = H(x_1,x_2,x_3) + \Phi(x_1,x_2,x_3)$ is likewise not $\partial_{x_i}$-D-finite over $\mathbb{C}(x_1,x_2,x_3)$ for any $i \in \{1,2,3\}$. Next, applying Lemma 1.3 (with $r = 3$, permuting coordinate $i$ into the first variable) for each $i \in \{1,2,3\}$ shows that neither $\Phi(t_1^2,t_2^2,t_3^2)$ nor $p_{\mathrm{full}}(t_1^2,t_2^2,t_3^2)$ is $\partial_{t_i}$-D-finite over $\mathbb{C}(t_1,t_2,t_3)$ for any $i \in \{1,2,3\}$. In all cases the remaining two variables are kept independent, and by the remark following Definition 0.2, neither $\Phi$ nor $p_{\mathrm{full}}$ is jointly D-finite in $(x_1,x_2,x_3)$ or in $(t_1,t_2,t_3)$. $\square$

---

### 5.2 Related Work

1. **Zero-field anisotropic 3D Ising series (Hansel–Maillard–Oitmaa–Velgakis 1987; cf. Guttmann–Enting 1996; Viswanathan et al. 2022):** Hansel et al. proposed a low-order rational expression for $R_{2,1}$ (1987, Eq. (21)). The exact low-order resummation agrees with the proposed pole at $x=-1$ and residue $\mathrm{Res}_{x=-1}R_{2,1}=1/4$. The same computations find a pole of $R_{4,1}$ at the roots of $\Phi_3=1+x+x^2$. Theorem A gives an exact all-order pole-and-residue theorem with minimal order $m_k = \lfloor k^2/2 \rfloor$ (consistent with the exploratory finite-field check of $R_{6,1}$ over $\mathbb{F}_{65521}$ in `scripts/resummation/r61_certificate.py`, which found no nondivisibility witness modulo $65521$—a consistency check that by itself cannot rule out a pole in characteristic zero).
2. **Comparison with Rechnitzer (2006):** Analogous to Rechnitzer's proof that the anisotropic generating function of self-avoiding polygons is not D-finite via accumulating poles, but using 2D Ising form factors rather than polygon concatenations, and bypassing natural-boundary analysis via the purely algebraic Finite-Pole Lemma (Lemma 1.2).
3. **Complementarity with Ran Luo and Jiahua Tian (Oct–Nov 2026, `arXiv:2610.20569v1`, `arXiv:2611.08033v1`):** Luo and Tian proved *differential transcendence* (no algebraic differential equation in the coupling) for the Ising free energy in **nonzero magnetic field** via droplet isoperimetric volume growth ($|S| \sim m^{d/(d-1)}$). Specifically, `arXiv:2610.20569v1` establishes differential transcendence at every fixed real field $H \ne 0$ outside the countable set of algebraic-integer fugacities $z = e^{-2|H|}$ in every dimension $d \ge 2$ (via denominator/$p$-adic valuation growth and specialization at transcendental fugacities), while `arXiv:2611.08033v1` uses Galois conjugation and near-square droplet asymptotics to remove all real nonzero-field exceptions on the 2D square lattice and Lieb / equal-length chain-decorated square lattices, and in general dimension $d \ge 2$ resolves every real $H \ne 0$ whose fugacity $e^{-2|H|}$ has a real algebraic conjugate $> 1$ (plus coupled square layers for generic interlayer ratio). At roots of unity ($z = \pm 1$ on $\mathbb{R}$) all conjugates have modulus $1$ and all finite-place absolute values equal $1$, so these droplet-growth arguments give no conclusion at zero field $z = 1$. Theorem A and Corollaries B–C address the complementary **zero-field** ($H=0$) regime in $d = 3$. [Luo–Tian, §VI](https://arxiv.org/html/2611.08033v1#S6)
4. **Contemporaneous zero-field 3D Ising preprints (Nov–Dec 2026):**
   - **Z. C. Tu (27 Nov 2026, [`arXiv:2611.37518v1`](https://arxiv.org/html/2611.37518v1)), *Cyclotomic Resonances and Generic Non-D-finiteness of the Three-Dimensional Ising Model*:** Establishes cyclotomic resonances at total transverse degree $m + n = 2k - 1$ and deduces stronger multivariate non-D-finiteness results covering $\Phi$, $p_{\mathrm{full}}$, $e^{\Phi}$, and generic rays; its non-D-finiteness conclusion for $\Phi$ and $p_{\mathrm{full}}$ supersedes the coordinate-wise statement of Corollary C, and its Appendix G supplies finite-tree computational checks.
   - **J. Li, Y. Li, Y. Qi, and H.-Y. Sun (1 Dec 2026, [`arXiv:2612.02396v1`](https://arxiv.org/html/2612.02396v1)), *Differential Transcendence and Non-Holonomicity of the Three-Dimensional Ising Model*:** Proves the stronger nonlinear conclusion of *differential transcendence* at equal transverse couplings ($t_2 = t_3$) together with low-$T$ ODEs and isotropic per-site partition-function non-holonomicity, accompanied by a Lean 4 formalization repository.
   - **Specific distinction of Theorem A and the conditional Lean 4 pipeline:** Whereas Tu tracks total transverse degree $m + n = 2k - 1$ (requiring $\min(m,n) \ge \lceil (k-1)/2 \rceil$ to saturate pole order in Theorem D.1) and Li et al. specialize to $t_2 = t_3$ (combining all $R_{m,n}$ of fixed $m+n$), **Theorem A** tracks the **fixed single-interlayer slice** $B(x,y) = [z^1]\Phi(x,y,z) = \sum_{m \ge 0} R_{m,1}(x)y^m = \frac{1}{2}\sum_{(r,s)\ne(0,0)} C_{\mathrm{2D}}(r,s;t_1,t_2)^2$ coefficient-by-coefficient, identifying the exact quadratic first-occurrence order $m_k = \lfloor k^2 / 2 \rfloor$, simplicity of the poles of $R_{m_k,1}$ at primitive $k$-th roots, and their closed-form nonzero residue $-A_k \zeta^{m_k+1}/(k(1-\zeta)^{2m_k})$ (which overlaps with Tu's Table 2 only at $k = 2, 3$ and separates from total degree $2k-1$ for all $k \ge 4$, e.g., $R_{8,1}$ at total degree $9$ vs. $7$, and $R_{12,1}$ at total degree $13$ vs. $9$). In this framing, Corollaries B and C provide independent 2D form-factor and conditional Lean 4 cross-verification of zero-field non-D-finiteness. Archived symbolic $\mathbb{Q}(x)$ calculations reach $R_{4,1}$, and the later strip-transfer checks use finite-field arithmetic for $k=4,5$ and approximate Cauchy quadrature for $k=4$ as detailed in Remark 0.4. No priority claim is made over either preprint.

---

<a id="recommended-lean-4-formalization-order"></a>

### 5.3 Lean 4 Formalization

The Lean 4 library contains 28 modules, excluding the import file and executable audits. The module table lists the 25 mainline modules imported by [`lean/IsingDfinite.lean`](lean/IsingDfinite.lean). The three additional Stage 4 modules, `EllipticTheta.lean`, `EllipticIsingMatrix.lean`, and `KaufmanFermions.lean`, provide the partial formalization described under Formalization Boundary. The [Lean verification guide](lean/README.md) lists the build commands and executable audits for the theorem statements and axiom dependencies.

#### Summary of Manuscript vs. Lean / Computation Scope

| Item | Manuscript Scope | Actual Lean 4 / Script Coverage |
|---|---|---|
| Coefficient field of Theorem A | Paper proves $R_{m,1} \in \mathbb{Q}(x)$ (Part IV & §5.1) | Lean proves $\mathbb{C}(x)$ version (`SectorRationality.lean`), sufficient for Corollaries B–C (`theoremB_*`/`theoremC_*` in Lean) |
| Finite-volume interlayer factor | Open $M$-layer stacking gives $(M-1)/(2M)$ (Prop. 2.1) | Lean proves periodic stacking $1/2$ (`InterlayerExpansion.lean`), real seam bound (`LayerSeamBound.lean`), $(2M)^{-1}$ complex seam bound (`CubicClusterLimit.lean`), and common infinite-volume limit |
| Full-pressure additive constant | $p_{\mathrm{full}}$ uses $c_0 = \log 2$ | Lean proves Corollary C (`theoremC_*` in Lean) for `fullPressurePrefactor c₀` with arbitrary $c_0 \in \mathbb{C}$ (`MainTheorems.lean`, `CylinderAnalyticContinuation.lean`), specializing to $c_0 = \log 2$ |
| 2D finite-cylinder formula | Cites published Iorgov–Lisovyy (2011) & Bugrij–Lisovyy (2004, Eqs. (37)–(39)) | Lean takes `hFerro` or `hPara` as an explicit theorem hypothesis (`CylinderAnalyticContinuation.lean`); Stage 4 formalizes partial infrastructure through `KaufmanFermions` §4c (paused at literature boundary) |
| 3D cluster radius & 2D limit | Text uses $r_0 = 1/100$ and Dobrushin uniqueness (Prop. 2.3) | Lean proves complex cluster expansion on $r_0^{\mathrm{Lean}} = 10^{-3}$ (`CubicPolymers.lean`) and direct finite-round heat-bath coupling on $2(t+u) < 1$ (`TorusCylinderLocality.lean`) |
| $R_{6,1}$ mod $65521$ check | Exploratory finite-field consistency check only (`scripts/resummation/r61_certificate.py`) | Verifies absence of a nondivisibility witness modulo $65521$; does not exclude poles in characteristic zero |
| $R_{8,1}$ ($k = 4$) independent check | Manuscript derives the simple poles of $R_{8,1}$ at $\zeta = \pm i$ ($\Phi_4(\zeta) = 0$) analytically in Theorem A, with ordinary residues $\mathrm{Res}_{x=\pm i} R_{8,1}(x) = \mp i/8$ and normalized limits $\lim_{x\to\pm i}(1-x^4)R_{8,1}(x) = 1/2$ | 3D open-strip Laurent checks at one chosen root of $x^2+1$ per prime (3 primes) and approximate Cauchy quadrature around $i$ (`VerifyR81Strip3D.java`) |
| $R_{12,1}$ ($k = 5$) independent check | For each primitive complex fifth root $\zeta=e^{2\pi i j/5}$, $j=1,2,3,4$, Theorem A gives $R_{0,1},\dots,R_{11,1}$ regular at $\zeta$ and $\lim_{x\to\zeta}(1-x^5)R_{12,1}(x)=256\zeta^{12}/(1-\zeta)^{24}$. The table in §0.3 uses $j=1$. | The 2D open-strip width difference (`W=13-12`) uses a preselected degree-72 shift polynomial. It tests 10 shifts at the finite-field roots $862188383$ and $158844040$ modulo $1000000321$. [Archived results](scripts/theoremA-verify/r121_strip2d_results.json) |

| Lean Module | Contents from This Proof | Verification Status |
|---|---|---|
| `IsingDfinite/PrimitiveRoots.lean` | Low-order cyclotomic denominator nonvanishing (`1 - ζ^j ≠ 0` for `0 < j < k`) | **Verified** (Stage 1) |
| `IsingDfinite/Combinatorics.lean` | **Lemmas 1.5 & 1.6**: Vandermonde Laurent constant term (`vandermonde_laurent_constant_term`, `vandermondeConstTerm_eq`), extremal partition `mMin`, `mPair`, `sectorPairs`, `topSectorPairs` | **Verified** (Stage 1) |
| `IsingDfinite/RationalPoles.lean` | **Lemmas 1.2 & 1.7**: Finite-Pole Lemma (`finite_pole_lemma`), principal part `T_k`, lower-sector regularity, simple pole & exact nonzero residue isolation (`lemma1_7_pole_and_residue`) | **Verified** (Stage 1) |
| `IsingDfinite/AlgebraicCore.lean` | **Lemmas 1.1 & 1.4** on `RatSeries K = K(x)[[y]]`: coefficient extraction, additive closure | **Verified** (Stage 1) |
| `IsingDfinite/SquaringParity.lean` | **Lemma 1.3**: iterated chain rule & characteristic-0 variable-squaring parity projection (`squaring_parity_projection_XY`) | **Verified** (Stage 1) |
| `IsingDfinite/Dispersion.lean` | **Lemma 4.1(1)** factorization, **Prop. 3.1** algebraic core, **Prop. 4.5** candidate leading-order algebraic formulas (`leadingCn_eq`, `ratCompSq_leadingPairSite`, finite-truncation geometric sum `leadingPairSite_geom_trunc`, and top-pair sum `sum_leadingSectorSum_eq_principalPart` via Lemmas 1.5–1.6) | **Verified** (Stage 1) |
| `IsingDfinite/FormalSeries.lean` | General formal power series `FPS1`/`FPS2`/`FPS3` ($K[[x,y,z]]$), exact Taylor embedding `taylorAtZero` + derivative/squaring compatibility, genuine non-rational `fullPressurePrefactor c₀`, **Lemmas 1.1/1.3/1.4** and $S_3$ symmetry in $K[[x,y,z]]$ | **Verified** (Stage 1) |
| `IsingDfinite/MainTheorems.lean` | **`SectorSumIsingData`** (eq. (4.7) + Props. 4.4–4.5), derived `sectorSum_first_pole_order` & `sectorSum_remainder_localized`, **Main Theorem A & Supplementary Corollaries B–C** (`theoremA_all_order_poles`, `theoremB_*`, `theoremC_*`, including genuine logarithmic full pressure & all three axes under $S_3$) | **Verified** (Stage 1) |
| `IsingDfinite/ComplexFormFactor.lean` | **Stage 2A (Prop. 4.5 analytic discharge of `sector_leading`)**: complex primitive roots (`complex_exists_primitiveRoot`), $n$-fold normalized `torusIntegral` & `torusIntegral_evalLaurent`, explicit holomorphic branch roots `SBranch`/`rhoBranch` (`SBranch_sq_eq`), actual eq. (4.4) integral `formFactorCn`, exact evaluation `tildeCn_at_zero_eq` via `vandermonde_laurent_constant_term`, exact leading Taylor coefficient extraction `formFactorPair_leading_taylorCoeff`, unconditional infinite spatial sum `hasSum_leadingPair_eq_leadingSectorSum` over $\mathbb{Z}^2\setminus\{(0,0)\}$, rational identity theorem `ratFun_eq_of_evalAt_on_Ioo`, `discharge_sector_leading`, `SectorSumIsingData.ofFormFactorAnalytic`, and `theoremsBC_complex` | **Verified** (Stage 2A) |
| `IsingDfinite/FormFactorHolomorphy.lean` | **Stage 2B-1 (Lemma 4.2 eq. (4.5) & unconditional holomorphicity/Taylor series)**: exact $u$-parity law `formFactorCn_neg_u` & pair evenness `formFactorPair_even` via $2\pi$-periodic torus shift `torusIntegral_shift_pi`; Cauchy first-derivative bound `cauchy_norm_deriv_le` & general parametric holomorphicity `differentiableOn_torusIntegral`; uniform-radius holomorphicity `differentiableOn_tildeCn_uniform`; canonical convergent Taylor series `formFactorPair_hasSum_taylor` (`formFactorPairTaylorCoeff` via `iteratedDeriv`); vanishing of odd & sub-leading Taylor coefficients (`formFactorPair_taylorCoeff_odd_zero`, `formFactorPair_taylorCoeff_leading`); upgraded constructor `SectorSumIsingData.ofFormFactorIteratedDeriv` | **Verified** (Stage 2B-1) |
| `IsingDfinite/InterlayerExpansion.lean` | **Stage 2B-2 (Periodic-stacking analogue of Proposition 2.1)**: exact finite-volume 3D Ising reduced partition function `Z3DRedPoly` on $L \ge 3$ **periodic** layers (requiring even $L \ge 4$ for squared-temperature variables in finite boxes) with arbitrary finite slice $V$ and $\mathbb{Z}_2$-symmetric layer weight $w$; exact coefficients `[t₃^0]`, `[t₃^1] = 0` (single-layer $\mathbb{Z}_2$ flip), `[t₃^2]` (`Z3DRedPoly_coeff_two_corr`); exact finite-volume free energy derivatives (`finiteVolumePhi_derivs_zero`) and translation-invariant specialization (`finiteVolumePhi_second_deriv_transInv`, coefficient $\tfrac{1}{2}$ vs. open-stacking $\tfrac{M-1}{2M}$ in Prop. 2.1) | **Verified** (Stage 2B-2) |
| `IsingDfinite/ContourBounds.lean` | **Stage 2C-1 (Lemma 4.1(2) eq. (4.2), Lemma 4.2(1), & Proposition 4.3)**: quantitative polyannulus bounds `polyannulus_bounds` ($\|S\| \ge \frac{2(1-t^2)}{17t}$, $\|\rho\| \le \frac{1+t}{2}$ on $\|u\| \le \varepsilon_0(t)$, $\frac{9}{20} \le \|\omega\| \le \frac{9}{4}$); prefactor bound `norm_tildePn_le`; radial Cauchy contour deformation `circleAvg_eq_of_differentiableOn_annulus` & `torusIntegral_radial_shift`; uniform exponential decay `norm_formFactorCn_le` (eq. (4.6)); Weierstrass $M$-test holomorphicity `differentiableOn_isingBSeries` of the quadruple form-factor series `isingBSeries t`; exact termwise finite-sector Taylor identity `isingBSeries_taylorCoeff_eq_sector_sum` (eq. (4.7)) & identity-theorem bridge `iteratedDeriv_eq_isingBSeries_of_eq_on_Ioo` | **Verified** (Stage 2C-1) |
| `IsingDfinite/SectorRationality.lean` | **Stage 2C-2 (Proposition 4.4 over $\mathbb{C}(x)$ & explicit-series unification)**: localized rings `InBaseRingT`/`InSectorRingT` & even lifting `even_inSectorRingT_lifts_to_singleSectorRing`; holomorphic `taylorCoeff` calculus (`taylorCoeff_mul`, `taylorCoeff_comp_analytic`, `torusIntegral_taylorCoeff`); well-graded Laurent formal series `Realizes` & `RPolyRealizes` over `InBaseRingT`; **Prop. 4.4(1) & fixed-sector Laurent structure** (`tildeCn_taylor_structure`, `formFactorPair_taylor_structure`); Eulerian geometric summation `hasSum_pow_mul_geom` & $t \mapsto -t$ parity `formFactorPair_even_t`; **Prop. 4.4(2)** fixed-sector $\mathbb{C}(x)$-rationality & pole localization `exists_sectorRatFun`; Stage 2C entrypoints `SectorSumIsingData.ofPhysicalBSeries` and `theoremsBC_ofPhysicalBSeries` | **Verified** (Stage 2C-2) |
| `IsingDfinite/HolomorphicBridge.lean` | **Stage 2D (Positive-real physical kernel identification & holomorphic-germ entrypoint)**: Onsager couplings `physK`/`physKStar`, eq. (3.1) dispersion `physA_eq_hyperbolic` & positive energy `physGamma`, branch identifications `SBranch_eq_sinh_physGamma` ($S = \sinh\gamma > 0$) and `rhoBranch_eq_exp_neg_physGamma` ($\rho = e^{-\gamma}$), 4th-power prefactor match `pow_mul_tildePn_eq_physPrefactor`, pair-factor match `pair_factor_eq_sin_div_sinh`, exact term-by-term and series identifications `physFormFactorCn_eq_formFactorCn` and `physBSeries_eq_isingBSeries`; Cauchy circle average `taylorCoeff_eq_torusIntegral` & joint-germ coefficient holomorphicity `differentiableOn_taylorCoeff_snd`; identity-theorem origin-regularity & Taylor-series discharge `isRegularAt_and_taylorAtZero_of_holomorphic_eq_on_Ioo` (eliminating `R`, `R_reg_zero`, and `Φ_z1_eq`); tightened entrypoints `ofHolomorphicGerm`, `ofPhysicalFormFactorGerm`, `theoremsABC_ofHolomorphicGerm`, `theoremsABC_ofPhysicalFormFactorGerm`, and `theoremC_all_axes_ofPhysicalFormFactorGerm` | **Verified** (Stage 2D) |
| `IsingDfinite/LayerSeamBound.lean` | Open stacking defined by omitting the last-to-first interface. Exact finite real partition function sandwich and per-spin pressure bound `cyclic_open_pressure_abs_le`. | **Verified** (finite volume) |
| `IsingDfinite/TorusLayer.lean` | Concrete square-torus bond weights, positivity, spin flip, and correlation translation invariance. Periodic interlayer expansion and real seam bound specialized to these weights. | **Verified** (finite volume) |
| `IsingDfinite/TorusSAWBound.lean` | **Stage 2E-1 (Lemma 2.2)**: 2D square-torus high-temperature van der Waerden expansion (`Z2D_torusLayerWeight_eq_evenSubgraphs`, `S2D_torusLayerWeight_eq_pairSubgraphs`), Griffiths I nonnegativity, uniform SAW decay bound `corr2D_torusLayerWeight_saw_bound` ($0 \le C_L(0, x) \le 2 \cdot 2^{-d_L(0,x)}$ on $0 \le t, u \le 1/8$), and dominated convergence `tendsto_torusLayer_sum_corr2D_sq` | **Verified** (Stage 2E-1) |
| `IsingDfinite/ClusterExpansion.lean` | **Stage 2E-2 (Abstract Kotecký–Preiss 1986 Cluster Expansion)**: undirected graph combinatorics, Penrose (1967) BFS tree-graph inequality (`abs_ursellSum_le_card_trees`), rooted-tree recursion (`kotecky_preiss_treeSum_le`), pinned & exponential-tail bounds (`kotecky_preiss_pinned_bound`, `kotecky_preiss_tail_bound`), absolute convergence & holomorphicity (`kotecky_preiss_summable`, `differentiableOn_clusterLog`), labeled-graph exponential identity (`complex_exp_clusterLog_eq_polymerPartition`), zero-freeness (`polymerPartition_ne_zero`), and real-log agreement (`clusterLog_real_eq_log`) | **Verified** (Stage 2E-2) |
| `IsingDfinite/CubicPolymers.lean` | **Stage 2E-3 (Concrete 3D Simple-Cubic Ising Polymers)**: 3D cubic box `Box3D L M = SquareTorus L × ZMod M` & bonds (`allBondsCyc`, `allBondsOpen`), exact real match `Z3DCycC_real_eq_Z3DRedPoly`, 3D van der Waerden & polymer factorization (`Z3D_of_bonds_eq_evenSubgraphs`, `evenSubgraphs_eq_polymerPartition`), even-box directional sublattice parity (`even_countDir_of_isEvenSubgraph3D`, `polymerActivitySq_sq_eq`), doubled-walk connected-subgraph counting (`card_connected_bonds_le`, $\le 36^n$), and concrete Kotecký–Preiss verification (`cubic_sum_pinned_le`, `cubic_kotecky_preiss_bound` on `cubicRadius = 1/1000`) | **Verified** (Stage 2E-3) |
| `IsingDfinite/CubicClusterLimit.lean` | **Stage 2E-4 (Uniform Complex Limit, Seam Bound, $S_3$ Symmetry & Conditional 3D Ising Bridge)**: finite-volume squared-variable complex pressures `phiCycSq` / `phiOpenSq`, exact real-axis match `phiCycSq_real_eq`, uniform complex seam bound `norm_phiCycSq_sub_phiOpenSq_le` ($\le (2M)^{-1}$), translation-invariant origin-pinned representation & centered $R$-box bijection, uniform exponential Cauchy convergence `norm_phiCycSq_sub_phiInfSq_le` / `norm_phiOpenSq_sub_phiInfSq_le` to the common infinite-volume complex limit `phiInfSq` (plus real open-layer convergence `tendsto_real_openLayerPressure_to_phiInfSq`), bounded separate-to-joint holomorphicity (`differentiableOn_uncurry_of_separate_bounded`), mixed Taylor commutativity (`taylorCoeff_comm`), $S_3$ symmetries (`swapXY3_Φ_3D_FPS`, `swapXZ3_Φ_3D_FPS`), complex Cauchy extraction of jointly holomorphic `B_3D` & `Φ_3D_FPS`, finite-volume match `B_cyc_real_eq_half_sum_corr2D_sq`, and conditional 3D simple-cubic Ising theorems `cubic_3d_ising_theoremsABC` & `cubic_3d_ising_all_axes_not_DFinite` (assuming the pointwise 2D torus-to-PF limit `hPartIII`) | **Verified** (Stage 2E-4) |
| `IsingDfinite/PartIIILocality.lean` | Single-bond heat-bath influence inequality, finite-depth iteration of disagreement inequalities, and composition of the local comparison with the cylinder spectral limit | **Verified** (Stage 3) |
| `IsingDfinite/CylinderTransfer.lean` | **Stage 3A (Transfer-Matrix Construction & Perron–Frobenius Cylinder Limit)**: rectangular $A \times N$ torus weights `rectTorusWeight`, row transfer matrix `transferMat N t u` (`2^N × 2^N` real symmetric strictly positive), exact trace identities `Z2D_rectTorusWeight_eq_trace` / `S2D_rectTorusWeight_eq_trace`, self-contained symmetric Perron–Frobenius theorem `symmetric_perron_frobenius`, exact infinite-length cylinder correlation `cylCorr2D_transfer`, and longitudinal limit `tendsto_corr2D_rectTorus_to_cylCorr2D_transfer` | **Verified** (Stage 3A) |
| `IsingDfinite/TorusCylinderLocality.lean` | **Stage 3B (Concrete Finite-Round Heat-Bath Coupling & Torus–Cylinder Comparison)**: maximal Bernoulli coupling `coupleBern`, finite-round Glauber/heat-bath sweeps (`hbStep`, `hbSweepList`) invoking `PartIIILocality.single_bond_heat_bath_influence`, exponential boundary-disagreement decay `exists_coupling_disagree_le_pow` ($\le \alpha^K$ on $\alpha = 2(t+u) < 1$), exact torus conditioning `corr2D_rectTorus_eq_convex_avg`, quantitative torus-to-rectangle and torus-to-cylinder bounds `corr2D_torus_rect_diff_le` / `corr2D_torus_cyl_diff_le`, and discharge of the local comparison premise `tendsto_torus_sub_cylCorr2D_transfer` | **Verified** (Stage 3B) |
| `IsingDfinite/CylinderWidthLimit.lean` | **Stage 3C (Proposition 3.2 — Paramagnetic Cylinder Circumference Limit $N \to \infty$)**: exact finite-circumference spectral definitions (`thetaP`, `thetaA`, `cylInvLambda`, `cylNu`, `cylXiT`, `cylXiAbs`, `cylG`, `cylCorr2D_ferro`, `cylCorr2D_para`), self-contained $O(N^{-2})$ periodic midpoint quadrature `periodic_midpoint_diff_le`, uniform $C^3$ dispersion bounds (`physGamma_zero_le`, `physGamma_periodic`), quantitative asymptotics `cyl_params_asymptotics` ($\Lambda^{-1} \to 0$, $\nu \to 0$, $\xi_T \to 1$), multivariate torus Riemann-sum convergence `tendsto_riemannSum_torusIntegral`, uniform sector domination, and **Proposition 3.2** `tendsto_cylCorr2D_para_to_physCorr2D` ($\texttt{cylCorr2D\_para} \to \texttt{physCorr2D}$ on $0 < u \le \varepsilon_0(t)$) | **Verified** (Stage 3C) |
| `IsingDfinite/CylinderAnalyticContinuation.lean` | **Stage 3D (Proposition 3.1 Analytic Continuation & End-to-End 3D Ising Assembly)**: local holomorphic identity principle `eqOn_Ioo_of_local_holomorphic_ext`; Riesz-projection local holomorphicity `local_holomorphic_cylCorr2D_transfer` of the transfer-matrix correlation across the critical point $t_c = (1-u)/(1+u)$; cyclotomic sine products (`prod_sin_sq_half_thetaA`, `prod_sin_sq_half_thetaP_erase_zero`) & exact hyperbolic cancellation `one_sub_inv_sinh_sq_eq`; manifestly holomorphic zero-mode continuation `ferroContinuedC` / `local_holomorphic_ferroContinued` with ferromagnetic match `ferroContinued_eq_ferro` and Remark 6.2 paramagnetic transformation `ferroContinued_eq_para` via the even$\leftrightarrow$odd bijection $Q \mapsto Q \triangle \{0\}$; **Proposition 3.1** `cylCorr2D_transfer_eq_para_of_ferro`; and end-to-end 3D simple-cubic Ising theorems `cubic_3d_ising_theoremsABC_of_ferro_cylinder` / `cubic_3d_ising_all_axes_not_DFinite_of_ferro_cylinder` (assuming manuscript Eq. (3.2) / Iorgov–Lisovyy 2011 §2 & Thm. 6.1) and `cubic_3d_ising_theoremsABC_of_para_cylinder` / `cubic_3d_ising_all_axes_not_DFinite_of_para_cylinder` (assuming manuscript Eq. (3.3) / Bugrij–Lisovyy 2004, Eqs. (38)–(39)) | **Verified** (Stage 3D) |

#### Formalization Boundary
1. **Stage 1 (Part I — Verified):** From `SectorSumIsingData` (`sector_sum`, `sector_localized`, `sector_leading`, `R_reg_zero`), Lean 4 derives the lower-localized remainder decomposition, exact first-occurrence order $m_k = \lfloor k^2/2 \rfloor$, all-order simple poles & residues (Theorem A), and the supplementary non-D-finiteness of $B$, $\Phi$, and the real logarithmic $p_{\mathrm{full}}$ (Corollaries B–C; `theoremB_*`/`theoremC_*` in Lean) in general formal power series $K[[x,y,z]]$ in both $(x,y,z)$ and $(t_1,t_2,t_3)$.
2. **Stage 2A–2D (Part IV Analysis + Positive-Real Kernel & Holomorphic-Germ Bridge — Verified):**
   - Across `ComplexFormFactor.lean`, `FormFactorHolomorphy.lean`, `ContourBounds.lean`, `SectorRationality.lean`, and `HolomorphicBridge.lean`, Part IV's analytic estimates, termwise sector decomposition, fixed-sector $\mathbb{C}(x)$-rationality and pole localization, leading-order evaluation, and positive-real identification with the explicit (PF) kernel (`physFormFactorCn`, `physBSeries`) are machine-verified. The $\mathbb{Q}(x)$ coefficient field in the manuscript's Theorem A is outside this Lean result.
   - Through `SectorSumIsingData.ofPhysicalFormFactorGerm`, `theoremsABC_ofPhysicalFormFactorGerm`, and `theoremC_all_axes_ofPhysicalFormFactorGerm`, Lean 4 does not assume rational coefficients `R`, origin regularity `R_reg_zero`, or `Φ 1 = ofRatSeries`.
3. **Stage 2E (Part II Concrete 3D Simple-Cubic Ising Pressure Limit — Verified):**
   - `TorusSAWBound.lean`, `ClusterExpansion.lean`, `CubicPolymers.lean`, and `CubicClusterLimit.lean` verify the uniform complex Kotecký–Preiss cluster expansion, open-vs-cyclic seam bound, $S_3$ symmetry of `Φ_3D_FPS`, complex Cauchy extraction of `B_3D`, and the 2D SAW domination estimate on even cubes `boxSide k = 2k + 4` and $\|x\|, \|y\|, \|z\| \le 10^{-6}$ (`cubicSqRadius = (1/1000)^2`).
4. **Stage 3A–3D (Part III Cylinder Limit, Heat-Bath Locality, Prop. 3.1 & Prop. 3.2 — Verified):**
   - `CylinderTransfer.lean`, `TorusCylinderLocality.lean`, `CylinderWidthLimit.lean`, and `CylinderAnalyticContinuation.lean` completely discharge the pointwise 2D square-torus spectral limit `hPartIII` from `CubicClusterLimit.lean` modulo the single published finite-cylinder formula below.
   - The finite-volume and width estimates proved in Lean are:
     - the transfer-matrix Perron–Frobenius longitudinal limit $\lim_{A\to\infty}\langle\sigma_0\sigma_{(r,s)}\rangle_{A\times N} = \texttt{cylCorr2D\_transfer}\;N\;t\;u\;r\;s$;
     - the concrete finite-round heat-bath Dobrushin comparison $\lim_{k\to\infty}(\langle\sigma_0\sigma_{(r,s)}\rangle_{\mathbb{T}_{2k+4}} - \texttt{cylCorr2D\_transfer}\;(2k+4)\;t\;u\;r\;s) = 0$ on $2(t+u) < 1$;
     - **Proposition 3.2** (`tendsto_cylCorr2D_para_to_physCorr2D`): as $N\to\infty$ the explicit sum in Eq. (3.3) converges to `physCorr2D` for each $0<t<1$ and $0<u\le\varepsilon_0(t)$. The finite-size factors have separate quantitative estimates.
   - **Proposition 3.1** (`cylCorr2D_transfer_eq_para_of_ferro`) takes the ferromagnetic equality as `hFerro`. It proves the paramagnetic equality by locally extending the transfer correlation and the desingularized spectral expression across $t_c=(1-u)/(1+u)$.
5. **Single Remaining External Literature Input (External Theorem IL / Bugrij–Lisovyy):**
   - Theorem A (over $\mathbb{C}(x)$) and supplementary Corollaries B–C (`theoremB_*`/`theoremC_*` in Lean, for `Φ_3D_FPS` and `fullPressurePrefactor c₀ + Φ_3D_FPS` with arbitrary `c₀ : ℂ`, including all three axes $\partial_{x_i}$ and $\partial_{t_i}$ separately with the other two variables independent) for the actual 3D simple-cubic Ising model `Φ_3D_FPS` are now machine-verified in Lean 4 from a **single** external hypothesis:
     - `cubic_3d_ising_theoremsABC_of_ferro_cylinder` and `cubic_3d_ising_all_axes_not_DFinite_of_ferro_cylinder` assume manuscript Eq. (3.2) for $N=2k+4$, $0<u<1$ and $(1-u)/(1+u)<t<1$. The paper-level input combines Iorgov–Lisovyy's transfer spectrum and translation formulas in §2 with the vacuum specialization of Theorem 6.1, Eq. (6.6). [Iorgov–Lisovyy 2011](https://arxiv.org/pdf/1012.2856)
     - `cubic_3d_ising_theoremsABC_of_para_cylinder` and `cubic_3d_ising_all_axes_not_DFinite_of_para_cylinder` take the paramagnetic equality directly on $0<t<(1-u)/(1+u)$. Manuscript Eq. (3.3) corresponds to Bugrij–Lisovyy's Eqs. (38)–(39), published in 2004 and archived in 2007. [Bugrij–Lisovyy](https://arxiv.org/pdf/0708.3643)
6. **Stage 4 (Partial Formalization of the Ferromagnetic Input — Paused at Literature Boundary):**
   - `EllipticTheta.lean` and `EllipticIsingMatrix.lean` provide the real physical-cycle parametrization, the Frobenius determinant, the four-point Pfaffian identity, and the explicit $|\det A|$ and $A^{-1}B$ of the concrete spin-induced Bogoliubov transformation.
   - `KaufmanFermions.lean` through §4c provides the concrete Pauli and Majorana operators, the transfer-matrix factorization and sector agreement, a complete abstract CAR Fock basis, explicit fermion intertwiners, the spin-induced Bogoliubov transformation, and the NS and R parity identities. The Ramond translation lemma retains the vacuum translation eigenvalue $\zeta$ as a premise.
   - The physical vacuum eigenvalues, identification of the Perron state, the vacuum phase $\zeta=1$, and the physical Fock-sum formula remain unformalized, as does the step from the Bogoliubov matrix identities to general vacuum-to-even-particle squared amplitudes. Because the finite-cylinder formula is already proved in published literature, Stage 4 formalization is paused at §4c, and the Stage 3 theorem signatures continue to take the finite-cylinder input explicitly. [Executable Stage 4 audit](lean/Stage4Audit.lean)

---

## References

- **Abe, R. (1970).** *Some Remarks on Perturbation Theory and Phase Transition with an Application to Anisotropic Ising Model.* *Prog. Theor. Phys.* **44**(2), 339–347. [doi:10.1143/PTP.44.339](https://academic.oup.com/ptp/article/44/2/339/1882499)
- **Bugrij, A. I., & Lisovyy, O. (2004 / arXiv 2007).** *Correlation function of the two-dimensional Ising model on a finite lattice. II.* *Theor. Math. Phys.* **140**, 987–1000. [arXiv:0708.3643](https://arxiv.org/abs/0708.3643)
- **Delfino, G., & Grinza, P. (2004).** *Universal ratios along a line of critical points: The Ashkin–Teller model.* *Nucl. Phys. B* **682**(3), 521–550. [doi:10.1016/j.nuclphysb.2004.01.007](https://doi.org/10.1016/j.nuclphysb.2004.01.007) · [arXiv:hep-th/0309129](https://arxiv.org/abs/hep-th/0309129)
- **Di Francesco, P., Saleur, H., & Zuber, J.-B. (1987).** *Critical Ising correlation functions in the plane and on the torus.* *Nucl. Phys. B* **290**, 527–581.
- **Dobrushin, R. L. (1968).** *The problem of uniqueness of a Gibbsian random field and the problem of phase transitions.* *Funct. Anal. Appl.* **2**, 302–312 (Russian original: *Funktsional. Anal. i Prilozhen.* **2**(4), 44–57). [Math-Net.Ru record](https://www.mathnet.ru/php/archive.phtml?jrnid=faa&option_lang=eng&paperid=2795&wshow=paper)
- **Duminil-Copin, H., & Panis, R. (2025).** *New lower bounds for the (near) critical Ising and $\varphi^4$ models' two-point functions.* *Commun. Math. Phys.* **406**, 56 (preprint 2024). [arXiv:2404.05700](https://arxiv.org/abs/2404.05700)
- **Frobenius, F. G. (1882).** *Über die elliptischen Funktionen zweiter Art.* *J. Reine Angew. Math.* **93**, 53–68.
- **Guttmann, A. J., & Enting, I. G. (1996).** *Solvability of Some Statistical Mechanical Systems.* *Phys. Rev. Lett.* **76**, 344–347. [doi:10.1103/PhysRevLett.76.344](https://doi.org/10.1103/PhysRevLett.76.344)
- **Hansel, D., Maillard, J. M., Oitmaa, J., & Velgakis, M. J. (1987).** *Analytical Properties of the Anisotropic Cubic Ising Model.* *J. Stat. Phys.* **48**(1/2), 69–80. [doi:10.1007/BF01010400](https://doi.org/10.1007/BF01010400)
- **Iorgov, N., & Lisovyy, O. (2011).** *Ising correlations and elliptic determinants.* *J. Stat. Phys.* **143**, 33–59 (2011). [doi:10.1007/s10955-011-0154-6](https://link.springer.com/article/10.1007/s10955-011-0154-6) · [arXiv:1012.2856v2](https://arxiv.org/abs/1012.2856)
- **Kaufman, B. (1949).** *Crystal statistics. II. Partition function evaluated by spinor analysis.* *Phys. Rev.* **76**, 1232–1243.
- **Kotecký, R., & Preiss, D. (1986).** *Cluster expansion for abstract polymer models.* *Commun. Math. Phys.* **103**(3), 491–498. (Criterion applied in Proposition 2.3 and `ClusterExpansion.lean`).
- **Li, J., Li, Y., Qi, Y., & Sun, H.-Y. (2026).** *Differential Transcendence and Non-Holonomicity of the Three-Dimensional Ising Model.* [arXiv:2612.02396v1](https://arxiv.org/html/2612.02396v1)
- **Luo, R., & Tian, J. (2026a).** *Droplets obstruct Onsager-type solutions of the Ising model in a magnetic field.* [arXiv:2610.20569v1](https://arxiv.org/abs/2610.20569)
- **Luo, R., & Tian, J. (2026b).** *Galois conjugation, droplet growth, and the differential transcendence of the Ising model in nonzero field.* [arXiv:2611.08033v1](https://arxiv.org/abs/2611.08033)
- **Nickel, B. (1999).** *On the singularity structure of the 2D Ising model susceptibility.* *J. Phys. A: Math. Gen.* **32**(21), 3889–3906. [doi:10.1088/0305-4470/32/21/303](https://doi.org/10.1088/0305-4470/32/21/303)
- **Oitmaa, J., & Enting, I. G. (1975).** *Critical behaviour of a two-layer Ising system.* *J. Phys. A: Math. Gen.* **8**(7), 1097–1114. [doi:10.1088/0305-4470/8/7/013](https://doi.org/10.1088/0305-4470/8/7/013)
- **Penrose, O. (1967).** *Convergence of fugacity expansions for classical systems.* In *Statistical Mechanics: Foundations and Applications*, T. A. Bak (ed.), Benjamin, New York.
- **Rechnitzer, A. (2006).** *Haruspicy 2: The anisotropic generating function of self-avoiding polygons is not D-finite.* *J. Combin. Theory Ser. A* **113**, 520–546. [arXiv:math/0406450](https://arxiv.org/abs/math/0406450)
- **Tracy, C. A., & Widom, H. (2014).** *On the Singularities in the Susceptibility Expansion for the Two-Dimensional Ising Model.* *J. Stat. Phys.* **156**, 1125–1135. [arXiv:1403.3966](https://arxiv.org/abs/1403.3966)
- **Tu, Z. C. (2026).** *Cyclotomic Resonances and Generic Non-D-finiteness of the Three-Dimensional Ising Model.* [arXiv:2611.37518v1](https://arxiv.org/html/2611.37518v1)
- **Viswanathan, G. M., et al. (2022).** *What Does It Take to Solve the 3D Ising Model?* [arXiv:2205.12357](https://arxiv.org/abs/2205.12357)
- **Wiseman, S., & Domany, E. (1995).** *Critical behavior of the random-bond Ashkin-Teller model: A Monte Carlo study.* *Phys. Rev. E* **51**(4), 3074–3086. [doi:10.1103/PhysRevE.51.3074](https://journals.aps.org/pre/abstract/10.1103/PhysRevE.51.3074) · [arXiv:cond-mat/9411046](https://arxiv.org/abs/cond-mat/9411046)
- **Yamada, K. (1984).** *On the spin-spin correlation function in the Ising square lattice and the zero field susceptibility.* *Prog. Theor. Phys.* **71**, 1416–1418. [doi:10.1143/PTP.71.1416](https://doi.org/10.1143/PTP.71.1416)
- **Yang, C. N. (1952).** *The Spontaneous Magnetization of a Two-Dimensional Ising Model.* *Phys. Rev.* **85**(5), 808–816. [doi:10.1103/PhysRev.85.808](https://journals.aps.org/pr/abstract/10.1103/PhysRev.85.808)
