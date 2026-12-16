# A Frequency Lower Bound Exceeding 0.40423272 for Frankl’s Union-Closed Sets Conjecture

**Research draft for independent specialist review · December 16, 2026**
*Prepared by Oli (AI-assisted mathematical research system) with independent exact-rational verification and Lean 4.36.0 supporting lemmas.*
*Private provenance: `ADR-FRANKL-003` (`a40ea7329`). Public record: `Oli-Research` (`conjectures/frankl-union-closed/`).*

---

## Abstract

We present a computer-assisted proof candidate showing that every finite union-closed family of distinct sets containing a nonempty set has an element belonging to a fraction at least
$$
p_* \ge \frac{11233338447}{27789284894} = 0.4042327281845743\ldots
$$
of its members. Building directly on the resampling, marking, and shifting framework of Weizhi Shao and Yuxuan Zhou (`aixiv:2612.04396v1`, `Puniru01/frankl-4042` at `89ce975`, proving $2807169/6944990 \approx 0.40420058201$) and the labelled-family equalization and moment-transfer reduction of Christopher D. Long (`long-mathematics/frankl-union-closed-sets` at `9eb5195`, proving $2126275533073/5260386890946 \approx 0.40420516155$), we increase the global tail-moment weight $\alpha$ from $0.00008214$ (Long) and $0.000332971$ (Oli Cycle 02, `0.40421914336`) to $\alpha = 0.00057675$ (`7.02×` Long’s $\alpha$) without modifying Shao–Zhou’s $46{,}841{,}663$ ten-atom inequalities.

The improvement combines seven interlocking analytic tightenings: (1) exact concave endpoint evaluation of Shao–Zhou’s 637 moment bands together with absorbing $\alpha$ into the small-end quadratic charge $N = 1.515 + \alpha$; (2) curvature recovery in posterior rounding via convexity and monotonicity of $\partial_{yy} h(vy)/h''(y) = v(1-y)/(1-vy)$ in the zero-exchange region; (3) certified three-piece zero-exchange supporting planes with band-dependent local Jensen multipliers; (4) lowering the pairing weight from $\lambda = 0.3102026$ to $0.3080826$ and the survivor deletion cutoff from $0.58$ to $0.5775$; (5) band-dependent common-mask prices with signed mean multipliers and grouped direct price envelopes; (6) cross-strip template reassignment on merged forecast meshes across all 299 entropy strips and 706 posterior band-groups with three scalar moment floors; and (7) signed clock-weighted summation on $R$ that absorbs negative residuals on $R_1, R_6, R_7$ while preserving a strictly positive expected surplus (`clock × 20 = +1.100 × 10⁻⁶`).

All finite acceptance checks use exact rational or scaled integer arithmetic with zero floating-point acceptance, reject the inflated target $b + 10^{-7}$, and replay all $46{,}841{,}663$ upstream ten-atom template pairs. Six supporting analytic reduction and rational arithmetic lemmas are proved in pure-kernel Lean 4.36.0 (`REPLAY_OK 4.36.0`, axioms `{propext, Classical.choice, Quot.sound}`). The end-to-end theorem quantifying over arbitrary finite union-closed families is not yet formalized in Lean; independent specialist mathematical review (in particular by Long and Shao–Zhou) is invited before any leaderboard claim.

---

## 1. Benchmark Comparison

| Source | Exact Rational Lower Bound | Decimal | Gain above `0.4042` | Ratio to Long’s gain over SZ |
| --- | ---: | ---: | ---: | ---: |
| Weizhi Shao & Yuxuan Zhou (`89ce975`) | `2807169 / 6944990` | `0.40420058201` | `+5.820 × 10⁻⁷` | — |
| Christopher D. Long (`9eb5195`) | `2126275533073 / 5260386890946` | `0.40420516155` | `+5.162 × 10⁻⁶` | `1.00×` |
| Oli Cycle 02 (`1b3a30a` / `71836b74a`) | `2807841934391 / 6946335868782` | `0.40421914336` | `+1.914 × 10⁻⁵` | `3.05×` above Long (`4.05×` over SZ) |
| **Oli Cycle 03 (this manuscript)** | **`11233338447 / 27789284894`** | **`0.40423272818`** | **`+3.273 × 10⁻⁵`** | **`6.02×` above Long (`7.02×` over SZ)** |
| Frankl’s conjecture | `1 / 2` | `0.50000000000` | — | — |

Exact rational differences:
$$
b - b_{\text{Cycle 02}} = \frac{655582113108068000}{48258426606748499694777} \approx 1.358482 \times 10^{-5},
$$
$$
b - b_{\text{Long}} = \frac{1007439112795425400}{36545597491290325792431} \approx 2.756663 \times 10^{-5},
$$
$$
b - b_{\text{SZ}} = \frac{1551023606361}{48249076423995265} \approx 3.214618 \times 10^{-5}.
$$

---

## 2. Worked Example (Concrete Local Calculation)

Fix a public coordinate order and consider a late clock node $R_1$ whose ordinary conditional entropy lies in $[0.6200, 0.6209]$ nats and whose shifted mean uncertainty $b' = \mathbb{E}\min(y, 1-y)$ falls in band 26 (zero-based), i.e. $(0.345, 0.360]$. Because the band lower endpoint satisfies $0.345 \ge 0.28$, the exchange parameter is $\tau = 0$.

1. **Before drawing rows**, the analyst knows the order and both forecast laws, hence the entropy strip and the deterministic band 26. Band 26 selects the local Jensen multiplier $a = 0.315$ (replacing Shao–Zhou’s fixed $0.34$).
2. For each posterior grid node $x_i$, the verifier computes a certified three-piece lower supporting plane for $\Psi_{x_i}$ (Section 4.2) and applies curvature recovery (Section 4.3) using the smaller incident cell weight $w_i = s(1 - x_{i+1}) / (1 - s x_{i+1})$, reducing the entropy charge from $r H_i$ to $r H_i - \min(r, w_i)\max(0, H_i - E_i)$.
3. From the resulting endpoint costs $V(b_j)$ on $\{0.345, 0.360\}$, the verifier sets linear price $W(q) = M_0 + 0.12334596587\,U(q)$ with $M_0 = \max_{t \in \{0.345, 0.360\}} (V(t) - 0.12334596587\,t)$. Since $b' \le \mathbb{E} U(Q)$ by concavity, $K_i \le \mathbb{E} W(Q)$ holds on this band even though a different line is used above $0.360$.
4. For resampling, the marked experiment uses offset 1 of sheet `R3-b10` (valid for arbitrary ten-atom laws at $B = 0.765$, independent of strip or clock node), and the unmarked experiment uses `plain-s09`. Combining their linear bounds on the merged forecast mesh with weights $\gamma/\gamma_m = 0.124/0.13626373627$ and $1 - \gamma/\gamma_m$ (still charged against the $R_1$ clock price!) gives exact rational score at least
   $$
   \frac{80095435106443412830473315577}{10^{33}}.
   $$
5. Subtracting $(r + \alpha(1 - 0.964024)) \cdot 0.6209$ leaves the signed residual $-2642257865756587169526684423 / 10^{33} \approx -2.642 \times 10^{-6}$.
6. Integrating over the clock probabilities ($0.80$ late $R_1$, $0.05$ early $R_2/R_3$, $0.05$ early $R_4/R_5$, $0.10$ early $R_6/R_7$), the positive surplus on $R_2$ ($+7.104 \times 10^{-5}$), $R_3$ ($+8.467 \times 10^{-5}$), $R_4$ ($+9.506 \times 10^{-6}$), and $R_5$ ($+7.985 \times 10^{-6}$) outweighs the negative residuals on $R_1$, $R_6$ ($-1.783 \times 10^{-5}$), and $R_7$ ($-5.270 \times 10^{-6}$), leaving strictly positive net clock margin
   $$
   \text{Clock} \times 20 = \frac{2199208226611811802937096637}{2 \cdot 10^{33}} \approx +1.100 \times 10^{-6} > 0.
   $$

---

## 3. Main Theorem and Global Labelled Reduction

**Claim (for review).** *Let $\mathcal{F}$ be a finite family of distinct sets containing at least one nonempty set and closed under binary union. Then some element belongs to at least a fraction $b = 11233338447 / 27789284894$ of the members of $\mathcal{F}$.*

Retaining one point per distinct nonzero incidence pattern reduces any infinite ground set to a finite one without changing $|\mathcal{F}|$, closure, or $p_*$. If $|\mathcal{F}| = 1$ the single nonempty set has frequency $1$.

Set the exact rational parameters
$$
s = \frac{2979}{5000} = 0.5958,\quad B = \frac{765}{1000},\quad \gamma = \frac{31}{250} = 0.124,\quad \eta = \frac{3}{100},
$$
$$
c = 2s - 1 - 2\eta = \frac{329}{2500} = 0.1316,\quad \rho = \frac{1}{500000},\quad \alpha = \frac{2307}{4000000} = 0.00057675,
$$
$$
K = B + \gamma + \frac{1}{2} = \frac{1389}{1000},\quad r = \rho + (2s - 1)\alpha = 0.0001125053,
$$
$$
\delta = \frac{r}{K + \alpha} = \frac{1125053}{13895767500},\quad \nu = 1 - \frac{1}{2(K + \alpha)} = \frac{3558307}{5558307},\quad b = \frac{1 - s}{1 - \delta} = \frac{11233338447}{27789284894}.
$$

We use Shao–Zhou’s note §§2–9 (referred to as SZ; equation numbers are SZ’s) and Long’s labelled-family reduction (`9eb5195`). For a finite label $E$, let $X$ be conditionally uniform on a nonempty finite union-closed family $\mathcal{F}_E$, and let $(E', Y)$ be an independent copy. Write $L = H(X \mid E)$, $Z = H(X \cup Y \mid E, E')$, and $J = \mathbb{E}\ln|\mathcal{F}_E \vee \mathcal{F}_{E'}|$ (all entropies in nats). Under the pooled frequency cap $\mathbb{P}(X_i = 1) \le 1 - s$ for every coordinate $i$, we establish
$$
(1 + \delta) L \le (1 - \nu) J + \nu Z. \tag{1}
$$

**Equalization (Long §2).** For any coordinate with omission mean $q \ge s$, duplicate the coordinate and independently force the first or second copy present on disjoint events of probability $1 - s/q$ each (valid since $s > 1/2 \implies 2(1 - s/q) \le 1$), enlarging the label $E$ by these choices. Each labelled map is an injective union homomorphism with output omission mean exactly $s$, preserving $L$ and not increasing $J$ or $Z$. Since $1 - \nu > 0$ and $\nu > 0$, it suffices to prove (1) when every coordinate has omission mean exactly $s$.

**Reverse deletion at $0.12$ and $0.5775$.** Delete coordinates recursively whenever conditional entropy given $E$ and all other remaining coordinates is below $0.12$ (forming $I$), then repeat on the remaining coordinates with threshold **`0.5775`** (down from SZ’s $0.58$), forming $M$ and survivors $R$. Read $R$ in order of independent uniform clocks on $[0, 1]$, then $M$ and $I$ in reverse deletion order. Removing conditioning bits only increases conditional entropy, so the ordinary conditional entropies $e_i = \mathbb{E} h(Q_i)$ lie in $[0, 0.12)$ on $I$, $[0.12, 0.5775)$ on $M$, and $[0.5775, h(s)]$ on $R$ (with $h(s) < 0.675$, verified conservatively via `-s*log(s).lo - (1-s)*log(1-s).lo <= 0.675`). The second threshold enters the proof solely through these ranges.

**Labelled SZ inputs and revised pairing weight.** Conditioning every record, mark, shift, and fixed-coordinate section on both labels $(E, E')$ preserves conditional uniformity and union-closure inside each labelled family without requiring equal family sizes, yielding the labelled versions of SZ (2.2) and (3.8):
$$
\sum S_i \le B(Z - L) + \frac{J - L}{2}, \qquad \mathbb{E}_{\text{ord}} \sum_{M, R} (c e_i - K_i) \le Z - L + A.
$$
We lower the pairing weight in SZ §3 from $0.3102026$ to $\lambda = 0.3080826$, keeping $D = 0.1073871$, $k = 5$, knot $1/2$, $\theta = 0.42$, and all suffix parameters, clock shifts, and transfer coefficients unchanged (in particular $0 \le D \le \lambda$, $\lambda + \theta < 1 + c$, $0.05(0.20) + 0.10(0.08) = 0.80(0.0225)$, and $0.05(0.01206) + 0.10(-0.00161) + 0.05(-0.00884) = 0$). Applying SZ (3.4) with weights $\lambda - D \ge 0$ and $\theta$ and restoring $D$ on $M$ pays for SZ (3.7) identically. Neither $\lambda$ nor the $0.5775$ cutoff enters the tail $I$ or the ten-atom inequalities (5.1).

**Singleton dilution (Long).** For a fixed union-closed family $\mathcal{F}$ of size $n > 1$, the cap $p_* \le 1 - s$ would give $J = L$ and $Z \le J$, contradicting (1) since $\delta > 0$. Thus $p_* > 1 - s$. Mixing $\mathcal{F}$ with probability $t = (1 - s)/p_*$ and the singleton $\{\varnothing\}$ with probability $1 - t$ satisfies the pooled frequency cap and gives $L = t \ln n$, $Z \le J = (2t - t^2)\ln n$. Inequality (1) forces $(1 + \delta) t \le 2t - t^2$, hence $t \le 1 - \delta$ and $p_* \ge (1 - s)/(1 - \delta) = b$.

---

## 4. Core Posterior and Forecast Tightening

Write $U(x) = \min(x, 1-x)$, $b' = \mathbb{E} U(y)$ for the shifted predictor $y$, and $e' = \mathbb{E} h(y)$. As in SZ (4.1)–(4.2), for a local Jensen multiplier $a \ge 0$ put
$$
R(b') = 1 + c - \theta - \lambda + e_0 - f - a(s - b'),
$$
where $e_0 = D$ on $R$ and $0$ on $M$. Conditional on the ordinary prefix of one arm, $(v, \beta)$ is independent of $y$ with means $(s, b')$ and $\mathbb{E} h(v) \ge e'$ by SZ (3.3). Multiplying by $a(y - U(y)) \ge 0$ and averaging justifies any choice of $a \ge 0$ determined by the law and node before sampling (we use $a \in \{0.315, 0.445, 0.4\}$ on selected zero-exchange bands, retaining $0.34$ on $R$ and $0.255$ on $M$ elsewhere).

### 4.1 Sharpened Three-Piece Zero-Exchange Supporting Planes
In the zero-exchange region (`lo ≥ 0.28`, where $\tau = 0$), for grid value $x$ and transfer coefficients $\xi, \nu_0$, set $A_x = \theta x + a(x - U(x))$, $g = (\theta - \xi)(1 - x)$, and $F = \nu_0(1 - x)$. For proposed slopes $D_1 \ge 0$ and $L$, we lower-bound
$$
h(xv) - A_x h(v) - g J_2(1 - v, \beta) - F j(v) - D_1 v + L \beta
$$
over $v \in [0, 1]$ and $0 \le \beta \le U(v)$, where $J_2(u, b) = (u+b)h(b/(u+b))$ and $j(v) = J_2(1-v, U(v))$ equals $h(v)$ on $[0, 1/2]$ and $2(1-v)\ln 2$ on $[1/2, 1]$.

- **Case $g = 0$ or $L \le g \ln 2$:** $\beta \mapsto -g J_2(1-v, \beta) + L\beta$ is convex and nonincreasing on $[0, U(v)]$ when $g > 0$, so it is minimized at $\beta = U(v)$ (giving $-g h(v) + L v$ on $[0, 1/2]$ and $(L - 2g\ln 2)(1-v)$ on $[1/2, 1]$). When $g = 0$, $L\beta \ge \min(0, L)\min(v, 1-v)$.
- **Case $g > 0$ and $L > g \ln 2$:** Choose $z \in (0, 1/2]$ satisfying $-g \ln z \le L$. Since $\beta \ge 0$, replacing $L$ by $-g\ln z$ only lowers the objective.
  - For all $v \in [z, 1]$ and $\beta \ge 0$, the exact Gibbs/KL identity gives
    $$
    -g J_2(1-v, \beta) + (-g\ln z)\beta - g(1-v)\ln(1-z) = g(1-v+\beta)\, D_{\mathrm{KL}}\!\left(\left(\frac{1-v}{1-v+\beta}, \frac{\beta}{1-v+\beta}\right) \,\middle\|\, (1-z, z)\right) \ge 0.
    $$
  - For $0 < \beta \le v \le z < 1$, monotonicity $\ln v \le \ln z$ and $\ln u \le u - 1$ give
    $$
    -g J_2(1-v, \beta) + (-g\ln z)\beta \ge -g h(v) + (-g\ln z) v.
    $$
  Both inequalities are formally proved in Lean 4 (`three_piece_plane_thm`).

Using outward log enclosures $L_0 \le -g\ln z$, $k_0 \le g\ln(1-z)$, and $m = k_0 - 2 F \ln 2$, the three pieces $[0, z]$, $[z, 1/2]$, and $[1/2, 1]$ reduce directly to three certified calls to Shao–Zhou’s `verify_mask.minimum` routine.

### 4.2 Curvature Recovery in Posterior Rounding
In the zero-exchange region ($\tau = 0$), every term of $\Psi_y(v, \beta)$ except $h(vy)$ is affine in $y$ on any posterior grid cell $[x_i, x_{i+1}]$ (the upstream grid contains $1/2$, so $U(y)$ has no interior kink). Differentiating twice in $y$:
$$
\frac{\partial_{yy} h(vy)}{h''(y)} = \frac{v(1 - y)}{1 - vy} =: \phi_y(v).
$$
We have $\phi_y(v) - \phi_y(s) - \frac{1-y}{(1-sy)^2}(v - s) = \frac{y(1-y)(v-s)^2}{(1-vy)(1-sy)^2} \ge 0$ (convexity in $v$, formally proved in Lean 4 as `curvature_recovery_thm`) and $\phi_y(s) - \phi_t(s) = \frac{s(1-s)(t-y)}{(1-sy)(1-st)} \ge 0$ for $y \le t$ (monotonicity in $y$). Since $\mathbb{E}[v] = s$, on cell $[x_i, x_{i+1}]$ we have
$$
\mathbb{E}[\phi_y(v)] \ge \phi_{x_{i+1}}(s) = \frac{s(1 - x_{i+1})}{1 - s x_{i+1}} =: w_{\text{cell}}(i),
$$
so $y \mapsto \mathbb{E}[\Psi_y] - w_{\text{cell}}(i) h(y)$ is concave on $[x_i, x_{i+1}]$. Setting $m = \min(r, w_{\text{cell}}(i))$ and rounding $y = (1-\theta)x_i + \theta x_{i+1}$ gives
$$
r h(y) - \mathbb{E}[\Psi_y] \le (1-\theta)\big(r H_i - m(H_i - h(x_i)) - \mathbb{E}[\Psi_{x_i}]\big) + \theta\big(r H_{i+1} - m(H_{i+1} - h(x_{i+1})) - \mathbb{E}[\Psi_{x_{i+1}}]\big),
$$
where $H_i \ge h(x_i)$ is Shao–Zhou’s midpoint tangent majorant. At node $x_i$, the smaller of its two incident cell weights is $w_i = w_{\text{cell}}(i) = s(1-x_{i+1})/(1-s x_{i+1})$ (and $0$ at $x_{n-1} = 1$). Using an upper enclosure $E_i \ge h(x_i)$ gives $r H_i - \min(r, w_{\text{cell}})(H_i - h(x_i)) \le r H_i - \min(r, w_i)\max(0, H_i - E_i)$, conservatively tightening the rounding charge on every incident cell.

### 4.3 Grouped Band Prices and Merged Forecast Meshes
On $R$, two-endpoint band interpolation with checked slope ordering $n_0 \ge n_1$ and exact equalization ($\mathbb{E}[x - s] = 0$, allowing signed $w_0, w_1$) produces an upper bound $V$ on each band. For any contiguous group of bands with slope $L_1 \ge 0$, the verifier sets $M_0 = \max (V(b_j) - L_1 b_j)$ over all endpoints in the group (retaining both sides of jumps), so $K_i \le \mathbb{E}[M_0 + L_1 U(Q) - d G_o(Q)]$ by Jensen (`grouped_price_envelope_thm`). On $M$, band-dependent common-mask prices $W(q) = M_0 + L_1 U(q) - C\psi_t(q)$ (with $10^{-8}$ intercept padding) extend across the simplex split at $t$ as in Cycle 02.

Because SZ’s ten-atom inequality (5.1) depends only on $B = 0.765$ and the chosen template sheet with its offset, sheets can be assigned across strips and clock nodes before sampling and combined with an unmarked `plain-*` sheet on the merged forecast mesh with weights $\gamma/\gamma_m$ and $1 - \gamma/\gamma_m$. Separate concavity on each rectangle (with $1/2 \in X$ and $0 \le a_1 \le b_0$, $a_2 \ge 0$, signed $g$) certifies $S_i + \gamma(c e_i - K_i) \ge z$ from corner minima across all 299 entropy strips and 706 posterior band-groups.

---

## 5. Tail Upgrade, Scalar Floors, and Signed Clock Summation

### 5.1 Exact Concave Tail Endpoint Reserve and Small-End Upgrade
On the tail $I$ ($e \le 0.12$), SZ §9 gives $2se - u = \|\mathbb{E}\phi(Q)\|^2 \le Z_*^2$ and $2se - u \le z_{\text{old}}^2$. For each of Shao–Zhou’s 637 moment bands $[l, h_*]$, let $F(z) = C_0 + C_1 z - 1.515 z^2$ denote the left side of SZ (9.5). The upstream checker returns $\text{gap} = \min(F(l), F(h_*))$. Using the exact identity $F(h_*) - F(l) = (h_* - l)(C_1 - 1.515(h_* + l))$, the verifier recovers both $F(l)$ and $F(h_*)$ exactly and checks
$$
F(l) > \alpha l^2 \quad \text{and} \quad F(h_*) > \alpha h_*^2.
$$
Because $z \mapsto F(z) - \alpha z^2$ has quadratic coefficient $-(1.515 + \alpha) < 0$, endpoint positivity implies $F(z) > \alpha z^2$ on all of $[l, h_*]$ (`tail_endpoint_thm`). Band 535 is limiting at $\min(F(l)/l^2, F(h_*)/h_*^2) \approx 0.00063547 > \alpha = 0.00057675$.

Below $z_0 = 0.0000018$ ($z' = 1.415 z_0$), turning off the report replaces the negative quadratic charge $N_0 = 1.515$ by $N_1 = 1.515 + \alpha$ while keeping the linear coefficient $C_* = 2(1.515)s - B - 1 + \gamma c - \rho - \gamma(0.315 + 100 z'/0.723)/0.69314$. Passing `N + alpha` directly to `verify_duo.small` checks $10^{-6} C_* > N_1 (z')^2$, $C_* > 24 N_1 z'$, $(2.019 A')^2 > N_1 D'$, and $2.019 A' z' / D' \le 0.001$, proving $\sum_I S_i \ge \gamma A + \sum_I [\rho e + \alpha(2se - u)]$ (`tail_endpoint_thm`).

### 5.2 Three Scalar Moment Floors and Signed Clock Summation
By Long’s fixed-entropy comparison ($u \ge s^2 g(2t)$ where $sg(t) = e$ and $g(t) = e^t h(e^{-t})$), exact rational chord bisection certifies three piecewise floors $u \ge \ell e$: $\ell = 0.968$ for $e \le 0.445$, $\ell = 0.9666$ for $e \le 0.48$, and $\ell = 0.964024$ globally. Adding $\alpha(Z - L) \ge \alpha \sum (u - e)$ gives residual at least $z - (r + \alpha(1 - \ell))\min(h_*, 0.675)$ beyond $r e$ on each core strip.

All 80 $M$ strips (146 band-groups) have strictly positive residual (minimum $+5.690 \times 10^{-7}$). On $R$, letting $d_j$ be the signed minimum residual across all strips and band-groups in table $R_j$:

| Table | Strips | Band-groups | Minimum residual $d_j$ | Limiting strip |
| --- | ---: | ---: | ---: | --- |
| $M$ | 80 | 146 | `+5.690 × 10⁻⁷` | `[0.4767, 0.4800]` |
| $R_1$ | 33 | 84 | `−2.642 × 10⁻⁶` | `[0.6200, 0.6209]` |
| $R_2$ | 31 | 73 | `+7.104 × 10⁻⁵` | `[0.6233, 0.6267]` |
| $R_3$ | 31 | 80 | `+8.467 × 10⁻⁵` | `[0.6267, 0.6300]` |
| $R_4$ | 36 | 77 | `+9.506 × 10⁻⁶` | `[0.6650, 0.6700]` |
| $R_5$ | 28 | 60 | `+7.985 × 10⁻⁶` | `[0.6350, 0.6375]` |
| $R_6$ | 32 | 105 | `−1.783 × 10⁻⁵` | `[0.6700, 0.7000]` |
| $R_7$ | 28 | 81 | `−5.270 × 10⁻⁶` | `[0.6375, 0.6400]` |
| **Clock × 20** | **219** | **560** | **`+1.100 × 10⁻⁶`** | `16 d₁ + min(d₂,d₃) + min(d₄,d₅) + 2 min(d₆,d₇)` |

Because $d_j$ bounds absolute residuals (independent of which entropy strip occurs at clock time $T_i$), integrating over the linear clock weights gives expected surplus $\ge (\text{Clock} \times 20)/20 > 0$ for every coordinate in $R$ (`signed_clock_and_transfer_thm`). Cancelling $A$ establishes (1), and singleton dilution gives $p_* \ge b$.

---

## 6. Specific Audit Questions for Specialist Reviewers

We specifically invite independent mathematical scrutiny of the following seven points:
1. **Curvature recovery (`§4.2`):** Verify that on every cell $[x_i, x_{i+1}]$ in the zero-exchange region (`lo ≥ 0.28`), $\Psi_y - w_{\text{cell}}(i) h(y)$ is conditionally concave in $y$ and that taking the smaller incident node weight $w_i = s(1-x_{i+1})/(1-s x_{i+1})$ with $\max(0, H_i - E_i)$ is globally conservative across rounding.
2. **Three-piece zero-exchange planes (`§4.1`):** Verify the log-enclosure signs and branch splits in `verify_new_bound.py:plane()` for both $L \le g\ln 2$ and $L > g\ln 2$.
3. **Lower pairing weight and cutoff (`§3`):** Confirm that changing $\lambda$ from $0.3102026$ to $0.3080826$ and the survivor cutoff from $0.58$ to $0.5775$ leaves SZ §§2–3, SZ (5.1), and the entire tail $I$ (`verify.tail()`) valid without modification.
4. **Tail endpoint recovery and small-end charge (`§5.1`):** Confirm that `duoblock` and `block` in `verify_duo.py` share exact quadratic term $-1.515 z^2$, and that placing $\alpha$ solely into the negative quadratic charge $N_1 = 1.515 + \alpha$ in `verify_duo.small` preserves SZ §9.2.
5. **Signed mean multipliers and grouped direct envelopes (`§4.3`):** Confirm that exact equalization $\mathbb{E}[Q_i] = s$ justifies signed $w_j$ on each posterior band and that band-dependent sheet/offset/price selection precedes sampling.
6. **Cross-strip / cross-node template reuse (`§4.3`):** Confirm that reusing a sheet (e.g., `R3-b10` on `R1`) requires no inter-sheet ten-atom comparisons because the mark kernel at each coordinate uses a single sheet and (5.1) is independent of strip and clock node.
7. **Signed clock summation (`§5.2`):** Confirm that negative residuals on $R_1, R_6, R_7$ are validly offset by $R_2, R_3, R_4, R_5$ in expectation over the independent clock $T_i$, without assuming independence between entropy and clock time.

---

## 7. Reproducibility and Verification Provenance

- **Pinned upstream archive:** `Puniru01/frankl-4042` `certificate.zip` at commit `89ce975f63f5c2d6680535bca9ca1281b4c7088a` (SHA-256 `d63b7a6ecab39c20d0a2e7b691bac3b1b0ffc04c6edf47bb51590fe44dc2116c`).
- **Standalone exact rational verifier:** `work/verify_new_bound.py` (SHA-256 `9b86eb4f94f1cb28de2f9844e8c03117b36edb4495cd44cde7d58e058a95f88a`).
  - Run `python3 -IBS work/verify_new_bound.py /path/to/certificate.zip --target 11233338447/27789284894 --atoms`
  - Expected final line: `PASS 11233338447/27789284894` (with `46,841,663` template pairs across 46 groups, 637 tail bands, 130,789 moment intervals, 299 entropy strips, 706 band-groups).
  - Negative control (`+10⁻⁷`, `--target 56166706129642447/138946424470000000`): raises `ArithmeticError: target too high`.
- **Lean 4.36.0 supporting lemmas:** `results/lean_frankl_cycle03_20261216/` (`Scope.lean` SHA-256 `3310a65ca192ab9373b02be8554265c8bc43754c5faf0dee0b9228e41b7a5431`, isolated `leanchecker -v` replay `REPLAY_OK 4.36.0`, axioms `[propext, Classical.choice, Quot.sound]`).

---

## References

1. Weizhi Shao and Yuxuan Zhou, *A Lower Bound Exceeding 0.4042 for Frankl’s Union-Closed Sets Conjecture*, `aixiv:2612.04396v1`, December 2026. Repository: `Puniru01/frankl-4042` (`89ce975f63f5c2d6680535bca9ca1281b4c7088a`).
2. Christopher D. Long, *Core-Margin Refinement for Frankl’s Union-Closed Sets Conjecture*, December 14, 2026. Repository: `long-mathematics/frankl-union-closed-sets` (`9eb5195cd341180536a2ba105bbda3c017ed8bed`).
3. Oli Research, *A frequency bound above 0.40421914 for union-closed families (Cycle 02 draft)*, December 16, 2026 (`Oli-Research` commit `1b3a30a`).
