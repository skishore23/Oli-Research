# A proposed frequency bound for union-closed families

[Summary and status](README.md) · [Numerical and Lean checks](REPRODUCE.md)

This draft uses [Shao and Zhou, §§2–9](https://aixiv.online/html/2612.04396v1) (SZ) and [Long’s labelled reduction](https://github.com/long-mathematics/frankl-union-closed-sets/blob/9eb5195cd341180536a2ba105bbda3c017ed8bed/research/frequency/core-margin/README.md). Equation references such as (3.3) refer to SZ. Write $h$ for binary entropy in nats. A strip is an interval of ordinary conditional entropy. A band is an interval for a statistic of the shifted predictor.

Long's smallest middle rate comes from the entropy interval [.575,.5775].
The new calculation replaces the two last middle strips by one estimate on
[.575,.58]. This and the clock calculation below give a proposed universal
bound above .40421914. This is a computer-assisted argument for review.

## Worked example

Fix a public order and a coordinate with ordinary entropy .576. The analyst
knows its forecast law and the shifted forecast law before generating marks.
Long uses the mixed score floor on the first of the two strips, about
.000020664 per nat. Here the analyst selects offset 2 (zero based) from
M-b042, even though it was originally priced for [.5725,.575]. Its ten-atom
inequality concerns arbitrary current-symbol distributions, independent of
the strip. For the unmarked experiment use plain-s07. Each pair of histories
supplies the same two ordinary forecast arguments to the two *expected*
lower bounds. They need not be coupled as realized returns.

Use the .67 common-mask kink and select a price by the band of the shifted
mean uncertainty. On the common refinement of the two forecast grids we
recheck the entropy multipliers on [.575,.58]. The worst of 30 prices
(band 23, counting from zero) gives absolute score at least
$49188592918375463385459539219 / 10^{33}$. Even after division by .58
this exceeds .0000848. The required rate before union credit is only
.000077776208296. Reusing the old strip's entropy multipliers without
rechecking them would not justify this move.

## Claim and inputs

For any finite family of distinct sets closed under binary union, with
nonempty union, the maximum fraction of rows containing a point satisfies

$$
p_*\ge b=2807841934391/6946335868782.
$$

For an infinite ground retain one point per nonzero incidence pattern.
This preserves the rows, unions and maximum frequency. The exact gains over
Long (9eb5195) and Shao–Zhou (89ce975, SZ) respectively are

$$
b-2126275533073/5260386890946 =
42575101693947891400/3045034512020735566653981,
$$

$$
b-2807169/6944990 = 223860373313233/12060558286333075545.
$$

We use SZ's note §§2–9 through its local analytic comparisons, and Long's
labelled reduction and moment transfer. Terminating decimals are rational.

For a finite label E let X be conditionally uniform on a nonempty finite
union-closed family $F_E$. Let $(E',Y)$ be an independent copy. Set
$L=H(X|E)$, $Z=H(X\cup Y|E,E')$ and
$J=\mathbb E\ln|F_E\vee F_{E'}|$, where the product consists of all
cross-unions. Put $s=.5958$, $B=.765$, $\gamma=.124$, $c=.1316$,
$K=B+\gamma+1/2$, $\rho=.000002$ and

$$
\alpha=.000332971,\quad r=\rho+(2s-1)\alpha=.0000657972436,
\quad \delta=r/(K+\alpha),\quad \nu=1-1/(2(K+\alpha)).
$$

Our intermediate claim, when every pooled point frequency is at most $1-s$, is

$$
(1+\delta)L\le (1-\nu)J+\nu Z.\tag{1}
$$

## Reduction to local scores

Equalize as in Long §2. For omission mean $q\ge s$ duplicate the bit,
forcing either copy present with probability $1-s/q$ each on disjoint
events, otherwise neither. These probabilities sum to at most one.
Make these independent mask choices part of E. Each labelled map is an
injective union homomorphism and each output omission mean is s. The two
masks determine the encoded union from the original union, so L is unchanged
and J,Z cannot increase. Both coefficients in (1) are positive.

Use SZ's reverse deletion at .12 then .58, with independent clocks for
the remaining R. In reading order R,M,I let Q be the omission forecast
given label and past, $e=\mathbb E h(Q)$, $u=\mathbb E h(QQ')$ with an
independent copy. For every public order $\sum e=L$, $\sum u\le Z$
by conditioning on both pasts. Write S for the mixed score, A for the
aggregate shift correction and $K_i$ for the final local clock cost of §3.
The inputs to our summation are (2.2) and the inequality preceding (3.8),

$$
\sum S_i\le B(Z-L)+(J-L)/2,\qquad
\mathbb E_o\sum_{R,M}(ce_i-K_i)\le Z-L+A.
$$

For clarity on the label extension, posterior draws condition on both
labels in each record. A returned pair has its original conditional
marginal. Two same-arm unions have mean log support at most L each,
the two opposite-arm choices at most J each. The entropy calculation
for the marks and the cross-entropy cancellations condition on the same
labels. Every shift acts in one uniform family. Its given shifted-tail
sections and subsequent fixed-coordinate sections are uniform and
union-closed. The independence in (3.3) is between independent labelled
inputs before resampling, and the exchange in (3.6) swaps labels too.
For (6.1) the current bit given prefix and future shifted bits within
a label has one possibility or two equiprobable possibilities by the
shift bijection. Both histories are independent before observing the
union and the returns are independent conditional on the record. Thus
the SZ identities require no common size of labelled families.

## New core comparisons

We certify lower bounds z on $S_i+\gamma(ce_i-K_i)$.

### A price for each posterior band

On M retain the posterior band of $b'=\mathbb E\min(x,1-x)$,
where x conditions also on the shifted tail. This is a deterministic
statistic for the order. In the common-mask proof of §4 the price may
depend on this band. No later step averages prices across bands. With
$u_0(q)=\min(q,1-q)$ use $W(q)=M_0+D u_0(q)-C\psi_t(q)$ with
$D,C\ge0$ and $\psi_t=\max(0,\min((q-.5)/(t-.5),(1-q)/(1-t)))$.
For each endpoint $b$ and each posterior grid-law vertex with mean $q$,
the test in `mask_prices` is

$$
k+ds-a b-\lambda T(b)-r(b)\mathbb E\bar h+W(q)
\ge n_b(\mathbb E u_0-b)+w_b(q-s).
$$

Here the plane is $k+dv-a\beta$ in the notation of §4, with origin
translated for singleton planes. For a crossing pair use either the
weighted singleton planes for both endpoints or one separately checked
pair plane for both. On either side of t the vertices are singletons
and two-point laws straddling t at mean t by the simplex constraints.
Interpolate at the true b' first. The n term after averaging has remainder
$\omega(1-\omega)(b_1-b_0)(n_0-n_1)\ge0$. The w term vanishes
because the ordinary omission mean equals s, allowing signed w.
Specifically, before averaging over ordinary prefixes, (3.3) allows
replacement of each plane by the expected actual integrand for the same
conditional law of $(v,\beta)$. The resulting difference is concave
in the grid law on each side of t since W is concave on [0,t] and
affine on [t,1]. Thus it holds on the simplex pieces and averaging gives
$K_i\le\mathbb E W(Q)$. Endpoint entropy tangents have the required
nonnegative multiplier. The checker rounds the price intercept up by
$10^{-8}$ and rechecks every inequality.

### Selecting a line for the late clock

For the changed late R1 strips, the direct check gives
$K_i\le V(b')\le\max_j(m_j+a_j b')$ in actual units. Here d in
(4.6) is zero. Select a maximizing line before observing histories.
As $a_j\ge0$ and $b'\le\mathbb E u_0(Q)$ by concavity, use just
$W(q)=m_j+a_j u_0(q)$ and verify both possibilities. This avoids a
pointwise maximum inside the expectation. The clock cost remains R1
even when a resampling template comes from R2.

### Reusing the template inequality

The charged linear term from (5.1) is valid for any pair of its
templates and any ten-atom law. Changing the selection by order, node
and forecast law is legal before drawing the rows. The mark kernel
still uses a single sheet at the coordinate. The f product has
nonnegative expectation by conditional independence of returns.
Averaging out the other return leaves the product-symbol law
$P(x,y)$ for independent ordinary forecasts. Thus the marked and
unmarked linear bounds can be combined as functions of the same x,y
with weights $\gamma/\gamma_m,1-\gamma/\gamma_m$. For a constant
mark use the one bound for both records. No offset is extrapolated
in the ten-atom test. Only its linear bound is used on a new strip.

### A common prediction grid

On the merged mesh let F be the resulting weighted bilinear plane
including offsets. For $[l,h_*]$ use linearly interpolated g,P_1,P_2
with $0\le P_1\le b_0=3B-1+\gamma c$, $P_2\ge0$. Put

$$
D(x,y)=g(x)(y-s)+P_1(x)(h(y)-l)+P_2(x)(h_*-h(y)).
$$

Independence and the strip bounds give $\mathbb E D\ge0$ even for
signed g. Check the corner minimum of

$$
F(x,y)+\tfrac12\sum_{(v,w)=(x,y),(y,x)}
[b_0 h(w)-\gamma W(w)-D(v,w)].
$$

In each variable the entropy coefficient is nonnegative, W is convex
on each half, and other terms are affine. Separate concavity extends
the lower bound throughout each rectangle. At boundaries the verifier
takes the minimum over every incident plane, even allowing different
choices in the two records. Diagonal symmetry is checked. Floors on
entropy, plane values and coefficients of nonnegative entropy, and
ceilings on charges are conservative. All other strips use SZ §5.

## Tail and global accounting

Long's fixed-entropy lemma gives $u\ge s^2g(2t)$ for
$g(t)=e^th(e^{-t})$, $sg(t)=e$. Indeed tilt by Q/s and set
$T=-\ln Q$. Then $\mathbb E_*g(T)=e/s$ and
$u=s^2\mathbb E_*g(T+T')$. Apply Jensen successively since
$g(g^{-1}(x)+a)$ is convex by log convexity of
$g'(t)=\sum_{j\ge0}e^{-jt}/(j+1)$, extending at zero continuously.
Jensen on h gives $1-e^{-t}\le1-s$. The scalar routine proves
$u\ge\lambda e$ with .964024 everywhere and .967 up to entropy .395
(cutoff .23). On an x interval [a,b] in $x=1-e^{-t}$ use concavity
of g and $-g''\le1/a$ to charge chord error
$\lambda(b-a)^2/(8a(1-b)^2)$. Up to $x_0=1/4096$ use
$g(2t)\ge2x(1-\ln(2x))$ and $g(t)\le x(1-\ln x)/(1-x)$
by the entropy formula and monotonicity of
$(1+y)\ln(1+y)-y\ln y$ at $y=e^{2t}-1\ge2x$ for the first bound.

On I, (9.1) gives $2se-u\le Z_*^2$. Equalization gives omission mean $s$ on every coordinate, so no thinning occurs.
For each of 637 bands the minimum endpoint margin in (9.5) exceeds
$\alpha$ times the squared upper endpoint. This survives (9.4)
by averaging, the nonpositive entropy coefficient evaluated at .12,
concavity in the moment, and counting the signed offset once.
Below .0000018 repeat §9.2 with reserve .000084. For
$z'=1.415(.0000018)$ and $N=1.515$ the coefficient
$C=2Ns-B-1+\gamma c-.000084-\gamma(.315+100z'/.723)/.69314$
uses $b'_{ordinary}\le z'/.723$ and $2\ln2\,b'_{ordinary}\le e$.
The small checks give $10^{-6}C>N(z')^2$, $C>24Nz'$ and the unchanged
tilt comparisons. The reserve exceeds $\rho+\alpha(2s-.964024)$.
Zero entropy needs no gain. Thus by affinity in report probability and
the (6.1) telescope the tail pays $\gamma A$ plus the sum of
$\rho e+\alpha(2se-u)$.

Add $\alpha(Z-L)\ge\alpha\sum(u-e)$ on the lower-bound side.
The tail now pays r per nat. Each core strip has residual at least
$z-[r+\alpha(1-\lambda)]h_*$. All M residuals are positive.
For R let $d_j$ be the minimum absolute-score residual (signed) in Rj.
Integration of the triangular interpolation weights on the first fifth
of the clock gives probabilities .05,.10,.05, leaving .80 late. Hence
the expected residual per coordinate is at least
$[16d_1+\min(d_2,d_3)+2\min(d_6,d_7)+\min(d_4,d_5)]/20>0$.
This permits negative R6 residuals without assuming entropy independent
of the clock. The checker verifies this sum exactly.

Cancel A to get $rL\le(B+\gamma+\alpha)(Z-L)+(J-L)/2$, proving (1).
For a fixed family of size n greater than one, $J=L$ contradicts (1)
if the cap holds. Otherwise mix with the empty singleton, using the
family with probability $t=(1-s)/p_*$. Now $L=t\ln n$ and
$Z\le J=(2t-t^2)\ln n$, so $1-t\ge\delta$, as claimed.
A single nonempty row has frequency one.

## Scope of the calculation

The estimate for the middle and late strips uses the same ten-atom template inequalities as SZ. The [checker](checks/verify_new_bound.py) reuses their tables and recomputes the entropy multipliers on each selected interval. The [separate mesh calculation](checks/mesh_audit.py) checks the common-grid corner estimates directly from the original sheets. The [price check](checks/price_audit.py) tests the endpoints of the posterior bands, and the [tail check](checks/tail_audit.py) checks the extra reserve. These computations share upstream inputs.

At zero entropy the extra moment charge is zero. Excluding a family consisting only of the empty set is essential because no point can witness a positive frequency in that family. The argument makes no claim of optimality.
