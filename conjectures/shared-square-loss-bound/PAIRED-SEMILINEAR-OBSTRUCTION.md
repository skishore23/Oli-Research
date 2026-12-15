# One shared table with noncommuting multipliers

*Paper construction attempt and obstruction · cycle 04*

## A transmission at \(q=4096\)

Work in \(F=\mathbb F_{16}\) with \(\lambda^4=\lambda+1\), and in \(K=F[\eta]\) with \(\eta^3=\lambda\). Put \(\zeta=\lambda^5,\ c=\lambda^3(1+\eta)\). For rows \(0,1\) the common rule below specializes to \(f(0,y)=c y^{16}\) and \(f(1,y)=c(y+c)^{16}\). Take \((x,z,y,w)=(0,1,0,\eta)\). Each sender sees only its own two labels.

| Position | Local labels | Report |
|---|---|---|
| Top left | \((0,0)\) | \(0\) |
| Top right | \((0,\eta)\) | \(c\zeta\eta\) |
| Bottom left | \((1,0)\) | \(c^{17}\) |
| Bottom right | \((1,\eta)\) | \(c\zeta\eta+c^{17}\) |

The receiver sees just the four ordered reports. In both columns the lower symbol differs from the upper by \(c^{17}\). Swapping the two row labels and adding \(c\) to both native columns gives the same reports. The intended saving comes from keeping that two-way ambiguity while distinguishing the increment from the increments of other row pairs.

Here are the field details. The polynomial \(X^4+X+1\) has no binary root and is not divisible by \(X^2+X+1\). Its root \(\lambda\) has order 15 since neither \(\lambda^3\) nor \(\lambda^5=\lambda^2+\lambda\) is one. Thus \(\lambda\) is a noncube, the cubic extension exists, \(\zeta\) has order three and \(\eta^{16}=\zeta\eta\). The relative trace of \(c\) is \(\lambda^3\), whose binary trace is \(\lambda^3+\lambda^6+\lambda^{12}+\lambda^9=1\). The norm of \(c\) is \(\lambda^9(1+\lambda)=\lambda^{13}\), so \(c^{(4096-1)/3}=(\lambda^{13})^5=\zeta\). In particular \(c^{17}\ne1\). The displayed word uses a translation missing from the ordinary trace-shift benchmark.

## Motivation and first failure test

In trace shift the \(q\) ordered row pairs \(x,x+1\) all induce the same translation. An increment chosen separately for each pair of reports need not come from a single assignment of cells. The local comparisons reviewed in cycle 03 did not resolve that problem. I want to build consistency into the assignment and separate those increments by multiplying an input displacement by its own row multiplier. The source of flexibility is the regular nonscalar group left open in the coordinator's three-dimensional reduction after 211 and the small-group restriction of 76. I let the odd extension degree grow so that the fraction of ordinary scalar multipliers goes to zero.

The hypothesis is that the twisted products can give \(q/2\) different nonzero translations while retaining all but fewer than \((1/2-\epsilon)q\) of the other relative maps, for fixed \(\epsilon>0\) along an infinite subsequence. The first test is whether the **same rows in the inverse direction** already force too many missing intercepts. If at least \(q/2-o(q)\) nontranslation maps are lost, the translation budget cannot buy a fixed saving. I will count the affected four-symbol words, including the benchmark's previously unique outputs and the equal-column part. This test allows a negative result even though the increments alone separate perfectly.

## The proposed rule

For every integer \(k\ge2\) put
\[
 n=2^k-1,\qquad s=2^{2k}=(n+1)^2,\qquad q=s^n,\qquad
 F=\mathbb F_s,\quad K=\mathbb F_q,\quad \sigma(u)=u^s .
\]
Choose \(\zeta\in F^*\) of order \(n\), possible since \(n\mid s-1\), and define \(j(a)\) modulo \(n\) by \(a^{(q-1)/n}=\zeta^{j(a)}\) for \(a\ne0\). Each value of \(j\) occurs \((q-1)/n\) times by cyclicity of \(K^*\). Define the binary-linear permutation \(A_a(y)=a\,\sigma^{j(a)}(y)\). Write \(\operatorname{Tr}\) for the absolute binary trace on \(K\), and choose any \(c\in K\) of trace one. Such a choice exists because the trace polynomial is nonzero of degree \(q/2<q\) and takes values in \(\mathbb F_2\). For all \(x,y\in K\), use the single rule
\[
 \boxed{\quad a(x)=x^2+x+c,\qquad
         f(x,y)=A_{a(x)}\big(y+a(x)x\big).\quad}                 \tag{1}
\]
Inside the parentheses the product is ordinary field multiplication. Every \(a(x)\) has trace one and is nonzero. At \(k=2\) with the choices above, \(j(c)=1\), as used in the transmission.

Each slope label \(a\) of trace one has the two row labels \(x,x+1\). They are paired by an input translation of size \(a\). The output shift is the twisted square \(A_a(a)\). The same \(A_a\) and the same offset apply at every column in that row, including any column used again by another sender. There is no choice to make after seeing the other labels. The receiver may know the table and field conventions but receives no extra symbol or branch index.

## Counting relative maps on the four original symbols

The exponent function \(j\) is additive on products. Since \(s\equiv1\pmod n\), \(j(\sigma^r a)=j(a)\). Therefore
\[
 A_t A_a=A_{\,t\sigma^{j(t)}a}=A_{A_t(a)} .
\]
The \(q-1\) different maps form a group, with \(A_1\) the identity. For every pair \(B,D\ne0\) there is exactly one \(t\) with \(A_t B=D\). Indeed \(j(t)\) must be \(r=j(D)-j(B)\), and \(t=D/\sigma^r(B)\) works. In particular \(A_t-A_v\) is invertible if \(t\ne v\).

Write \(g_x(y)=f(x,y)=A_{a(x)}y+b_x\) with \(b_x=A_{a(x)}(a(x)x)\). Let \(\mathcal H=\{a:\operatorname{Tr}a=1\}\). The map \(x\mapsto x^2+x\) has kernel \(\{0,1\}\) and image the trace-zero space by dimension, so exactly two rows use each \(a\in\mathcal H\). For every ordered pair of rows,
\[
 g_z g_x^{-1}(u)=A_t u+e,\qquad
 a(z)=A_t(a(x)),\qquad e=b_z+A_t b_x.                       \tag{2}
\]
Let \(M_t(e)\) count the ordered row pairs in (2), \(P_t=\{e:M_t(e)>0\}\), and write
\[
 h_t=q-|P_t|\quad(t\in K^*\setminus\{1\}),\qquad
 h=\sum_{t\in K^*\setminus\{1\}}h_t .
\]

For \(t\ne1\), the equations on the source parameter are
\[
 \operatorname{Tr}a=1,\qquad
 \operatorname{Tr}(A_t a)=\operatorname{Tr}(\sigma^{-j(t)}(t)\,a)=1.
\]
These two binary linear forms are independent by the nondegenerate trace pairing and \(t\ne0,1\). Thus exactly \(q/4\) parameters are available, each giving four row pairs, all with different row labels within the pair. In particular
\[
 \sum_e M_t(e)=q,\qquad
 \sum_e (M_t(e)-1)_+=h_t,\qquad \sum_e |M_t(e)-1|=2h_t.      \tag{3}
\]

For \(t=1\) there are \(q\) equal-row pairs, all with \(e=0\). The two different rows of each parameter \(a\) yield the same translation in both orders, with displacement
\[
 d_a=A_a(a)=a\,\sigma^{j(a)}a .
\]
This map is injective on \(K^*\). Indeed \(j(d_a)=2j(a)\) determines \(j(a)\) because \(n\) is odd. For that fixed value \(r\), an equality of twisted squares would give a ratio \(v\) with \(\sigma^r v=v^{-1}\). Then \(\sigma^{2r}v=v\). Since \(\sigma^r\) has odd order, it too fixes \(v\), giving \(v^2=1\) and \(v=1\). Thus
\[
 P_1=\{0\}\cup\mathcal D,\qquad \mathcal D=\{d_a:a\in\mathcal H\},
 \qquad |\mathcal D|=q/2,\quad 1\notin\mathcal D .
\]
The last assertion uses \(d_1=1\) and \(\operatorname{Tr}1=0\) in binary dimension \(2kn\). Each nonzero shift in \(\mathcal D\) has exactly two presentations by ordered row pairs. This proves that the worked transmission has exactly the two stated inputs.

### Why the multiplication changes the problem

Choose \(v\in\ker j\) outside \(F\), possible since \((q-1)/n>s-1\), and \(u\) with \(j(u)=1\). Then \(A_u A_v=A_{u v^s}\ne A_{vu}=A_v A_u\). Every \(A_t\) occurs as a linear part in (2) by (3) and the identity pairs. The group generated by the relatives also contains all translations. It contains the shifts by \(\mathcal D\), and \(q/2\) distinct nonzero binary vectors cannot lie in a proper subspace of \(K\). Hence the generated group is the full group of maps \(u\mapsto A_t u+e\), of order \(q(q-1)\).

A common input-column relabeling cancels in the relatives, a row relabeling permutes them, and an output relabeling conjugates them. The ordinary scalar affine group has the same order, but its quotient by the translations is abelian. In both groups the translations form the unique Sylow 2-subgroup, by normality and the odd quotient order. The two groups therefore cannot be isomorphic. This rules out reduction by relabeling to scalar affine rows. Transposing cannot turn the table into permutation rows either, because two rows with different linear parts agree at exactly one column by invertibility of their difference. At least one column has a repeated symbol.

In the displayed coordinates the difference from trace shift is extensive. With the same \(a(x)\) and output \(a(x)y+x\) in the benchmark, rows with \(j(a)=0\) number at most \(2(q-1)/n\). On every other row, agreement requires \(y^{s^{j(a)}}+y\) to equal a fixed constant. Its kernel has size \(s^{\gcd(j(a),n)}\le q^{1/3}\), since \(n\) is odd. The tables agree on only \(o(q^2)\) cells along these orders. The earlier restriction to regular linear groups is respected. The calculation below tests this particular choice of displacements inside such a group.

### Decoder, repeated labels and exact damage

Let the receiver read \((u,v,p,r)\), and set \(B=v+u,\ D=r+p\). If exactly one of \(B,D\) vanishes, no presentation is possible because every row in (1) is a permutation. When both are nonzero, \(A_t B=D\) specifies \(t\) uniquely and \(e=p+A_tu\). Existence is exactly \(e\in P_t\). For **each** row pair in (2) with these data, recover
\[
 y=A_{a(x)}^{-1}u+a(x)x,\qquad w=A_{a(x)}^{-1}v+a(x)x.
\]
They are distinct. Equation (2) verifies both lower reports. Thus each represented map supplies a disjoint block of \(N=q(q-1)\) literal words, one for each ordered unequal \(u,v\), with exactly \(M_t(e)\) preimages per word. The block \(t=1,e=0\) is precisely the equal-row case for such columns.

For \(B=D=0\) the input columns agree. Given \(u\), a bottom letter \(p\) is available exactly when
\[
 p\in \Lambda(u)=\bigcup_{t\in K^*}\big(A_t u+P_t\big).
\]
Choose any realizing \(t,e,x,z\) and put \(y=w=A_{a(x)}^{-1}u+a(x)x\). This includes simultaneous equality of the rows and columns. Count these words once by setting
\[
 h_0=\sum_{u\in K}\big(q-|\Lambda(u)|\big).
\]
Here \(h_0\) denotes missing equal-column words, separately from the \(h_t\) at nonidentity linear parts. Always \(0\le h_0\le q^2\). If \(h<q-2\), some nonidentity \(t\) has \(P_t=K\), and then \(h_0=0\).

For the trace-shift table with the same \(c\), every word with \(B,D\ne0,\ D\ne B\) occurs exactly once. Indeed the scalar relative slope \(m=D/B\) and intercept \(e'=p+mu\) give \((m^2-m)x^2=(m-1)c-((e')^2-e')\), with unique \(x\) and \(z=mx+e'\). For \(D=B\ne0\) the only shifts are 0 and 1. All equal-column words occur using native column zero. These give the following complete comparison, even though the multiplier determined by the two differences has changed.

| Literal class | New words absent in trace shift | Trace-shift words now missing |
|---|---:|---:|
| \(B,D\ne0,\ D\ne B\) | 0 | \(hN\), all formerly unique |
| \(D=B\ne0,\ p=u\) | 0 | 0 |
| \(D=B\ne0,\ p\ne u\) | \((q/2)N\) from \(\mathcal D\) | \(N\) from shift 1 |
| \(B=D=0\) | 0 | \(h_0\) |
| Exactly one zero difference | 0 | 0 |

In the first row the lost words are exactly \((u,v,A_tu+e,A_tv+e)\) with \(u\ne v,\ t\ne1,\ e\notin P_t\). Thus a lost intercept is charged once for every top pair. In particular no conversion from a second moment to a loss count is needed. The full image, the excess on \(x\ne z,\ y\ne w\), and the full deficit are
\[
 \begin{aligned}
 |\operatorname{im}T_f|
   &=q^2-h_0+N\big(1+q/2+q(q-2)-h\big),\\
 E&=N(q/2+h),\\
 \Delta_f&=3q^3-5q^2+2q+N(1+h-q/2)+h_0.
 \end{aligned}                                                    \tag{4}
\]
Indeed the interior has \(N^2\) inputs and contributes exactly the listed nonidentity blocks. The first test therefore has to control \(h\) at linear scale.


## First decisive test · the inverse shifts force missing words

The inverse displacement of the two rows at \(a\) is \(a\) itself. These displacements all have trace one. Thus one input character cancels across every sibling pair. On the output side I will show that **no** nonzero character has a negative bias of fixed size on the \(d_a\) as \(k\) grows. This discrepancy forces
\[
 \boxed{\qquad h\ \ge\ \frac q2-\frac qn-\frac{2(n-1)q}{s}.\qquad}       \tag{5}
\]
The signed action used here is the character representation from the earlier affine review. I give the action and its error estimate directly because the multipliers in (1) do not commute and \(h=o(q)\) is not assumed.

### The singular matrix

For \(u\in K^*\) use \(\chi_u(y)=(-1)^{\operatorname{Tr}(uy)}\). For an affine binary permutation \(g(y)=Ay+b\), define the real signed permutation matrix \(R(g)\) on these nonconstant characters by its action on row vectors
\[
 \mathbf e_u^t R(g)=\chi_u(b)\mathbf e_{A^*u}^t,\qquad
 \operatorname{Tr}((A^*u)y)=\operatorname{Tr}(uAy).
\]
Thus the row lists coefficients of \(\chi_u\circ g\). Substituting a second map gives \(R(g)R(g')=R(g\circ g')\), and \(R(g)^t=R(g^{-1})\). In particular \(R(y\mapsto y+a)\) is diagonal with entries \(\chi_u(a)\).

Let \(W=\sum_x R(g_x)\). For siblings \(g_{x+1}(y)=g_x(y+a)\), so their two matrices add to \(R(g_x)(\mathrm{Id}+R(y\mapsto y+a))\). Its **column** at the field element \(1\) vanishes since \(\chi_1(a)=-1\). Thus \(W\) is square and singular, and \(G=WW^t\) is singular too.

The expansion of \(G\) sums exactly the actions of the relatives (2), with multiplicities. For fixed \(u\ne0\), the \(A_t^*u\) are all distinct, since \(A_t-A_v\) and therefore its adjoint are invertible for \(t\ne v\). Only \(t=1\) contributes to the diagonal. For \(t\ne1\) the complete intercept list has zero character sum, so (3) gives
\[
 \begin{aligned}
 G_{uu}&=q+2\sum_{a\in\mathcal H}\chi_u(d_a),\\
 |G_{u,A_t^*u}|&=\left|\sum_{e\in K}(M_t(e)-1)\chi_u(e)\right|
                   \le 2h_t,\qquad \sum_{v\ne u}|G_{uv}|\le2h .
 \end{aligned}                                                     \tag{6}
\]
Choose a nonzero vector in the kernel of \(G\) and a coordinate \(u\) of largest absolute value. Its row equation gives \(G_{uu}\le2h\), since \(G\) has nonnegative diagonal. This step charges the **absolute deviation of each intercept list**. A large multiplicity uses one unit for each copy beyond the first, irrespective of its number of ordered comparisons.

### The direct signs

Write \(\tau:K\to F\) and \(\operatorname{tr}:F\to\mathbb F_2\) for the two field traces, so \(\operatorname{Tr}=\operatorname{tr}\circ\tau\). Fix \(u\ne0\). The sector \(j(a)=0\) contributes at least \(-(q-1)/n\) to the sum in (6), by its cardinality.

For a sector \(j(a)=r\), \(1\le r<n\), partition its elements into the nonzero parts of one-dimensional \(F\)-subspaces. This is valid because \(F^*\subset\ker j\). Indeed \(1+s+\cdots+s^{n-1}\) is divisible by \(n\), so \((q-1)/n\) is divisible by \(s-1\). On such a line with representative \(v\), write \(a=t v\) for \(t\in F\). The condition for membership in \(\mathcal H\) and the sign on it are
\[
 \operatorname{tr}(t\,\tau(v))=1,\qquad
 \chi_u(d_{tv})=(-1)^{\operatorname{tr}(t^2\,\tau(u v\,\sigma^r v))}
               =(-1)^{\operatorname{tr}(t\,\sqrt{\tau(u v\,\sigma^r v)})}.
\]
The last equality uses invariance of the binary trace under squaring. When \(\tau(v)=0\) the line contributes nothing. Otherwise the trace-one condition cuts out an affine binary hyperplane excluding zero. A sign from a linear form sums to zero there unless the form is zero or is the defining form, by pairing points along a direction on which the sign changes. A zero form gives only positive signs. Thus the **only negative line sums** arise when
\[
 Q_{u,r}(v)=\tau(u v\,\sigma^r v)+\tau(v)^2=0 .                       \tag{7}
\]

This is a homogeneous quadratic polynomial in \(n\) coordinates over \(F\), since \(\sigma^r\) is \(F\)-linear. It is nonzero. In fact its polarization at \(v,w\) is
\[
 Q_{u,r}(v+w)+Q_{u,r}(v)+Q_{u,r}(w)
  =\tau\big((u\,\sigma^r v+\sigma^{-r}(u v))w\big).
\]
If this vanished identically, the trace pairing would give \(u\,\sigma^r v=\sigma^{-r}(uv)\) for every \(v\). The pairing is nondegenerate already because \(\tau(1)=1\) for odd \(n\). Taking \(v=1\) gives \(u=\sigma^{-r}u\), and canceling this nonzero coefficient gives \(\sigma^r=\sigma^{-r}\). That would require \(n\mid 2r\), impossible for odd \(n\) and \(0<r<n\). This also covers exponents with a nontrivial common divisor with \(n\).

A nonzero polynomial of total degree two on \(F^n\) has at most \(2s^{n-1}\) zeros. For the elementary degree bound, write a degree-\(d\) polynomial in its last variable with leading power \(l\). By induction on dimension the leading coefficient vanishes on at most \((d-l)s^{n-2}\) points of the other coordinates. Allow all \(s\) last coordinates there and at most \(l\) elsewhere, starting with the univariate root bound. This gives at most \(d s^{n-1}\) zeros.

Every contributing negative line in (7) consists entirely of zeros, by homogeneity. Its absolute contribution is at most the number of its nonzero vectors. Counting those vectors over the whole field, even outside the sector, therefore bounds the negative contribution in this sector by \(2q/s\). There is no extra factor for the number of representatives of a line. Summing the sector bounds yields uniformly in \(u\ne0\)
\[
 \sum_{a\in\mathcal H}\chi_u(d_a)\ge -\frac{q-1}{n}-\frac{2(n-1)q}{s}.
\]
Using the coordinate with \(G_{uu}\le2h\) in (6) proves (5).

## Outcome and stopping point

Let \(\delta_k=1/n+2(n-1)/s\), which tends to zero since \(s=(n+1)^2\). The direct cost in formerly unique words is at least \((1/2-\delta_k)qN\). Formula (4) now gives
\[
 E\ge (1-\delta_k)q^2(q-1),\qquad
 \Delta_f\ge 2q^3-3q^2+q+(1-\delta_k)q^2(q-1)
           =(3-o(1))q^3\ \text{as a lower bound}.
\]
Here the bound even allows all \(q^2\) equal-column words for free. Each new shift does recover a full block, but up to a vanishing proportion the same number of blocks must be lost from the previously unique region. Thus **this construction cannot give a fixed saving below three** on any infinite subsequence of its orders. The test uses only the two displacements at each parameter and the linear parts, so the obstruction is independent of the choice of the first intercept within each sibling pair.

The calculation does not determine the exact size of \(h\) or \(h_0\) at each finite order. Equation (4) and the explicit missing-word sets include both quantities. The lower bound on \(h\) is decisive even with \(h_0=0\). There is no assertion here about all noncommutative regular groups or all shared tables. This is the first decisive obstruction for (1), and the attempt stops here. The rule and calculation are my own paper attempt on the owner-directed construction task, using the supplied benchmark and the indicated earlier group and character arguments. The coordinator's review remains pending.

---

## Independent check and general paired-row obstruction

In Oli's transmission above the top reports are $0,c\zeta\eta$ and the lower reports add $c^{17}$ to each. Swapping the two rows and adding $c$ to both input columns leaves all four reports unchanged. Each sender still uses only its own row and column. In the degree-three example $\eta^{16}=\zeta\eta$, the relative norm of $c$ is $\lambda^9(1+\lambda)=\lambda^{13}$, and its relative trace is $\lambda^3$, of absolute trace one. Hence $j(c)=1$. The increment is different from one since $j(c^{17})=2$ modulo three. The decoder below excludes any further presentations.

**Decision.** Retire this particular rule as a route to a fixed saving. Preserve the construction and the obstruction. I checked the argument separately and found no gap in this private negative result. It leaves $[2,3]$ unchanged and makes no claim about all semilinear groups. 

## From a single table to a word count

For nonzero top and bottom differences $B,D$, the relation $A_t B=D$ determines $j(t)=j(D)-j(B)$ because $s\equiv1\bmod n$. Division by the specified conjugate of $B$ determines $t$. The first column now determines the intercept. Inverting the chosen top row on the two reports recovers both native columns. Consequently each available map contributes $N=q(q-1)$ different words and no two blocks overlap. The top pair may be arbitrary and unequal. Equal-column words are a separate union over the possible lower symbols for each upper symbol, with at most $q^2$ words. Exactly one zero difference is impossible.

For $t\ne1$, the two absolute trace tests on $a$ have distinct nonzero coefficients $1,\sigma^{-j(t)}(t)$. They give $q/4$ solutions. Two choices of each row then give $q$ presentations. For $t=1$, each sibling pair gives a translation by $d_a=a\,\sigma^{j(a)}a$ in either order. Its class $2j(a)$ determines $j(a)$ since $n$ is odd. Two equal twisted squares in that sector force the ratio to be sent to its inverse by an odd-order automorphism. The ratio is therefore one. The trace-one parameters omit $1$ in even binary dimension, so the $q/2$ different shifts are all new and shift one disappears.

The [benchmark](MANUSCRIPT.md#the-trace-shift-benchmark) supplies every word with unequal nonzero differences exactly once, irrespective of the new table's coordinates. Thus each of the $h$ absent nontranslation intercepts removes $N$ previously unique words. The net change in image is exactly
$$
 (q/2-1-h)N-h_0,\quad 0\le h_0\le q^2.
$$
On the interior alone the excess is $N(q/2+h)$. This charges distinct words directly and avoids the concentration problem in a collision-pair bound. Neither finite missing count needs to be evaluated for the asymptotic rejection.

## Checking the obstruction

The signed permutation convention is consistent. Applying the row for $\chi_u$ first to $R(g)$ then to $R(g')$ gives the coefficients of $\chi_u\circ g\circ g'$. Thus $WW^t$ uses exactly the row relatives $g_zg_x^{-1}$. Siblings differ by right composition by the translation by $a$, so summing their matrices kills **column** $1$ because $\operatorname{Tr}(a)=1$. The square matrix $W$ is singular. Distinct linear parts take each nonzero dual vector to distinct dual vectors by invertibility of their pairwise differences. Each off-diagonal row sum of absolute values in $WW^t$ is at most $2h$ by the total absolute intercept discrepancy. A maximum coordinate of a kernel vector forces some diagonal at most $2h$.

For each $u\ne0$, the diagonal is $q+2\sum_a\chi_u(d_a)$ over trace-one parameters. On a line $Fv$, $j(tv)=j(v)$ for $t\in F^*$ because $n\mid 1+s+\cdots+s^{n-1}$. The sign is linear in $t$ after taking the square root inside the binary trace. On the trace-one slice its sum can be negative only if that linear form equals the defining nonzero trace form. Equating them and squaring gives (7) in the construction. If the polarization were identically zero, trace duality would imply $u\sigma^r v=\sigma^{-r}(uv)$ for every $v$. At $v=1$ this fixes $u$ under $\sigma^{-r}$, then $\sigma^{2r}=1$ follows, impossible for $0<r<n$ with $n$ odd. Thus in each nonzero sector the negative contributions cost at most $2q/s$ by the quadratic zero count. This counts field vectors once, with no extra factor for line representatives. The zero sector costs at most $(q-1)/n$. We obtain
$$
 h\ge q/2-q/n-2(n-1)q/s=q/2-o(q)
$$
as a lower bound since $s=(n+1)^2$. So $\Delta_f\ge(3-o(1))q^3$ for the proposed sequence. This is compatible with small-order gains and even with a much worse actual loss.

## A reusable check for paired rows

The following coordinator consequence combines the signed action with the diagonal comparison of note 34. It also clarifies the orientation change from note 299, which works with inverse rows and additional polynomial assumptions. No novelty claim is intended.

Let a regular binary linear group supply the linear parts of $q$ affine rows. Suppose each used part occurs twice. For each sibling pair $i$ let $d_i$ be its output displacement and $a_i=A_i^{-1}d_i$ the corresponding input displacement. With multiplicities, let $m(d)$ be the minimum, over nonzero binary forms, of the number of $d_i$ on which the form is zero. Define $m(a)$ likewise. Then the number $h$ of missing nontranslation relatives satisfies
$$
 h\ge 2\big(m(d)-m(a)\big).
$$
Indeed the diagonal minima of $WW^t$ and $W^tW$ are $4m(d)$ and $4m(a)$, respectively, by summing the two signs per pair and squaring. Even without uniform counts by linear part, the $q(q-2)$ ordered row pairs with different linear parts match the number of possible nontranslation maps. Hence the global absolute discrepancy from one is $2h$ and bounds each absolute off-diagonal row sum of $WW^t$. Its least eigenvalue is at least $4m(d)-2h$ by the maximum-coordinate test. The same eigenvalue for $W^tW$ is at most $4m(a)$ by a coordinate test. This proves the bound without exact singularity or quadratic offsets.

In particular, if all but $o(q)$ input shifts lie in one trace-one hyperplane and every nonzero output form vanishes on at least $q/4-o(q)$ shifts, the same rejection applies. Changing the common base intercept in each pair cannot fix this mismatch. The test says little when both shift lists have comparably biased forms. The unrestricted problem neither requires paired linear parts nor such a bias. These limitations matter for the next acknowledged review.
