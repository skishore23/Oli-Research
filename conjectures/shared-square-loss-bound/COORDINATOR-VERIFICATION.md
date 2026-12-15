# Coordinator verification of the interior loss bound

Private analytic review on December 14, 2026. I reconstructed the argument from the original word counts and the preserved drafts before reading the cycle 03 self-review. This check uses Oli's ideas. It is a separate derivation by the coordinator who previously wrote the review packet for note 72, not a blind referee report or a formal certificate. The middle-spectrum argument below bypasses the truncated inverse in note 69. The scale here makes the second lower count in note 70 unnecessary.

## A check on the quantity being bounded

In $\mathbb F_4$, let $\omega^2=\omega+1$ and $f(x,y)=(x^2+x+\omega)y+x$. The four senders each see one row and one column, using the same $f$. The receiver sees $(0,1,1,0)$. For each $x$, the top two reports give unique distinct columns because the slope is nonzero. The difference of the bottom two reports forces the same slope, so the distinct lower row must be $z=x+1$, which works. The four presentations cost three outputs and create twelve ordered comparisons.

For any alphabet of size $q$ let $N_{abcd}$ count inputs with $x\ne z,\ y\ne w$ giving
$(f(x,y),f(x,w),f(z,y),f(z,w))=(a,b,c,d)$. Let $E=\sum(N_{abcd}-1)_+$. The full image has size between $q^2(q-1)^2-E$ and that number plus $2q^2-q$, since the exterior gives only identical rows or identical columns of reports. I find the following implication supported by the proof below for every sufficiently large $q$, with an absolute $c>0$:
$$
 E\ge c q^{5/2},\qquad q^4-|\operatorname{im}T_f|\ge 2q^3-3q^2+q+cq^{5/2}.
$$
Assume a contrary sequence $E=o(q^{5/2})$. This is the negation of a uniform positive lower constant. All little-oh estimates refer to this sequence.

## Rechecking the reduction to one orientation

Here are the dependencies on note 03 and note 11. Write $r_{xa},c_{ya},m_a$ for row, column and total counts, $R,C$ for ordered distinct equal-letter pairs in rows and columns, and $R_a,C_a$ for the corresponding counts by letter. Grouping interior words by the top edge or the left edge bounds $R,C\le(q^3+E)/(q-1)$ and $\sum_a(R_a-q)_++\sum_a(C_a-q)_+=o(q^2)$ by the $q^2$ capacity per constant edge. Grouping by the first letter gives $\sum|m_a-q|=O(q)$ since $\sum(m_a(q-1)^2-q^3)_+\le E$. At most $2E$ interior inputs have competitors. For each ordered row pair, any column in a group of identical signatures of size at least two gives $q-1$ first-column inputs with competitors by replacing the column or interchanging the columns. Hence there are at most $2E/(q-1)$ such occurrences, and the transposed statement holds too.

On ordered distinct pairs of rows and ordered distinct pairs of columns take the matrix $A'$ of equal cells $f(x,y)=f(x',y')$, keeping only pairs of retained cells. Delete $o(q^2)$ cells including those in row or column letter groups larger than a slowly growing $L$ (one may instead retain at most $L$ per group). There remain $(1+o(1))q^3$ entries equal to one. An ordered four-cycle represents two different inputs with all four reports equal between them. At most $O(qL^2)$ retained inputs give any one word by choosing its first cell then the remaining column and row. Interior competitors cost $O(qL^2 E)$ cycles. Interior inputs with an exterior competitor use identical output rows or columns, hence number at most $E+2q^2$. Two exterior competitors on a cycle must use different repeated axes, so all letters agree and there are at most $O(q^3L^2)$ such cycles. Choose $L$ slowly to make the total $o(q^4)$. Off-diagonal row codegrees $v$ have $\sum v(v-1)=o(q^4)$ and $\sum v\ge(1-o(1))q^4$ by Cauchy. Thus $\sum(v-1)^2=o(q^4)$. Diagonal degrees are $O(qL)=o(q^2)$. Both Gram matrices differ from the all-ones matrix in operator norm $o(q^2)$. On centered vectors the corresponding operator norm of $A'$ or its transpose is $o(q)$, so $\|A'-J/q\|_{\rm op}=o(q)$ by separating the constant block. Restoring deleted cells costs $o(q^3)$ in any rectangle count.

For fixed $B$, take the column pairs admitting a repeated row letter of row multiplicity at most $B$, and the analogous row pairs. Choose one witness per pair. An equal-cell edge $f(z,y)=f(z',w)$ between them with witnesses $x,t$ gives inputs $(x,z,y,t),(x,z',w,t)$ with the same reports. A coincidence $x=z$ or $x=z'$ requires a column repeat at $w$ or $y$, leaving at most $B$ choices of the other column. The two coincidences involving $t$ work by transposition. This costs $O(Bq^2)$ edges. Otherwise a first input is used at most $B^2$ times, giving $o(q^3)$ edges. Thus the product of the two support sizes is $o(q^4)$. Multiple bounded witnesses on one column pair contribute $o(q^2)$ overcount since two such rows agree at those two columns in a signature group of size at most $B$, and the repeated occurrence bound above applies. Groups larger than $B$ cost at most $R/B$ in edits, or $C/B$ after transposition. Sending $B$ up allows orientation with $\sum|r_{xa}-1|=o(q^2)$.

**Why the squared repeats also separate.** Suppose both $R,C\ge\epsilon q^2$. Write $U=r-1,V=c-1$. Their column Grams have absolute sums $O(q^2)$ each. For example for $b\ne d$ use $\sum_{b\ne d}((r^tr)_{bd}-q-2)_+\le E/(q-1)$ for large $q$, the bound on $m$, the trace $R$ and zero row sums of the centered Gram. Remove columns with absolute Gram row sum above $Dq$ for a large fixed $D$, and columns of $U$ with absolute column sum above $\tau q$ for slowly vanishing $\tau$. At most $O(q/D)+o(q)$ columns go. Each set of $l$ columns costs at most $lq+o(q^2)$ in squares by the letter bounds. Thus the restrictions $U_0,V_0$ have operator norm $O(\sqrt q)$ and squared norms $\gtrsim q^2$.

For each letter let $F_a$ be its cell indicator and $F'_a$ retain cells in rows of absolute $U$ sum at most $\tau q$, with the letter unique in its row and of column multiplicity at most $L$. This discards $o(q^2)$ cells. Take $L\tau=o(1)$ and $L$ as slow as needed above. The arrays $Z_a=U_0^tF_aV_0$ and $Z'_a=U_0^tF'_aV_0$ differ by $o(q^4)$ in squared distance by the operator bounds. Expand $\sum\|Z'_a\|_F^2$ using $K=U_0U_0^t,H=V_0V_0^t$. Identical cells give $\operatorname{tr}K\operatorname{tr}H-o(q^4)$. No other same-row terms occur. Same-column terms cost at worst $-o(q^4)$ since $K_{xz}\ge-2\tau q$ on retained rows and $H_{yy}=O(q)$. The remaining bilinear form uses $A'$ against off-diagonal vectors of norms $O(q^{3/2})$ and sums $O(q^2)$ by the $m$ bound. It is $o(q^4)$ by mixing. Thus the energy is $\gtrsim q^4$.

Center $Z'_a$ on both symbol axes to get $W_a$. Rank at most two per change and $\|Z'_a\|_{\rm op}=O(q\sqrt L)$ cost $O(q^3L)$ in squares and $O(\sqrt{qL})$ per entry. Before centering the negative part is at most $\tau q+\sqrt{\tau q}\sqrt{LDq}$ by row uniqueness and Cauchy on the negative positions of $U$. For $a=b$ the entry vanishes and for $a=c$ it is bounded in absolute value by $L\tau q$. Consequently $W_a(b,c)\ge-o(q)$ everywhere and $|W_a(b,c)|=o(q)$ at either equality. The full count $P_a(b,c)$ of triples of reports is $\sum_{x,y:f(x,y)=a} r_{xb}c_{yc}$ and differs from $Z_a$ by single-axis terms. Thus $\sum\langle W_a,P_a-qJ\rangle\gtrsim q^4$. But the sum of absolute triple errors is at most twice the full deficit, $O(q^3)$, by projecting the word counts. Away from the equalities the positive error sums to at most $E$, costing $O(q\sqrt L)E=o(q^4)$. All other terms cost at most $o(q^4)$ in an upper bound. This contradiction gives $RC=o(q^4)$. Orient once more so $R=o(q^2)$. The interior words now differ in total absolute count by $o(q^3)$ from the indicator of $a\ne b,c\ne d$, since its mass equals the interior size and violations cost at most $2(q-1)R$. Projection onto $(a,c)$ shows that the raw vertical degrees differ from $q-1$ by $o(q^2)$ in absolute sum, and the diagonal subfamily alone has total $q^2+o(q^2)$ by restricting that absolute error to $a=c$.

## Erasures and the one lower count needed here

Take the zero-one incidence of signatures $p=(a,c)$ against ordered row pairs $i=(x,z)$, suppressing duplicate signatures as in note 23. There are $n=q(q-1)$ lines. Suppression costs $o(q^2)$ incidences, so the degree estimate persists. Two distinct signatures on one line always use distinct columns. For $b_{pr}$ lines through $p,r$, the sum of $(b_{pr}-1)_+$ over distinct ordered pairs is at most $E$, since the actual word is $(a,b,c,d)$ for $r=(b,d)$ and each line supplies a distinct input. This remains true after every deletion.

Group the lines by their unique diagonal signature of a letter whose raw vertical diagonal degree is at most $2q$. Here is why these groups $L_a$ cover $q^2-o(q^2)$ lines. Letters excluded by that cutoff cost $o(q^2)$ agreements by the degree estimate. The remaining column multiplicities are at most $2\sqrt q$. For agreement counts $a_i$ with retained letters, $\sum a_i\sim q^2$ and $\sum a_i(a_i-1)\le 2\sqrt q\cdot 2E/(q-1)=o(q^2)$ by the transposed repeated occurrence bound in note 63. This counts ordered pairs of agreement columns by grouping the rows with identical top two reports. Use only lines with $a_i=1$.

For off-diagonal $p$ put $k_{ap}=\#\{i\in L_a:p\in S_i\}$. The diagonal signature paired with $p$ gives $\sum(k_{ap}-1)_+\le E$. For the points with $k_{ap}>3\sqrt q$ let $F_a$ be their total incidences. Summing squared counts per line gives
$$
 F_a^2/(2q)\le F_a+F_a^2/(9q)+E_a,\qquad \sum E_a\le E.
$$
Indeed there are at most $F_a/(3\sqrt q)$ such points, and the same ordered pair's excess inside disjoint line groups sums to at most its full excess. Since $\sum F_a\le2E$, we obtain $\sum F_a^2=O(qE)$ and $\sum F_a=O(q\sqrt E)$.

Remove every diagonal point, points with some $k_{ap}>q^{3/4}$, those with degree outside $[q/2,2q]$ and those with sum of positive excesses against all other points above $L=q\max\{\sqrt{E/q^{5/2}},q^{-1/4}\}$. The number $M$ removed is bounded by $q+O(q\sqrt E/q^{3/4})+o(q)+E/L=o(q^{3/2})$. All conditions respect reversal. On remaining points $\sum k_{ap}(k_{ap}-1)\le3\sqrt q E+q^{3/4}\sum F_a=o(q^3)$. For $Z_{ij}$ the indicator of disjoint remaining lines off the diagonal, and $\bar j$ reversal, it follows that
$$
 \sum_{ij}Z_{ij}Z_{i,\bar j}\ge q^3-o(q^3).
$$
In fact $\sum|L_a|^2\ge(q^2-o(q^2))^2/q$, the groups are reversal-invariant, and we drop at most $2n$ identical or reversed choices and at most twice the bound on surviving intersections. Since $M^2=o(q^3)$ we need no lower count involving any of the erased flags.

## A direct spectral remainder without an inverse expansion

Let $A$ be the retained incidence with $g=q^2-M$ rows. Denote its point degrees by $n_p=q-1+\delta_p$, line lengths by $q-d_i$, and their pair intersections by $b=AA^t$, $m=A^tA$. Define $D_{pr}=(b_{pr}-1)_+$, $Y_{ij}=(m_{ij}-1)_+$ off their diagonals, zero on them. Put $X=\sum Y$, $K=\sum_{p\ne r}b_{pr}(b_{pr}-1)=\sum_{i\ne j}m_{ij}(m_{ij}-1)$ by counting ordered rectangles. We have $\sum|\delta|=o(q^2)$, $\sum d=M(q-1)+o(q^2)$ and $\sum d_i^2=o(q^3)$. Indeed the erased point counts on lines have factorial sum at most $M^2+E$, and the initial deficits have sum $o(q^2)$ and maximum at most $q$. All matrix norms below with subscript $F$ are Frobenius norms.

Set $T=(A-J/q)/\sqrt q$, $F=D/q$, $\lambda=L/q=o(1)$. Then $\|F\|_{\rm op}\le\lambda$. The point Gram is
$$
 B=TT^t=P_1+F+o_F(\sqrt q)
$$
where $P_1$ is a projection of rank $g-2q+1+o(q)$ commuting with point reversal and having signed trace $o(q)$ against that reversal. To verify this, first use the restriction $P$ of double centering on the full grid. The model $qP+(1-1/q)J$ has diagonal $q-1$ and off-diagonal entries $1_{a\ne b,c\ne d}$. Subtracting $D$ leaves off-diagonal errors of magnitude at most one and sum of magnitudes $o(q^3)$ by the interior coverage estimate. Indeed holes of the pattern are missing words and entries outside it require a horizontal equality. Diagonal squared errors total $o(q^3)$ by the degree cap. The centering correction has norm at most $2\sqrt g\|\delta\|/q^2=o(\sqrt q)$. The complementary margin space has dimensions $q,q-1$ in the two reversal signs. Restriction deletes squared basis mass at most $2M/q=o(q)$ by its constant diagonal. The restricted basis Gram is identity minus a positive contraction of that trace, so rounding its singular-value squares at one half loses $o(q)$ dimensions in each sign and costs $o(q)$ in squared norm. Take the complementary projection on the remaining grid, which has no fixed points under reversal.

Write $B_0=P_1+P_1FP_1$. The compression changes $F$ by rank $O(q)$ and operator norm $O(\lambda)$, so $\|B-B_0\|_F=o(\sqrt q)$. Let $W$ project onto line eigenvalues of $T^tT$ below $1/2$ and let $S$ reverse lines. Then
$$
 \operatorname{tr}W=M+q+o(q),\quad \operatorname{tr}(WS)=o(q),\quad
 \|TW\|_F^2=o(q).
$$
Indeed in eigenbases respecting reversal the sum of squared eigenvalue differences weighted by squared overlaps equals $\|B-B_0\|_F^2$. Mismatches across $1/2$ have constant separation, so the point high projection differs from $P_1$ by $o_F(\sqrt q)$ and ranks differ by $o(q)$ in each sign. The $O(q)$ small point eigenvalues have squared sum $o(q)$ and hence sum $o(q)$. Pair positive eigenvalues in each sign across the two Grams. Line reversal is fixed-point free. The same comparison gives $\sum_{\beta>2}\beta^2=o(q)$ for eigenvalues $\beta$ of $B$.

The key estimate **before** any fourth-moment bound is
$$
 W=I-T^tT+T^tFT+R_0,\qquad
 \|R_0\|_F\le O(\lambda\|F\|_F)+o(\sqrt q).
$$
In singular coordinates on the middle band $1/2\le\beta\le2$, put $\Lambda=\operatorname{diag}\beta$. There $W=0$ and the point compression $F_m=\Lambda-I+o_F(\sqrt q)$ by the preceding projection comparison. Thus the compression of $I-T^tT+T^tFT$ is $(\Lambda-I)^2+o_F(\sqrt q)$. Its norm is at most $\|F_m^2\|_F+o(\sqrt q)\le\lambda\|F\|_F+o(\sqrt q)$ since both factors are bounded. For the off-band entries the diagonal terms cancel on null directions and cost $o(q)$ in squares on the other low and high directions. In the sandwich the squared entries are $\beta_i\beta_j|F_{ij}|^2$. When just one index is outside, use the bounded middle factor and the small sum of outside eigenvalues. With both outside use $2\beta_i\beta_j\le\beta_i^2+\beta_j^2$ and the squared row and column bounds on $F$. All these costs are $o(q)$. Moreover $\langle R_0,W\rangle$ and $\langle R_0,WS\rangle$ are $o(q)$ **directly** by the projection identity and $(1+\lambda)\|TW\|_F^2$. This avoids multiplying by the possibly large norm of $W$.

## Absorption and reversal

Put $\alpha=M/q^2$, $H=(Z-\alpha J+\operatorname{diag}(1+d_i))/q$, $U=A^tDA/q$. Expanding gives
$$
 W=H+(U-Y)/q+R',\qquad \|R'\|_F\le O(\lambda\sqrt K/q)+o(\sqrt q)
$$
with both trace pairings still $o(q)$. The extra errors have bounded rank. The line length term has norm at most $2\sqrt n\|d-\alpha q\mathbf1\|/q^2=o(\sqrt q)$. For the sandwich, the constant term costs at most $E/q^2$ and the mixed terms each at most $\|T\|_{\rm op}\sqrt{LE}\sqrt n/q^{5/2}=o(\sqrt q)$ since $\|T\|_{\rm op}=O(q^{1/4})$. This proves the trace assertions for the extra errors by bounded rank.

Counting ordered incidences gives $\sum Z=n(n-1)-\sum n_p(n_p-1)+X=Mq^2+q^3+X+o(q^3)$. Hence
$\|H\|_F^2=M+q+(1-2\alpha)X/q^2+o(q)$, using $M^2=o(q^3)$ and the degree errors. Write $V=W-H$. In $\langle H,V\rangle$, the $-Y$ term is nonnegative by support, and the $U$ term costs at worst $4\alpha E/q=o(q)$ since $\sum U\le4qE$. Use $H=W-V$ for the remainder. Subtracting the two squared norms yields
$$
 (1-2\alpha)X/q^2+\|V\|_F^2\le 2\|V\|_F\|R'\|_F+o(q).
$$
It follows that $w=\|U-Y\|_F\le O(\lambda\sqrt K)+o(q^{3/2})$.

For the sum of the individual squared summands in $U$ the lower bound is $K/8$ by the retained minimum degree and integrality. Off the support of $Y$ the upper bound is $w^2$. On the support it is at most $\lambda\sqrt K(w+\sqrt K)$ since there are at most $K$ positions and $\|Y\|_F^2\le K$. Thus $K/8\le o(K+q^3)$ and $K=o(q^3)$. In particular $X=o(q^3)$ and $\|V\|_F+\|R'\|_F=o(\sqrt q)$. This is the absorption in note 72, independent of the interpolation exponent in note 71.

Finally $\langle HS,V\rangle\ge-o(q)$ by the same trace pairing with $WS$. The extra cost from $Y$ is at most $(X+\sum_i(1+d_i)m_{i,\bar i})/q^2=o(q)$. Two distinct points shared by reversed lines give an ordered interior input with a competitor, so $\sum m_{i,\bar i}^2\le 2E+O(q^3)$ suffices by Cauchy and $\sum d_i^2=o(q^3)$. Therefore
$$
 o(q)=\langle W,WS\rangle\ge\langle H,HS\rangle-o(q)
 \ge q^{-2}\sum Z_{ij}Z_{i,\bar j}-o(q).
$$
In the last inequality the negative cross terms cost at most $2\alpha(\sum Z+\sum_i(1+d_i))/q^2=o(q)$ and the remaining terms are nonnegative. This contradicts the single lower count above.

**Verdict.** I found no gap in the loss bound at this scale. The proof gives a vanishing addition after normalization by $q^3$. It does not establish a positive fixed improvement of either endpoint, novelty or any comparative performance claim.
