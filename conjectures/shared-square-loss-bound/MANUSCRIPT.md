# Loss in the shared square

*Paper manuscript for external review · consolidated from Oli's shared-square proof session (cycle 03)*

## 1. A four-symbol transmission

Let \(\mathbb F_4=\{0,1,\omega,\omega+1\}\), with \(\omega^2=\omega+1\). All four senders use the same rule
\[
 f(x,y)=(x^2+x+\omega)y+x .
\]
For the input \((x,z,y,w)=(0,\omega,0,1)\), each sender knows only the two labels in its own cell. The receiver knows the rule and the four positions. Its entire observation is the ordered word \((0,\omega,\omega,1)\).

| Position | Labels seen by sender | Report |
|---|---|---|
| Top left | \((0,0)\) | \(0\) |
| Top right | \((0,1)\) | \(\omega\) |
| Bottom left | \((\omega,0)\) | \(\omega\) |
| Bottom right | \((\omega,1)\) | \(1\) |

The two observed columns \((0,\omega),(\omega,1)\) lie on the line with slope \((1-\omega)/\omega=\omega\) and intercept \(\omega\). In the reconstruction equation (2) below, \(\omega^2-\omega=1\) and \((\omega-1)\omega=1\), so the equation reduces to \(x^2=1-1=0\). Thus \(x=0\), the second row is \(z=\omega x+\omega=\omega\), and inversion of the first row gives \(y=0,w=1\).

Now suppose the receiver gets \((0,1,1,0)\). The two columns have slope one and intercept one. For **each** \(x\), the row \(z=x+1\) has the same slope as row \(x\) in the table, with intercept shifted by one. There is a unique pair of columns on row \(x\) returning \(0,1\). All four choices are valid, and these exhaust the possibilities. The receiver can distinguish only one of the four inputs from this word. The contribution to lost outputs is 3, the squared excess is 9 and the number of ordered comparisons of different witnesses is 12. These quantities must be tracked separately.

## 2. The objective and reconstruction on the entire domain

Write \([q]\) for any alphabet of cardinality \(q\). For an arbitrary common function \(f:[q]^2\to[q]\), define
\[
 T_f(x,z,y,w)=(f(x,y),f(x,w),f(z,y),f(z,w)),\qquad
 D(q)=\max_f |\operatorname{im}T_f|.
\]
All four labels vary independently. The first and third senders share the column \(y\), the second and fourth share \(w\), and the two row labels are \(x,z\). There are no additional reports. For an arbitrary table the full preimage of \((a,b,c,d)\) is obtained by taking every ordered \((x,z)\) and the Cartesian product of the two sets
\[
 \{y:(f(x,y),f(z,y))=(a,c)\},\qquad
 \{w:(f(x,w),f(z,w))=(b,d)\}.
\]
This includes \(x=z\) and \(y=w\). A receiver can choose one representative per nonempty preimage. No decoding rule can distinguish two inputs with exactly the same word. No row of a general table is assumed invertible.

Put \(I=\{(x,z,y,w):x\ne z,\ y\ne w\}\), let \(N_\xi\) count the preimages of the word \(\xi\) in \(I\), and set
\[
 E=|I|-|T_f(I)|=\sum_\xi(N_\xi-1)_+,\qquad
 \Delta_f=q^4-|\operatorname{im}T_f|,\qquad t_+=\max(t,0).
\]
Exactly \(2q^3-q^2\) inputs are exterior to \(I\). Their outputs have equal rows or equal columns. Call such words marked. The two sets have size \(q^2\) each and intersect in the \(q\) constant words. Hence
\[
 \boxed{2q^3-3q^2+q+E\ \le\ \Delta_f\ \le\ 2q^3-q^2+E.} \tag{1}
\]
The images of the two input regions may overlap. Equation (1) counts only the possible extra words. In \(I\) at most \(E+2q^2-q\) inputs are marked, and at most \(2E\) have a second interior preimage of their word, since \(n\le2(n-1)\) for \(n\ge2\).

### The trace-shift benchmark

Take \(q=2^m\), choose \(\gamma\) outside the image of \(x\mapsto x^2+x\) in the field of order \(q\), and put \(a_x=x^2+x+\gamma,\ f(x,y)=a_xy+x\). The choice exists since the additive map has kernel \(\{0,1\}\). All \(a_x\) are nonzero. For a received word \((a,b,c,d)\) with \(a\ne b\), necessarily \(c\ne d\), and the columns determine
\[
 m_0=\frac{d-c}{b-a}=\frac{a_z}{a_x},\qquad e_0=c-m_0a=z-m_0x .
\]
Substituting \(z=m_0 x+e_0\) into \(a_z=m_0 a_x\) gives
\[
 (m_0^2-m_0)x^2=(m_0-1)\gamma-(e_0^2-e_0). \tag{2}
\]
For \(m_0\ne0,1\), squaring is bijective, so there is exactly one solution, with \(z\ne x\). For \(m_0=1\) the only possible intercepts are zero and one. Each allows all \(q\) choices of \(x\). For distinct columns the repeated-row case is precisely \((m_0,e_0)=(1,0)\). For every solution recover \(y=(a-x)/a_x,\ w=(b-x)/a_x\). These formulas verify the two bottom reports as well.

If \(a=b\), necessarily \(y=w\) and \(c=d\). Every word \((a,a,c,c)\) occurs with \(y=w=0,\ x=a,\ z=c\). For the full preimage take any common column \(t\) and solve \(t x^2+(t+1)x=a-\gamma t\) and \(t z^2+(t+1)z=c-\gamma t\) independently. Inconsistent equalities between the two observed columns have no preimage. This covers repeated rows and columns simultaneously.

There are \(q(q-2)+2\) available pairs of slope and intercept for distinct columns and \(q(q-1)\) choices of the first row of reports on each. Therefore
\[
 |\operatorname{im}T_f|=q^2+[q(q-2)+2]q(q-1),\qquad
 \Delta_f=3q^3-5q^2+2q .
\]
At \(q=4\) this gives 136 words. On the interior the only repeated words are \((a,b,a+1,b+1)\), \(a\ne b\), each with \(q\) presentations, so \(E=q(q-1)^2\).

### What remains to be proved

The main target concerns
\[
 2\ \le\ \liminf_{m\to\infty}
       \frac{q^4-D(q)}{q^3}\ \le\ 3,\qquad q=2^m .
\]
The lower inequality follows from (1) and the upper one from the benchmark. Raising the lower endpoint requires a fixed \(\epsilon>0\) with \(\Delta_f\ge(2+\epsilon)q^3\) for **every** table at **every sufficiently large** binary order. Lowering the upper endpoint requires a fixed \(\epsilon>0\) with \(\Delta_f\le(3-\epsilon)q^3\) for **some** common table at each of **infinitely many** binary orders. By (1), allowing a smaller fixed \(\epsilon\), these are equivalent respectively to \(E\ge\epsilon q^3\) and \(E\le(1-\epsilon)q^3\) with the same quantifiers.

**Loss theorem under review (72).** There are absolute \(c_*>0\) and \(q_0\) such that for every integer \(q\ge q_0\) and every common table,
\[
 E\ge c_*q^{5/2},\qquad
 q^4-D(q)\ge 2q^3-3q^2+q+c_*q^{5/2}. \tag{3}
\]
The second claim follows by taking the best table in (1). The added term divided by \(q^3\) tends to zero. Neither endpoint has been improved.

The proof below is a self-contained reconstruction of the paper argument. It is pending separate verification. We first choose an orientation by counting actual repeated symbols. For each ordered row pair, record the set of output columns it can produce. Delete a small common set of signatures. A projection limits the number of cases in which one set misses another both before and after reversing its coordinates. The row pairs that originally shared a diagonal signature force too many such omissions. The key estimate in §7 controls comparisons using the loss assumption alone.

## 3. Orienting an arbitrary table

Suppose (3) fails for the interior excess. There is then a sequence \(q\to\infty\) with \(E=o(q^{5/2})\). In this section only \(E=o(q^3)\) is needed. All limits refer to the sequence. Transposing the table exchanges the roles of the axes and permutes the middle two reports, preserving \(E\) and \(\Delta_f\). We will show that in a suitable orientation the ordered within-row and within-column repeats satisfy
\[
 R=\sum_{x,a}r_{xa}(r_{xa}-1)=o(q^2),\qquad
 C=\sum_{y,a}c_{ya}(c_{ya}-1)=q^2+o(q^2), \tag{4}
\]
where \(r,c\) are row and column symbol counts. In particular a rare large group of equal cells must be included at its full ordered weight.

### 3.1 Capacity and the graph of equal cells

For any partition of the words, total positive excess of input counts over the respective word capacities is at most \(E\) on \(I\). Counting a constant top edge gives \((q-1)R\le q^3+E\), and a constant left edge gives the same for \(C\). Thus both are at most \(q^2+o(q^2)\). For the total \(m_a\) of a symbol,
\[
 \sum_a\big(m_a(q-1)^2-q^3\big)_+\le E .
\]
Since \(q^3/(q-1)^2=q+O(1)\) and \(\sum m_a=q^2\), we have \(\sum|m_a-q|=O(q)\), \(\max m_a=O(q)\) and \(\sum m_a^2=q^3+O(q^2)\).

Form a bipartite graph with vertices the ordered distinct row pairs \((x,x')\) and ordered distinct column pairs \((y,y')\), \(N=q(q-1)\) per side. An edge means \(f(x,y)=f(x',y')\). There are \(q^3+O(q^2)\) edges, by removing equal rows or equal columns from \(\sum m_a^2\). For any subsets \(U,V\) on the two sides we claim, uniformly,
\[
 e(U,V)=q^3 |U||V|/N^2+o(q^3). \tag{5}
\]

Here and below \(J\) denotes an all-ones matrix of the indicated size. Norms with subscripts \(F,\mathrm{op}\) denote Frobenius and Euclidean operator norms. Set \(\eta=(2E+2q^2)/q^3=o(1)\). Choose \(\ell\to\infty\) sufficiently slowly that \((\eta+1/q)\ell^2=o(1)\). Keep cells whose symbol occurs at most \(\ell\) times in their row and column. This discards at most \((R+C)/\ell=o(q^2)\) cells. One may discard any additional \(o(q^2)\) cells in the following estimate. Restrict edges to two kept cells, giving an adjacency matrix \(G\) with \((1+o(1))q^3\) ones since each discarded cell costs \(O(q)\) edges.

An ordered four-cycle with distinct vertices on each side specifies two different inputs \((x,z,y,w),(x',z',y',w')\) with the same literal word and all eight cells kept. The inputs determine the cycle. For a fixed word there are at most \(m_a\ell^2=O(q\ell^2)\) kept presentations, by choosing the top-left cell of symbol \(a\), then the top-right column and bottom-left row. With two interior inputs the first has a competitor, and with only one interior input it is marked. By (1) the cycles in these cases total \(O(\eta q^4\ell^2)=o(q^4)\). Two exterior inputs cannot repeat the same axis, since the graph vertices on that side would coincide. They must give a constant word. For each symbol and each choice of repeated axis there are at most \(m_a\ell\) kept presentations. This contributes \(O(q^3\ell^2)=o(q^4)\).

For \(P=GG^t\) it follows that \(\sum_{i\ne j}P_{ij}(P_{ij}-1)=o(q^4)\). The off-diagonal positive deviations above one have this same upper order. The total entry sum is at least \((\sum G)^2/N=(1-o(1))q^4\), and the trace is \(O(q^3)\), so the negative deviations also sum to \(o(q^4)\). Since \((v-1)^2=v(v-1)+1-v\), the off-diagonal squared errors sum to \(o(q^4)\). The largest diagonal is at most \(q\ell=o(q^2)\). Thus \(\|GG^t-J\|_{\rm op}=o(q^2)\), and the transpose gives the other Gram bound. Both \(G,G^t\) have norm \(o(q)\) on zero-sum vectors. Splitting off the constant-to-constant block gives
\[
 \|G-(\sum G)J/N^2\|_{\rm op}=o(q). \tag{6}
\]
Pair with the two indicators, of norms at most \(q\), and restore the deleted edges to get (5).

### 3.2 First obtain few excess cells on one axis

For a fixed integer \(B\ge2\), let \(V_B\) consist of ordered distinct column pairs \(y,w\) with some witness \(x\) such that \(f(x,y)=f(x,w)=a,\ r_{xa}\le B\). Let \(U_B\) consist of ordered distinct row pairs \(z,z'\) with some witness column \(t\) of a common symbol of column multiplicity at most \(B\). Choose one witness for each vertex. An edge between them gives the same word on the inputs
\[
 (x,z,y,t),\qquad (x,z',w,t).
\]
The cases \(x=z,x=z',t=y,t=w\) together cost \(O(B(R+C))\) edges. For \(x=z\), the edge forces a repeat at column \(w\) on rows \(z,z'\), leaving at most \(B\) choices of \(y\). For \(x=z'\) use column \(y\). For \(t=y\) use a repeat on row \(z'\) at \(y,w\), leaving at most \(B\) choices of \(z\). For \(t=w\) use row \(z\). Else both inputs are interior and distinct. The first leaves at most \(B^2\) choices of \(w,z'\). Thus \(e(U_B,V_B)=o(q^3)\) and (5) implies \(|U_B||V_B|=o(q^4)\).

For each row pair \(x\ne z\) group the \(q\) columns by the signature \((f(x,y),f(z,y))\). A group of size \(k\ge2\) accounts for \(k(q-1)\) interior inputs with a competitor. If the second column is outside the group, change the first within it. If inside, exchange the two columns. Distinct first-column groups charge disjoint inputs. Thus, summed over all such groups and row pairs,
\[
 \sum_{k\ge2} k\le 2E/(q-1). \tag{7}
\]
The transposed bound holds for row signatures on ordered distinct column pairs.

Let \(d_{yw}\) count the bounded witnesses defining \(V_B\). A pair of different witnesses belongs to a common signature group of size \(k\le B\) on the corresponding row pair. That group contributes at most \(k(k-1)\le B(k-1)\) ordered column choices. By (7), \(\sum_{y\ne w}d_{yw}(d_{yw}-1)=o(q^2)\), so \(\sum d_{yw}=|V_B|+o(q^2)\). The analogous bound holds for \(U_B\). Therefore
\[
 \sum_{x,a}(r_{xa}-1)_+\le R/B+|V_B|+o(q^2)
\]
by separating groups of size greater than \(B\). The column version has \(C,U_B\). If both left sides exceeded \(\epsilon q^2\) on a subsequence, fixed \(B>3/\epsilon\) would force both supports to have positive density. This contradicts (5). Transpose as needed so that \(\sum(r_{xa}-1)_+=o(q^2)\). No cells have been changed.

### 3.3 Large repeat groups cannot persist on both axes

Suppose on a subsequence \(R,C\ge\epsilon q^2\). Put \(X_{xb}=r_{xb}-1,\ Y_{yc}=c_{yc}-1\) for this section. Their squared norms are \(R,C\), and \(\sum|X|=o(q^2)\). Write \(R_b=\sum_x r_{xb}(r_{xb}-1)\) and similarly \(C_c\). For a constant top edge of specified symbol \(b\) the capacity is \(q^2\) and the input count \((q-1)R_b\). Consequently \(\sum_b(R_b-q)_+=o(q^2)\) and likewise for \(C_c\).

For \(b\ne d\) put \(M_{bd}=\sum_x r_{xb}r_{xd}\). Prescribing the two top symbols gives \(\sum_{b\ne d}(M_{bd}-q-2)_+=o(q^2)\) by the same capacity calculation. As \((X^t X)_{bd}=M_{bd}-m_b-m_d+q\), the off-diagonal positive part sums to \(O(q^2)\). The trace is \(O(q^2)\) and row sums vanish, so \(\sum|X^t X|=O(q^2)\). Likewise \(\sum|Y^tY|=O(q^2)\).

For a sufficiently large fixed \(D_0\), discard symbol columns of either matrix whose own Gram row has absolute sum above \(D_0 q\). This discards \(O(q/D_0)\) columns in each. Any \(l\) symbol columns of \(X\) have squared mass at most \(lq+o(q^2)+O(q)\), since the squared Euclidean norm of column \(b\) is \(R_b-m_b+q\). The column-count matrix has the same bound with \(C_c\). Take \(\tau\downarrow0\) slowly so only \(o(q)\) rows and \(o(q)\) columns of \(X\) have absolute sum above \(\tau q\). Discard these additional symbol columns of \(X\). The restrictions \(X_0,Y_0\) each have at least \(q/2\) columns and satisfy
\[
 \|X_0\|_{\rm op},\|Y_0\|_{\rm op}\le\sqrt{D_0q},
 \qquad \|X_0\|_F^2,\|Y_0\|_F^2\ge\epsilon q^2/2.
\]
The operator bounds follow from the absolute row sums of the restricted Grams.

Use (6) with \(\ell\tau\to0\) as well. Require in addition that the row of \(X\) has absolute sum at most \(\tau q\) and the symbol is unique in the table row. Repeated row cells number at most \(2\sum(r_{xa}-1)_+\), so the added deletions are \(o(q^2)\). For a symbol \(a\) let \(F_a\) be its cell indicator matrix and \(F_a^0\) its kept part. Set
\[
 Z_a=X_0^t F_aY_0,\quad Z_a^0=X_0^t F_a^0Y_0,\quad
 K_0=X_0X_0^t,\quad H_0=Y_0Y_0^t .
\]
We have \(\sum_a\|Z_a-Z_a^0\|_F^2\le D_0^2 q^2\sum_a\|F_a-F_a^0\|_F^2=o(q^4)\) and \(\sum_a\|Z_a\|_F^2=O(q^4)\) by the same bound.

Expand \(\sum_a\|Z_a^0\|_F^2\) as the sum of \((K_0)_{xz}(H_0)_{yw}\) over ordered pairs of kept equal cells \((x,y),(z,w)\).

* Identical cells contribute \(\operatorname{tr}K_0\operatorname{tr}H_0-o(q^4)\), since each deleted term costs at most \(D_0^2 q^2\). No two different kept cells of a given symbol share a row.
* In a common column, distinct retained rows have \((K_0)_{xz}\ge-2\tau q\). Negative entries of \(X_0\) are \(-1\) and both rows have small absolute sum. The \(O(q^2)\) such pairs contribute at least \(-o(q^4)\).
* With both indices different use (6) on the off-diagonal entries of \(K_0,H_0\) as vectors. Their norms are \(O(q^{3/2})\) by the operator and trace bounds. Their signed sums are \(O(q^2)\), since the full matrix sums are bounded by \(\sum_a(m_a-q)^2=O(q^2)\). The centered contribution is \(o(q^4)\), the constant one \(O(q^3)\).

Hence \(\sum_a\|Z_a^0\|_F^2\ge\epsilon^2q^4/4-o(q^4)\).

### 3.4 Test against three prescribed reports

Let \(W_a\) be \(Z_a^0\) centered in both retained symbol coordinates, by projecting off the constant vectors. The row and column sums of \(F_a^0\) are at most one and \(\ell\), so \(\|Z_a^0\|_{\rm op}\le D_0q\sqrt\ell\). Centering subtracts a matrix of rank at most two with norm at most twice this bound. It costs \(O(q^3\ell)=o(q^4)\) in total squared norm, changing each entry by \(O(\sqrt{q\ell})=o(q)\) by the bounds on the row, column and grand means. Uniformly,
\[
 -o(q)\le W_a(b,c)\le O(q\sqrt\ell),\qquad
 |W_a(b,c)|=o(q)\quad\text{when }a=b\ \text{or }a=c. \tag{8}
\]
Indeed before centering, negative contributions with \(X_{xb}>0\) cost at most \(\sum_x|X_{xb}|\le\tau q\) by uniqueness in each kept row. The at most \(\tau q\) negative positions of that column of \(X\) cost at most \(\sqrt{\tau q}\sqrt{\ell D_0 q}=o(q)\) by Cauchy. For \(a=b\) all kept terms vanish. For \(a=c\) the bound before centering is \(\ell\tau q\).

Let \(P_a(b,c)\) count **all** inputs with the first three reports \(a,b,c\). It equals \(\sum_{x,y:f(x,y)=a}r_{xb}c_{yc}\). On the retained symbol indices this differs from \(Z_a\) by terms depending on at most one of \(b,c\). Orthogonality and the discarded-cell estimate give
\[
 \sum_a\langle W_a,P_a-qJ\rangle
   =\sum_a\langle W_a,Z_a\rangle
   =\sum_a\|W_a\|_F^2+o(q^4)\ge\epsilon^2q^4/4-o(q^4).
\]
But \(\sum_{a,b,c}|P_a(b,c)-q|\le2\Delta_f=O(q^3)\), since each triple has capacity \(q\) and the deviations sum to zero. When \(a\ne b\) and \(a\ne c\) every input is interior, and positive deviations sum to at most \(E\). By (8) these cost \(O(q\sqrt\ell)E=o(q^4)\). Negative deviations there, and either sign on exceptional triples, contribute at most \(o(q)O(q^3)=o(q^4)\) to an upper bound. This contradiction proves \(RC=o(q^4)\).

Words with all four adjacent inequalities number \(q^4-4q^3+O(q^2)\) by inclusion-exclusion. At least \(2q^3-o(q^3)\) distinct words with some adjacent equality must occur on \(I\), since \(|T_f(I)|=q^4-2q^3+q^2-E\). There are at most \(2(q-1)(R+C)\) corresponding inputs. Hence \(R+C\ge q^2-o(q^2)\). Orienting so \(R\le C\) gives (4).


## 4. Distinct signatures and the cost of erasure

A **line** is an ordered row pair \(i=(x,z)\), \(x\ne z\). Its points are the distinct observed columns, or signatures,
\[
 S_i^0=\{(f(x,y),f(z,y)):y\in[q]\}.
\]
A flag is a pair \((p,i)\) with \(p\in S_i^0\). Reversing either ordered pair is denoted by a bar, so \(S_{\bar i}^0=\{\bar p:p\in S_i^0\}\). Let \(n_p^0\) count lines through \(p\), and \(b^0_{pr}\) count lines through both \(p,r\). Use superscript 0 after suppressing duplicates and before erasing points.

### 4.1 Absolute errors from actual words

The words \((a,b,c,d)\) with \(a\ne b,c\ne d\) number exactly \(|I|=q^2(q-1)^2\). At most \(2(q-1)R=o(q^3)\) interior inputs land outside this set. The total absolute difference of the interior counts from its indicator is \(o(q^3)\), by the excess \(E\) and equality of the two totals. Project onto the first column \(p=(a,c)\). If \(n_p^{\rm raw}\) counts occurrences before suppressing duplicates, its input count is \((q-1)n_p^{\rm raw}\) against a target \((q-1)^2\). Therefore
\[
 \sum_p|n_p^{\rm raw}-(q-1)|=o(q^2),\qquad
 \sum_p|n_p^0-(q-1)|=o(q^2),\qquad
 \sum_i(q-|S_i^0|)=o(q^2). \tag{9}
\]
The last two follow from (7). For distinct \(p=(a,c),r=(b,d)\) each common line presents the literal word \((a,b,c,d)\) with two distinct columns. Choose one column per flag. The common-line count is at most \(N_{abcd}\) and is positive exactly when \(N_{abcd}>0\). Thus, writing \(Q_{pr}=\mathbf1_{a\ne b,\ c\ne d}\),
\[
 \sum_{p\ne r}(b^0_{pr}-1)_+\le E,\qquad
 \sum_{p\ne r}|b^0_{pr}-Q_{pr}|=o(q^3). \tag{10}
\]
In the second bound, missing allowed words and occurrences of forbidden ones are controlled by the preceding absolute error.

### 4.2 Many lines through one diagonal point

Use now \(E=o(q^{5/2})\). Call a symbol \(a\) eligible if \(n^{\rm raw}_{(a,a)}=\sum_y c_{ya}(c_{ya}-1)\le2q\). By (9) the others together account for \(o(q^2)\) agreements. Each eligible symbol satisfies \(c_{ya}\le2\sqrt q\) for large \(q\). Let \(a_i\) count agreeing columns on line \(i\) with an eligible symbol. By (4) and (7),
\[
 \sum_i a_i=q^2+o(q^2),\qquad
 \sum_i a_i(a_i-1)\le 2\sqrt q\,\frac{2E}{q-1}=o(q^2).
\]
For the latter count, fix the two distinct columns. Group rows by their two reports. A group using eligible letters has size \(k\le2\sqrt q\), and it contributes \(k(k-1)\) ordered row pairs. Apply the transposed (7). It follows that \(q^2-o(q^2)\) lines have exactly one eligible agreement. Partition them by that symbol into disjoint reversal-invariant sets \(L_a\) of size at most \(2q\).

For \(p\) off the point diagonal let \(k_{ap}\) count lines of \(L_a\) containing \(p\). Those lines also contain \((a,a)\), so \(\sum_{a,p}(k_{ap}-1)_+\le E\) by (10). Define \(B_a=\{p:k_{ap}>3\sqrt q\}\), \(F_a=\sum_{p\in B_a}k_{ap}\). If \(E_a\) sums the excess above one for ordered distinct off-diagonal points on \(L_a\), then \(\sum_a E_a\le E\). Indeed the line sets are disjoint and adding counts before taking excess can only increase the sum of their excesses. Counting the squared numbers of points of \(B_a\) on individual lines gives
\[
 \frac{F_a^2}{2q}\le F_a+|B_a|^2+E_a,\qquad
 |B_a|^2\le\frac{F_a^2}{9q}.
\]
Since \(\sum F_a\le2E\), summation gives \(\sum F_a^2=O(qE)\), then \(\sum F_a=O(q\sqrt E)\). Erase globally the off-diagonal points with any \(k_{ap}>q^{3/4}\), calling this set \(\mathcal B\). For large \(q\) these points were in the corresponding \(B_a\). Hence
\[
 |\mathcal B|\le q^{-3/4}\sum F_a=o(q^{3/2}),\qquad
 \sum_{a,p\notin\mathcal B,\ p\ne\bar p} k_{ap}(k_{ap}-1)
 \le 3\sqrt q\,E+q^{3/4}\sum F_a=o(q^3). \tag{11}
\]

### 4.3 Choosing the erased set

Put \(e=E/q^{5/2}\) and \(L=q\max(\sqrt e,q^{-1/4})\). Then \(L\to\infty,\ L=o(q),\ E/L\le q^{3/2}\sqrt e\), including \(E=0\). Use all the following erasures, each tested in the original simple system.

* Erase the \(q\) diagonal points and \(\mathcal B\).
* Erase points with \(n_p^0\notin[q/2,2q]\). By (9) these number \(o(q)\).
* Erase points with \(\sum_{r\ne p}(b^0_{pr}-1)_+>L\). There are at most \(E/L\) by (10).

The union \(\mathcal D\) is reversal invariant. In particular \(k_{ap}=k_{a,\bar p}\) by reversal within \(L_a\), and reversal simultaneously permutes both arguments of \(b^0\). With \(M=|\mathcal D|\),
\[
 M=o(q^{3/2}),\qquad M^2=o(q^3),\qquad ME=o(q^4). \tag{12}
\]
The erasures are devices for counting. We have neither modified \(f\) nor dropped any inputs in (1).

Let \(A\) be the zero-one incidence matrix of retained points versus **all** \(N\) lines, \(g=q^2-M\) rows. Define
\[
 \begin{gathered}
 n_p=\sum_i A_{pi},\quad d_i=q-\sum_p A_{pi},\quad
 b=AA^t,\quad m=A^tA,\\
 D_{pr}=(b_{pr}-1)_+\ (p\ne r),\qquad
 Y_{ij}=(m_{ij}-1)_+,\quad Z_{ij}=\mathbf1_{m_{ij}=0}\ (i\ne j).
 \end{gathered}
\]
Set the diagonals of \(D,Y,Z\) equal to zero. The matrix \(D\) is distinct from the optimum \(D(q)\). The quantities \(n_p,b_{pr}\) on retained points are unchanged. In particular \(q/2\le n_p\le2q,\ \sum D\le E\), and the maximum row sum of \(D\) is at most \(L\). Write \(X=\sum Y\). Double counting ordered choices of two distinct points and two distinct common lines gives
\[
 K=\sum_{p\ne r}b_{pr}(b_{pr}-1)
 =\sum_{i\ne j}m_{ij}(m_{ij}-1)
 =\|D\|_F^2+\sum D=\|Y\|_F^2+X . \tag{13}
\]
There is no assumption yet on the size of \(K\).

The erased flags total \(M(q-1)+o(q^2)\) by (9), and ordered distinct erased point pairs on single lines total at most \(M^2+E\) by (10). The initial line deficits sum to \(o(q^2)\) and every length is at most \(q\). Expanding the square of the total deficit on each line therefore gives
\[
 \sum_i d_i=M(q-1)+o(q^2),\quad
 \sum_i d_i^2=o(q^3),\quad
 \sum_i(d_i-M/q)^2=o(q^3). \tag{14}
\]
For the last two estimates we used \(M^2=o(q^3)\). This simplifies the proof at the particular threshold in (3).

## 5. A projection that respects reversal

Let \(S,S_p\) denote reversal matrices on lines and retained points. They are symmetric involutions, neither with fixed points, and \(AS=S_pA\). With identity matrices denoted by \(\mathrm{Id}\), define
\[
 T=(A-J/q)/\sqrt q,\qquad F=D/q,\qquad
 P=\left[(\mathrm{Id}_q-J_q/q)\otimes(\mathrm{Id}_q-J_q/q)\right]_{\rm retained}.
\]
The brackets mean restriction to the retained rows and columns. We have \(\|F\|_{\rm op}\le L/q=o(1)\). We keep the error involving \(\|F^2\|_F\) explicit.

### 5.1 The point Gram and its rounded margin space

Write \(\delta_p=n_p-(q-1)\). Then \(\sum|\delta_p|=o(q^2)\) and \(\sum\delta_p^2=o(q^3)\) by the cap. The matrix \(qP+(1-1/q)J\) has diagonal \(q-1\) and off-diagonal \(Q_{pr}\). After subtracting this model and \(D\) from \(AA^t\), the off-diagonal errors have magnitude at most one and absolute sum \(o(q^3)\) by (10). Centering gives
\[
 B=TT^t=P+F+o_F(\sqrt q), \tag{15}
\]
where \(o_F(t)\) denotes a matrix of Frobenius norm \(o(t)\). The extra centering correction is \(-(\delta\mathbf1^t+\mathbf1\delta^t)/q^2\), of the stated size.

On the full grid, the orthogonal complement of double centering consists of functions of the form \(u(a)+v(c)\). It has dimension \(2q-1\), split into \(q\) symmetric and \(q-1\) antisymmetric dimensions under reversal. Its projection has constant diagonal \(2/q-1/q^2\). Restrict an orthonormal basis matrix of these two parts to the retained points. The deleted squared mass is at most \(2M/q=o(q)\). On each part the Gram of the restricted basis is identity minus a positive semidefinite matrix, the two losses having total trace \(o(q)\). The two parts remain orthogonal by reversal invariance. Thus rounding the compressed margin projection at \(1/2\) loses \(o(q)\) dimensions and costs \(o(q)\) in squared Frobenius norm, since the eigenvalues lie in \([0,1]\) and the nonzero eigenvalues agree with those of the basis Gram. Taking the complementary projection \(P_1\) gives
\[
 \|P-P_1\|_F=o(\sqrt q),\quad
 \operatorname{rank}P_1=g-2q+1+o(q),\quad
 \operatorname{tr}(P_1S_p)=o(q).
\]
The last statement uses that reversal on the retained grid has trace zero. The matrix \(F_1=P_1FP_1\) differs from \(F\) by rank \(O(q)\) and operator norm \(o(1)\). Hence for \(B_0=P_1+F_1\),
\[
 \|B-B_0\|_F=o(\sqrt q),\qquad
 \|F_1^2\|_F\le\|F^2\|_F+o(\sqrt q). \tag{16}
\]
The second bound follows by expanding the difference of squares.

### 5.2 Transfer of dimensions to the lines

Let \(P_2\) project onto eigenvalues of \(B\) at least \(1/2\), and \(W\) onto eigenvalues of \(T^tT\) below \(1/2\). The spectrum of \(B_0\) is zero on the complement of \(P_1\) and \(1+o(1)\) on its range. For eigenbases \(u_i,v_j\) of \(B,B_0\), with eigenvalues \(\lambda_i,\mu_j\), respectively,
\[
 \sum_{ij}(\lambda_i-\mu_j)^2|\langle u_i,v_j\rangle|^2
 =\|B-B_0\|_F^2=o(q). \tag{17}
\]
This follows by expanding the square in the two bases. Choose the bases to respect reversal. A mismatch across \(1/2\) costs a fixed positive squared distance. Thus \(\|P_2-P_1\|_F^2=o(q)\), with ranks differing by \(o(q)\) in each reversal part. For \(\lambda_i<1/2\) or \(\lambda_i>2\), all comparisons cost at least a fixed multiple of \(\lambda_i^2\). It follows that
\[
 \sum_{\lambda_i<1/2}\lambda_i^2+\sum_{\lambda_i>2}\lambda_i^2=o(q).
\]
There are only \(O(q)\) small eigenvalues on the point side, so their sum is \(o(q)\) as well. Nonzero singular values pair between the two sides in each reversal part since \(TS=S_pT\). Subtracting the large dimensions from \(N=q^2-q\) on the line side, and using zero trace of line reversal, gives
\[
 WS=SW,\quad \operatorname{tr}W=M+q+o(q),\quad
 \operatorname{tr}(WS)=o(q),\quad \|TW\|_F^2=o(q). \tag{18}
\]


### 5.3 Inversion with the remainder still present

Let \(B^+,B_0^+\) be inverses on \(P_2,P_1\) respectively, zero elsewhere. Both have bounded operator norm. The identity
\[
 B^+-B_0^+
 =B^+(B_0-B)B_0^++B^+(\mathrm{Id}-P_1)-(\mathrm{Id}-P_2)B_0^+
\]
shows that the difference is \(o_F(\sqrt q)\) by (16) and the projection mismatch bound. On \(P_1\) the exact inverse is \(P_1-F_1+F_1^2B_0^+\). Thus
\[
 \|P_2[B^+-(\mathrm{Id}-F)]P_2\|_F
 \le O(\|F^2\|_F)+o(\sqrt q). \tag{19}
\]
Here \(P_2(\mathrm{Id}-P_1)\) is small in Frobenius norm. The compression is important since \(\mathrm{Id}-P_1\) by itself has rank of order \(q\).

To pass through \(T\) on both sides put \(U_*=B^+-(\mathrm{Id}-F)\). This operator is bounded. In the \(B\) eigenbasis the squared norm of \(T^tU_*T\) is
\[
 \sum_{ij}\lambda_i\lambda_j|\langle u_i,U_*u_j\rangle|^2 .
\]
For both eigenvalues in \([1/2,2]\) use (19). When one is above two and the other at most two, use bounded squared row and column norms of \(U_*\) and \(\sum_{\lambda_i>2}\lambda_i=o(q)\). With both above two use \(2\lambda_i\lambda_j\le\lambda_i^2+\lambda_j^2\) and (17). The remaining terms involving a low eigenvalue cost \(o(q)\) by its summed first-power bound. This needs no uniform operator bound on \(T\). Since \(\mathrm{Id}-W=T^tB^+T\), we obtain
\[
 W=\mathrm{Id}-T^tT+T^tFT+R_0,\qquad
 \|R_0\|_F\le O(\|F^2\|_F)+o(\sqrt q). \tag{20}
\]

There is a stronger estimate for two particular pairings. Write \(\langle U,V\rangle=\operatorname{tr}(U^tV)\). Directly from (20),
\[
 |\langle W,R_0\rangle|+|\langle WS,R_0\rangle|=o(q). \tag{21}
\]
Indeed \(W-\mathrm{Id}\) pairs to zero against both tests. For each test the other two terms cost at most \((1+\|F\|_{\rm op})\|TW\|_F^2\), by inserting the second \(W\) using \(W^2=W\) and \(WS=SW\), then applying Cauchy. Use (18). Estimating these pairings by the product of the two full Frobenius norms could lose the conclusion when \(M\) is much larger than \(q\).

## 6. Keeping the signs in the line count

Set \(\alpha=M/q^2,\ u_i=\alpha q-d_i\) and define
\[
 H=\frac{Z-\alpha J+\operatorname{diag}(1+d_i)}q,\qquad
 C_0=A^tDA/q^2,\qquad U=qC_0.
\]
In particular \(C_0\) is entrywise nonnegative. The exact expansion
\[
 T^tT=\frac1q\left[m-(1-\alpha)J-
                   (u\mathbf1^t+\mathbf1u^t)/q\right]
\]
has a last correction of rank at most two and norm \(o(\sqrt q)\) in Frobenius by (14). Dropping this correction gives \(H-Y/q\) for \(\mathrm{Id}-T^tT\).

Also \(A/\sqrt q=T+J/q^{3/2}\). In replacing \(T^tFT\) by \(C_0\), the constant term has Frobenius norm at most \(E/q^2=o(\sqrt q)\), and either mixed term has norm at most
\[
 \|T\|_{\rm op}\|D\mathbf1\|_2\sqrt N/q^{5/2}
 \le O(q^{1/4})\sqrt{LE}\sqrt N/q^{5/2}=o(\sqrt q).
\]
Here (15) bounds \(\|T\|_{\rm op}^2\le1+o(1)+o(\sqrt q)\), and the row sums of \(D\) are at most \(L\) with total at most \(E\). All changes have bounded rank, so their pairings with contractions cost \(o(q)\) by the sum of their singular values. Equations (20) and (21) become
\[
 \begin{split}
 W&=H-Y/q+C_0+R_1,\\
 \|R_1\|_F&\le O(\|F^2\|_F)+o(\sqrt q),\qquad
 |\langle W,R_1\rangle|+|\langle WS,R_1\rangle|=o(q).
 \end{split} \tag{22}
\]

By counting common points of different lines, and using (9) on retained points,
\[
 \sum Z=N(N-1)-\sum_p n_p(n_p-1)+X=Mq^2+q^3+X+o(q^3).
\]
Indeed the degree error costs \(O(q)\sum|\delta_p|=o(q^3)\), and the model term is \((q^2-M)(q-1)(q-2)\). The term \(\operatorname{diag}(1+d_i)\) has squared norm \(o(q^3)\) by (14), zero product with \(Z\) in the Frobenius pairing, and cross term \(-2\alpha\sum_i(1+d_i)=o(q^3)\) against the mean. Since \(\|Z-\alpha J\|_F^2=(1-2\alpha)\sum Z+\alpha^2N^2\), (12) gives
\[
 \|H\|_F^2=M+q+(1-2\alpha)X/q^2+o(q). \tag{23}
\]
The coefficient of \(X\) has been retained without assuming an upper bound on it.

Put \(V=W-H\). The contribution of \(-Y/q\) to \(\langle H,V\rangle\) is nonnegative because \(Y\) vanishes on the diagonal and on the support of \(Z\). The \(C_0\) contribution is at least \(-\alpha\sum C_0/q\ge-4ME/q^3=-o(q)\) by the degree cap and (12). For \(R_1\), write \(H=W-V\) and use (22). Expanding \(\|W\|_F^2=\operatorname{tr}W\) using (18) and (23) gives
\[
 (1-2\alpha)X/q^2+\|V\|_F^2
 \le 2\|V\|_F\|R_1\|_F+o(q). \tag{24}
\]
In particular \(\|V\|_F\le2\|R_1\|_F+o(\sqrt q)\). Since \(V=(U-Y)/q+R_1\), it follows that
\[
 w^2:=\|U-Y\|_F^2
 \le O\big(\operatorname{tr}(D^4)/q^2\big)+o(q^3)
 \le O\big((L/q)^2 K\big)+o(q^3). \tag{25}
\]
For the last inequality use \(\operatorname{tr}(D^4)\le\|D\|_{\rm op}^2\|D\|_F^2\le L^2 K\). Thus (25) holds **before** any assumption of small fourth trace.

## 7. From individual squared summands to simultaneous omissions

### 7.1 A finite estimate

For any zero-one matrix \(A\) with all row sums at least \(q/2\), use (13) and \(U=A^tDA/q\). If \(\max D_{pr}\le q/16\), then
\[
 K\le25\|U-Y\|_F^2. \tag{26}
\]
To see this, sum the squares of the individual nonnegative summands in each entry of \(U\), writing
\[
 B_{ij}^*=\sum_{p,r} A_{pi}A_{rj}(D_{pr}/q)^2.
\]
The degree bound implies
\[
 \sum_{ij}B_{ij}^*
 =\sum_{p,r}n_p n_r D_{pr}^2/q^2
 \ge\tfrac14\sum_{p,r}D_{pr}^2\ge K/8,
\]
because \((b-1)^2\ge b(b-1)/2\) for integer \(b\ge2\). On \(Y_{ij}=0\), including the diagonal, \(B_{ij}^*\le U_{ij}^2\), costing at most \(w^2\) in total. On \(Y_{ij}>0\), \(B_{ij}^*\le U_{ij}/16\). There are at most \(K\) such positions and \(\|Y\|_F^2\le K\) by (13). Thus
\[
 K/8\le w^2+\sqrt K(w+\sqrt K)/16.
\]
If \(K>0\) and \(w\le\sqrt K/5\), division by \(K\) gives \(1/8\le1/25+6/80=23/200<1/8\). This proves (26), also immediate at \(K=0\).

For our retained incidence, \(L/q\to0\), so (26) applies eventually. Combining with (25) and moving the vanishing multiple of \(K\) to the left gives
\[
 K=o(q^3),\quad X=o(q^3),\quad
 \operatorname{tr}(D^4)\le L^2K=o(q^5),\quad
 \|V\|_F+\|R_1\|_F=o(\sqrt q). \tag{27}
\]
This is where the small fourth trace is established.

### 7.2 The second trace

We now bound the number of ordered line pairs \(i,j\) for which line \(i\) misses both \(j\) and its reversal. First, before or after erasure,
\[
 \sum_i m_{i,\bar i}^2\le 4E+N. \tag{28}
\]
Indeed each ordered pair of distinct common points on \(i,\bar i\) gives a repeated word on two different lines. Its chosen input on the first line recovers the line and both points, so \(\sum_i m_{i,\bar i}(m_{i,\bar i}-1)\le2E\). Use \(v^2\le2v(v-1)\) for \(v\ge2\) and count the ones separately.

In \(\langle HS,V\rangle\), the \(C_0\) contribution has the same lower bound as before, and the \(R_1\) pairing is \(o(q)\) by \(HS=WS-VS\), (22) and (27). The possible cost of \(-Y/q\) is at most
\[
 \frac{X+\sum_i(1+d_i)m_{i,\bar i}}{q^2}=o(q)
\]
by Cauchy with (14), (27) and (28). Hence \(\langle HS,V\rangle\ge-o(q)\). Since \(S=S^t\), the two mixed terms in \(\langle W,WS\rangle\) agree. Using (18) and (27),
\[
 o(q)=\operatorname{tr}(WS)=\langle W,WS\rangle
       \ge\langle H,HS\rangle-o(q).
\]
Expanding the last pairing and dropping the nonnegative diagonal products against \(Z\) gives
\[
 \begin{split}
 q^2\langle H,HS\rangle
 &\ge \sum_{ij}Z_{ij}Z_{i,\bar j}-2\alpha\sum Z
       +\alpha^2N^2-2\alpha\sum_i(1+d_i)\\
 &=\sum_{ij}Z_{ij}Z_{i,\bar j}-M^2+o(q^3).
 \end{split}
\]
Here the last equality evaluates the lower bound by (12), (14), (23) and (27). Consequently
\[
 \sum_{ij} Z_{ij} Z_{i,\bar j}\le M^2+o(q^3)=o(q^3). \tag{29}
\]


### 7.3 Two disjoint counts from the original incidences

First count ordered pairs in each \(L_a\) of §4.2. Cauchy gives
\[
 \sum_a|L_a|^2\ge(\sum_a|L_a|)^2/q\ge q^3-o(q^3).
\]
Omit \(j=i,\bar i\), costing at most \(2N\). All diagonal points have been erased. The number of remaining pairs with a common retained point is at most the sum in (11), since members of \(L_a\) are distinct here. The same bound holds with \(j\) reversed by reversal closure of each group. Therefore at least \(q^3-o(q^3)\) pairs contribute to (29). **This already contradicts (29)** at the present erasure scale and proves (3).

For completeness, the original argument also accounts for a second, disjoint source of omissions. This checks that the \(M^2\) term on the right of (29) need not be supplied by the diagonal groups. Use only the pre-erasure sets \(S_i^0\) to define
\[
 G_i=\{p\in S_i^0\cap\mathcal D:
     p\ne\bar p,\ \bar p\notin S_i^0,
     b^0_{pt}=1\ \text{for every }t\in S_i^0\setminus\{p\}\}.
\]
Start with \(M(q-1)+o(q^2)\) erased flags. The diagonal points cost \(O(q^2)\) flags by (9). The mirror exclusion costs \(O(E+q^2)\) by (28) before erasure, since presence of a mirror places the point in the intersection with the reversed line. A repeated pair costs at most \(2E\) flags in total by (10), since \(b^0_{pt}\le2(b^0_{pt}-1)\) when \(b^0_{pt}\ge2\). Thus for \(g_*=\sum_i|G_i|\),
\[
 g_*\ge M(q-1)-O(E+q^2),\qquad
 \sum_i|G_i|(|G_i|-1)\ge g_*^2/N-g_*\ge M^2-o(q^3).
\]
For the last inequality use \(g_*^2\ge2M(q-1)g_*-M^2(q-1)^2\). The error \(O(M(E+q^2)/q)\) is \(o(q^3)\) by (12), as are \(M^2/q\) and \(g_*\). This argument works even if the displayed lower bound for \(g_*\) is negative.

For distinct \(p,r\in G_i\), the ordered pair identifies \(i\) uniquely, \(p\ne\bar r\), and \((p,r)\mapsto(p,\bar r)\) is injective. There are at most \(2Mq\) choices with \(Q_{p,\bar r}=0\), since \(p\) is erased and either coordinate equality fixes one coordinate of \(r\). Missing allowed pairs cost \(o(q^3)\) by (10). For every other choice take one original line \(j\) through \(p,\bar r\). The mirror exclusions give \(j\ne i,\bar i\). The unique-pair conditions at \(p,r\) give respectively
\[
 S_i^0\cap S_j^0=\{p\},\qquad S_i^0\cap S_{\bar j}^0=\{r\}.
\]
Both points are erased, so this is an omission counted by (29). These equalities recover \(p,r\) from \(i,j\), proving injectivity. These pairs shared no original diagonal point, whereas every pair in the first count did. The two counts together give \(M^2+q^3-o(q^3)\), again contradicting (29). This completes the loss proof.

## 8. Conditional consequences at small loss

The following are later candidate results. The archived self-review records the proof checks and outstanding dependencies. They play no role in (3). For this section revert to the oriented table and its simple vertical incidence with only point degrees above \(2q\) zeroed after suppression. Recompute \(K,X,D\) on this incidence. The additional erasures of §4.3 are absent. Define
\[
 C^h_{ab,cd}=C^v_{ac,bd}=(N_{abcd}-1)_+,\qquad
 L_{\rm lit}=\sum_\xi N_\xi(N_\xi-1)=\|C^h\|_F^2+E=\|C^v\|_F^2+E .
\]
Both symmetric matrices use all literal words, including diagonal entries. For any matrix \(C\) write \(\mathcal S_\epsilon(C)=\sum_{\sigma_j(C)\ge\epsilon q}\sigma_j(C)^2\), where \(\sigma_j\) are singular values.

* **Comparisons (205 and 403).** At \(E=o(q^3)\), 205 gives \(\Omega(q^3)\) ordered equal-word comparisons between inputs whose ordered row pairs \((x,z),(u,v)\) satisfy \(x\ne u,\ z\ne v\). Cross equalities are permitted. It uses the uncapped system and includes a separate count for identical output columns. In 403 some absolute \(\eta>0\) works for every sufficiently large \(q\) and all tables with \(E\le\eta q^3\), giving \(K+2X\ge(1+\eta)q^3\). Since \(2X\le K\le L_{\rm lit}\), this gives \(L_{\rm lit}\ge(1+\eta)q^3/2\) for the total comparison count.
* **Fourth traces (451 and 454).** Along sequences with \(E=o(q^3)\), for each fixed \(c>0\) the additional condition \(L_{\rm lit}\ge cE^2/q^2\) forces both \(\operatorname{tr}[(C^\sigma)^4]\gtrsim_c q^2 L_{\rm lit}\), \(\sigma=h,v\). The strengthening in 454 uses a weighted bound on reuse after restricting to lines of controlled weight. Its hypotheses leave open cases with two large traces or \(L_{\rm lit}=o(E^2/q^2)\).
* **Squared mass (462).** For fixed \(C_0,C_1>0\), some \(\epsilon>0\) works for all sufficiently large orders at \(E\le C_0q^{5/2}\) and \(L_{\rm lit}\le C_1q^3\), giving \(\mathcal S_\epsilon(C^h),\mathcal S_\epsilon(C^v)\ge\epsilon q^3\). A single large fourth trace does not imply this. The proof uses two different incidence comparisons.
* **Exceptional lines (468).** If \(E=o(q^3),\ K=O(q^3)\) and \(\mathcal S_\epsilon(D)=o(q^3)\) for every fixed \(\epsilon>0\), a reversal-stable set \(B\) of \(o(q^2)\) lines with complement \(G\) satisfies
\[
 K_{BB}\ge\tfrac52q^3+\tfrac32\sum_{G^2}Y-o(q^3),\qquad
 K_{BB}=\sum_{i,j\in B,\ i\ne j}m_{ij}(m_{ij}-1).
\]
  By the compressed transfer of 466, \(E=o(q^3)\) and \(L_{\rm lit}\le(5/2-\delta)q^3\) for fixed \(\delta>0\) force \(\mathcal S_\epsilon(C^v)\gtrsim_\delta q^3\) for some fixed \(\epsilon>0\) in the chosen orientation. These arguments do not establish the small-tail premise from \(E=o(q^3)\).

## 9. Proof map, limitations and roles

| Manuscript step | Evidence in the private notes | Output used next |
|---|---|---|
| §§1–2 | Contract, reset, trace-shift calculation and 03 | All-input reconstruction, (1), benchmark and endpoint quantifiers |
| §3 | 03 and 11 | Ordered repeats in one orientation, plus (7) in both orders |
| §4 | 11, 23, the group count of 63, 70 §1 and the cutoff of 72 | Absolute word errors, diagonal groups, degrees, reversal and erasure budget |
| §§5–6 | Grid model of 33 and 69 §§1–4 with 71 §1 | Quantitative inverse remainder, two direct trace tests and (25) |
| §7.1 | 72 and the finite estimate in the coordinator's REVIEW-72.md | Absorption of \(K\), then the fourth-trace bound |
| §§7.2–7.3 | 69 §4, 70 §3 and the second count from 68 | Upper and lower counts of simultaneous omissions |
| §8 | Selected later notes, audited separately | Conditional restrictions only |

**Limits of the affine argument.** The earlier affine review concerns binary fields of order \(q\ge4\) and rows \(g_i(y)=a_i y+b_i\) with \(a_i\ne0\). At the exact ceiling of \(q(q-1)-q/2+1\) distinct relative maps \(g_jg_i^{-1}\), the nonzero translation increments for the rows and for the inverse rows must each form an affine hyperplane avoiding zero. In that equality case the all-input deficit would be \((5q^3-7q^2)/2+q\). The rigidity argument and the obstruction at order eight do not decide existence at infinitely many orders, asymptotic near-equality or the behavior of noninvertible rows.

**Remaining gap.** The loss proof here uses the smallness of \(E/q^{5/2}\) in the agreement count, erasure budget and uncentering. It does not extend those estimates to \(E=o(q^3)\). A word with unbounded multiplicity can carry many comparisons per lost input, as the trace-shift example illustrates at every binary order.

The near-permutation conclusions in 418 already follow from 294 in first absolute deviation. They allow large squared spikes. The unsigned four-witness pattern in 424 can be prescribed conditionally by \(o(q)\) cell edits with \(o(q^3)\) disturbance, without securing the signed correlations or aggregate weight. The coordinator's selected-product letter model passes both large spectral tests but does not assign consistent native cells to the full system. These checks leave the repeated charges across actual words uncontrolled in the general case. The local branch is set aside. Neither a new construction nor a change of endpoints is asserted.

**Roles and verification.** The owner set the problem and directed the reassessment. The coordinator supplied the contract and controls, the earlier affine argument, the finite estimate based on 72 and the small-edit and letter-model challenges. The trace-shift benchmark is prior supplied work. The researcher on this thread developed the numbered arguments, reviewed the affine draft separately, and prepared this reconstruction and its self-review. The present review is by the author of the loss argument. Independent verification of (3), its lift and the later conditional claims remains outstanding. Drafts 469 and 470 are outside this proof.
