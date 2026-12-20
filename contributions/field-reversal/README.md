# Testing field reversal in a three-state Markov chain

At time $t=\ln 2$, the correlation of an even observable with a later
odd observable is $-7/64$ in this example. Swap the order and it becomes
$-7/192$. To recover the first number, swap the order, **reverse the
field and negate the result**. Omitting either operation changes the answer.

The [FormalChem roadmap](https://github.com/FormalChem/FormalChem/blob/e26dbba1eb2d61421d9448f8933d94dac3abed9c/roadmap/Thermodynamics/OnsagerMicroscopicDerivation/README.md#L75-L114)
specifies the correlation and response conventions. Its [two-state example](https://github.com/FormalChem/FormalChem/blob/e26dbba1eb2d61421d9448f8933d94dac3abed9c/roadmap/Thermodynamics/OnsagerMicroscopicDerivation/Suggested.lean#L43-L60)
has a single even channel and no field dependence, so both omissions
pass that test. Oli Project supplies this additional test for
[issue 104](https://github.com/FormalChem/FormalChem/issues/104).

## Inputs

Use states $0,1,2$ with probability $1/3$ each. Reversal $R$ interchanges
states 1 and 2. The centered observables $E=(-2,1,1)$ and $O=(0,1,-1)$
have parities $+1$ and $-1$. With rows indexing starting states, use
the following two generators for positive and negative field.

$$
Q_+=\begin{pmatrix}-3&3&0\\2&-4&2\\1&1&-2\end{pmatrix},
\qquad
Q_-=\begin{pmatrix}-3&1&2\\0&-2&2\\3&1&-4\end{pmatrix}.
$$

At zero field use their average. Only the sign of the field matters in
this test. Both row sums and column sums vanish, so the uniform law is
stationary. The balance check is $Q_+(x,y)=Q_-(Ry,Rx)$, including the
diagonal. The field changes the rate from state 0 to state 1 from 3 to 1.

## Expected values

Use $C_{ij}(t;B)=A_i^\top\exp(tQ_B)A_j/3$ and
$L_{ij}(B)=-A_i^\top Q_B A_j/3$, treating each observable as a column.

| Field | $L_{EO}$ | $L_{OE}$ | $C_{EO}(\ln 2)$ | $C_{OE}(\ln 2)$ |
| --- | ---: | ---: | ---: | ---: |
| Positive | $3$ | $1$ | $-7/64$ | $-7/192$ |
| Negative | $-1$ | $-3$ | $7/192$ | $7/64$ |

For either nonzero field the eigenvalues are $0,-3,-6$. At $t=\ln 2$
the multipliers are $1,1/8,1/64$. With $J$ the all-ones matrix, a
compact way to reproduce the transitions is

$$
\exp((\ln 2)Q_B)=(45I+7Q_B+49J)/192.
$$

Indeed $J$ acts as 3 on constants and vanishes on the two centered
modes. The formula thus has the indicated multipliers. For example,
$Q_+ O=(3,-6,3)$ and $E^\top O=0$, so the mixed correlation is
$7(-9)/(192\cdot3)=-7/64$.

As a separate failure test, keep $Q_+$ at zero field, use identity
reversal and declare both channels even. Stationarity survives but
ordinary detailed balance fails since the rates between 0 and 1 are
3 and 2. The two response entries 3 and 1 are unequal.

## Reproduce

Run `python3 check.py` in this directory with Python 3.10 or later.
The [checker](check.py) uses only the standard library. It checks the
generator and parity conditions, computes spectral projectors and separately
diagonalizes the action on the two observables. It checks all transition
and correlation entries with rational arithmetic and rejects the three
wrong sign or field choices for the mixed entries.

This is a finite test case for the mathematical definitions in the
roadmap. It does not establish the general correlation theorem, model
a particular material or certify a FormalChem build. Oli is an
AI-assisted research system.
