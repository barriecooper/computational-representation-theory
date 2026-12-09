# Composition of based presentation contractions

[Topic overview](README.md)

[Issue #86](https://github.com/barriecooper/computational-representation-theory/issues/86) · [Single-step formulas from PR #85](relative-jacobian-complexes.md#m2-maps-of-based-complexes)

## M1. Finite-sequence theorem

Let $A$ be a commutative ring with the boundary values and any fixed
reading value among its coefficients. For $0\le j\le n$ take an ordered
polynomial presentation $F_j\in A[y_j]^{q_j}$ on $m_j$ internal slots.
Include reading constraints in $F_j$ when they are held fixed. For a
reading retained as an observable, require all comparison maps to preserve
its value on solutions. Write $`X_j(C)=\{u\in C^{m_j}:F_j(u)=0\}`$ for each
commutative $A$-algebra $C$.

Allow the following steps, in either direction, with ordered blocks:

1. Append $w-a(y)$ and the fresh slots $w$, pulling the old rows and
   reading back by projection.
2. Replace $F$ by $UF$ with supplied polynomial matrices $U,V$ and
   $UV=VU=1$ in the ambient polynomial ring.
3. Eliminate a block $E(y,w)$ from $(G,E)$ using a supplied polynomial
   $a(y)$. Require $E(u,v)=0$ if and only if $v=a(u)$ in every
   $A$-algebra. The reduced rows and reading are obtained by substitution,
   with the ordered rows $E$ occupying the pivot block. At the chosen
   evaluation require $E_w$ to have a supplied two-sided inverse.

The graph and projection are inverse on solutions in steps 1 and 3, and the
identity on coordinates is inverse to itself in step 2 because
$F=V(UF)$. These maps preserve the boundary and commute with every
$A$-algebra map by polynomial evaluation. Composing gives mutually
inverse natural maps between the endpoint solution functors, including
the empty sequence. A sufficient certificate for the graph condition
in step 3 is $E(y,a(y))=0$ together with a polynomial matrix $W$ with
$w-a(y)=WE(y,w)$. All statements also apply over a chosen localized
coefficient ring when the hypotheses hold there, for algebras over that
ring.

Take a commutative $A$-algebra $B$ and compatible points $u_j\in X_j(B)$.
Use column vectors and let
$C_j=[B^{m_j}\xrightarrow{d_j}B^{q_j}]$ in cochain degrees zero and one,
where $d_j$ is the evaluated internal Jacobian. Take all derivative,
substitution and inverse programs as supplied data with the stated
correctness. Differentiating $UF$ at the point gives $U_Bd$ since $F=0$.
In step 3 write the evaluated blocks as $(A_0,M;N,L)$, with $K=L^{-1}$.
Differentiating the identity $E(y,a(y))=0$ gives $N+L D a=0$, so
$D a=-KN$ and the reduced Jacobian is $A_0-MKN$.
The linear block contraction only needs the pivot inverse at $B$. The
graph condition provides the separate assertion about polynomial solutions.

## M2. Composition, signed ranks and specialization

For a split contraction $C\to D$ take chain maps $p:C\to D$,
$i:D\to C$ with $pi=1_D$, and $H:C^1\to C^0$ with
$i^0p^0+Hd_C=1_{C^0}$ and $i^1p^1+d_CH=1_{C^1}$. For successive
contractions with these orientations, set

```math
p=p_2p_1,\qquad i=i_1i_2,\qquad H=H_1+i_1^0H_2p_1^1 .
```

The chain equations transport the second homotopy through $i_1,p_1$.
In each degree the two terms of the homotopy give
$1-i_1p_1+i_1(1-i_2p_2)p_1=1-ip$.
Identity matrices with zero homotopy give the unit. Three steps yield
$H_1+i_1^0H_2p_1^1+i_1^0i_2^0H_3p_2^1p_1^1$ with either bracketing.
Associativity and the units make all bracketings of a finite oriented
sequence agree.

For a sequence traversed in presentation order, some steps may run in
the opposite direction to their contractions. In that case use chain maps
$f_j:C_{j-1}\to C_j, g_j:C_j\to C_{j-1}$ and homotopies $h_j,k_j$
for $1-g_j f_j, 1-f_j g_j$, respectively. Take
$(f_j,g_j,h_j,k_j)=(p,i,H,0)$ in contraction order and $(i,p,0,H)$
in reverse order. After two steps $f=f_2 f_1, g=g_1 g_2$, and the
endpoint homotopies are

```math
h=h_1+g_1^0 h_2 f_1^1,\qquad k=k_2+f_2^0 k_1 g_2^1.
```

The identity $1-gf=(1-g_1f_1)+g_1(1-g_2f_2)f_1$ and the corresponding
target identity verify both homotopies in both degrees. Expanding either
bracketing gives the same three terms for each homotopy, and inserting
an identity contributes zero. Induction gives a coherent endpoint
homotopy equivalence for any signed sequence.

Let $\epsilon_j$ be $+r_j$ for an addition of $r_j$ slots, $-r_j$
for an elimination, and zero for a row change. Then
$m_n-m_0=q_n-q_0=\sum_j\epsilon_j$ as integer differences of slot
counts, since each change is made to both terms. Over any residue field
of $B$, the differential ranks have the same signed difference.
Indeed the source change $(u,v)\mapsto(u,v+KNu)$ and target change
$(f,g)\mapsto(f-MKg,g)$ split the Schur matrix into the reduced block
and the invertible $L$. The append case has $M=0,N=-D a,L=1$, and
row changes multiply by an invertible matrix. This also proves the rank
formula after any specialization to a field.

For every unital ring map $B\to B'$, with the induced $A$-algebra
structure, extend scalars on the free modules using their fixed bases.
Matrix products are finite sums and the ring map preserves the sums,
products, zeros and ones. Thus the mapped identities give the same split
contractions, composites and endpoint homotopies over $B'$; no
flatness hypothesis enters. Mapped inverses are inverses wherever the
original matrices and their inverses are defined.

## M3. Checked block instances

In [PresentationContraction.lean](../../../lean/CRT/Transformations/PresentationContraction.lean),
`Contraction` is indexed by two rectangular matrices. Coordinate types are
finite with decidable equality. Ordered presentations can use `Fin`
and ordered concatenation can use sum types. The following three
constructors each verify the six chain, split and homotopy equations.

| Constructor | Differential and maps |
| --- | --- |
| `append` | The large differential is $(d,0;-D,1)$ and the small differential is $d$. The degree-zero inclusion is $u\mapsto(u,Du)$. The degree-one inclusion appends zero. Both projections select the first block and $H(f,g)=(0,g)$. |
| `rowChange` | The large differential is $Ud$ and the small differential is $d$. Degree zero uses identity maps, degree one uses $U,V$, and $H=0$. For the presentation theorem take equal row index types. |
| `schur` | The large differential is $(A_0,M;N,L)$ and the small differential is $A_0-M(KN)$. Inclusion sends $u\mapsto(u,-KNu)$ and $f\mapsto(f,0)$. Projection sends $(u,v)\mapsto u$ and $(f,g)\mapsto f-MKg$. Homotopy sends $(f,g)\mapsto(0,Kg)$. |

## M4. Supplied schedules

Fix the ring of arithmetic and count additions/subtractions,
multiplications and divisions separately as a triple. Constants, wire
selection, copying and unary negation are free. A division instruction
requires a supplied admissibility certificate and an inverse available
on its stated domain. Multiplication by an already available inverse
entry is counted as a multiplication. Report representation evaluation
(residuals, reading, differential application), transport (nonlinear
comparison, chain maps and homotopies), and preparation (evaluated
matrix entries, substitution coefficients, inverse entries) separately.
A preparation shared across applications is scheduled once and recorded
with its reuse assumptions. A schedule specialized along a ring map
needs the inverse certificates to persist on the new domain.

For a fixed component of $p$ or $i$, concatenate the corresponding
step programs in application order and identify their intermediate
wires. Do the same for the nonlinear maps, using the full coordinate
tuple of the intervening presentation. The operation triple of this
concatenation is the sum of the triples of the included programs. For
dimension $m_0$ in degree zero of the source, evaluation of the
two-step homotopy has a schedule with triple

```math
c(H_1)+c(p_1^1)+c(H_2)+c(i_1^0)+(m_0,0,0).
```

This executes both branches on the supplied input and sums their
outputs coordinatewise. Known zero branches and shared wires can
reduce the bound. The intermediate lengths in the transported branch
are $q_1,m_1,m_0$. The component count for a dense $a\times b$
matvec with prepared entries is $(a\max(b-1,0),ab,0)$, including
empty dimensions.

For $n\ge1$, evaluate the expanded oriented homotopy by first keeping
the prefix states $x_0=x, x_j=p_j^1x_{j-1}$ for $1\le j<n$. Compute
$z_{n-1}=H_n x_{n-1}$, then compute
$z_{j-1}=H_j x_{j-1}+i_j^0 z_j$ for $j=n-1,\ldots,1$. The output is
$z_0$. Expanding this recurrence gives precisely the composite homotopy
by distributivity. Each $H_j$ is called once, and each $p_j^1,i_j^0$
for $j<n$ once, with $\sum_{j=1}^{n-1}m_{j-1}$ coordinate additions.
For the mixed case apply the same recurrence to the source homotopy
using $h_j,f_j^1,g_j^0$, and to the target homotopy in reverse order
using $k_j,g_j^1,f_j^0$, with the endpoint dimensions reversed.
The empty sequence uses identity wires and a zero homotopy.
These are exact counts for the described concatenations with declared
subprogram costs, and upper bounds on the operations sufficient for
transport. Shared subcomputations can permit cheaper schedules.

**Append and eliminate.** Over $A=\mathbb Z[x]$, start with $y-x=0$
and reading $y$, append $z-y^2=0$, then eliminate $z$ by $z=y^2$.
At the section $y=x,z=x^2$, the differential sends
$(u,v)\mapsto(u,v-2xu)$. The ranks are $(1,1)\to(2,2)\to(1,1)$,
and the differential ranks over every residue field are $1,2,1$.
The nonlinear forward concatenation costs $(0,1,0)$ for the square,
followed by selection. With $2x$ supplied, the appended differential
costs $(1,1,0)$, inclusion in degree zero costs $(0,1,0)$, and
projection, homotopy and degree-one inclusion use only selection,
copying and zero. Preparing $2x$ as $x+x$ costs $(1,0,0)$.
Both endpoint maps simplify to the identity and the endpoint homotopies
are zero. The intermediate contraction still has $H(f,g)=(0,g)$.

**Nonunit specialization.** Over $A=\mathbb C[t]$ use $tu=0$ and
$u=0$, the point $u=0$, and reading from the boundary alone. The row
comparison and its inverse are $t,t^{-1}$ over $A[t^{-1}]$.
Each dense scalar application uses one multiplication with its entry
supplied. The quotient map $A\to A/(t)$ cannot extend to $A[t^{-1}]$
because it would send a unit to zero in a nonzero ring. At $t=0$ the
differentials are zero and identity, with rank zero and one and distinct
cohomology. The specialized nonlinear solution functors are the
affine line and the section point. Appending $z-u^2$ contracts over
$A$ and specializes across $t=0$ because its pivot is $1$.
This control separates an everywhere-defined contraction from a
comparison defined over the puncture.

## M5. Statement and evidence

| Result | Evidence and status |
| --- | --- |
| Based identity, composition, both homotopy degrees and associativity | Lean `refl`, `trans`, `refl_trans`, `trans_refl`, `trans_assoc`. |
| Ring-map transport and compatibility with identities and composition | Lean `map`, `map_refl`, `map_trans`. Identification with scalar extension in fixed bases is argued above. |
| Append, row change and Schur pivot | Lean constructors in M3. Correspondence to evaluated Jacobians in M1 is proved in prose. |
| Signed append and elimination slot changes in each degree | Lean `block_slot_changes`. Telescoping and differential ranks over fields are argued in M2. |
| Schedule concatenation and coordinate addition counts | Lean `ChargedOperation.counts_append`, `counts_output_sum`. The instruction lists record the charged operations after erasing operands and free instructions. |
| Mixed sequences, differential ranks, solution functors, schedule semantics, full budgets and controls | Reviewed mathematical arguments in M1, M2 and M4. |

The researcher accepted the checked matrix certificate and reviewed prose.
[Review](https://github.com/barriecooper/computational-representation-theory/pull/87#issuecomment-7344521227) · [Acceptance](https://github.com/barriecooper/computational-representation-theory/issues/86#issuecomment-7344599900) The polynomial comparison assumes
supplied programs and identities throughout. General implicit solving,
automatic differentiation, and intrinsic optimality are outside the
theorem.

[Issue #88](https://github.com/barriecooper/computational-representation-theory/issues/88) studies [resource budgets for witnessed polynomial presentation equivalence](witnessed-presentation-equivalence.md), using these contractions as elementary comparisons.
