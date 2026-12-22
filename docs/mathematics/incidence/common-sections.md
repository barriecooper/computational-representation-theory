# When do separate lifts agree?

For the [successive defect sequence](interface-defect.md#which-decompositions-respect-the-action), even testing **every element** of the action algebra misses a joint obstruction. Where the observer looks is decisive. Ordered rooted substitutions force a split for reachable observations. Internal observations allow failure on the very same ports once gains are tied.

For a computational application, [charged residuals](feedback.md#when-must-the-choice-be-linear) give an exact sequence whose common section selects one concrete state per residual, linearly in quotient coordinates.

## One correction for the family

Write $0→N→E→Q→0$ for an exact sequence over a field, with inclusion $j$, projection $p$ and compatible generator actions $N_i,E_i,Q_i$. Choose a linear section $s$. Define

$$
j d_i=E_i s-s Q_i,\qquad (D h)_i=N_i h-h Q_i.
$$

Exactness gives unique factorization, and every section is $s+jh$. Its error is $d+Dh$. Thus $[d]$ in the cokernel of **one** $D$ is canonical and vanishes exactly for a common section. Independent corrections per row lose the constraint. Intertwining survives addition, multiplication, scalars and identity, so this tests the whole generated unital algebra. Finite group averaging still applies when the group order is invertible.

For the paired algebra generated inside $\mathrm{End}(E)×\mathrm{End}(Q)$, the discrepancy is linear and satisfies
$d(ab)=N(a)d(b)+d(a)Q(b)$.
It already respects every relation in that algebra. Under a commuting map of sequences $(n,m,r)$ the errors $nd$ and $d'r$ differ by the mixed boundary of the factor of $ms-s'r$ through $j'$. This includes changes of basis. Over the complex numbers with finite-dimensional kernel, separate splitting is equivalent to depth reflection for each generated element. Its section then works for all polynomials in that element.

### Comparison with extensions (paper argument)

Fix a presentation $A=k⟨X_i⟩/J$ and endpoint modules. In coordinates $N⊕Q$ use triangular generator matrices with diagonal blocks $N_i,Q_i$ and upper right block $d_i$. Multiplication gives the product rule above, uniquely extending the assignment to words and then linearly. Such matrices define an extension over $A$ exactly when the upper right block vanishes on $J$, since the diagonal blocks already do. Checking relation generators suffices by the product rule. Every boundary passes this test by conjugation of the diagonal action.

Every extension admits these coordinates by vector space splitting. An isomorphism fixing the ends is precisely a shear $(n,q)↦(n+hq,q)$, intertwining exactly when the old error minus the new is $Dh$. Pullback along the diagonal of $Q$ puts two errors side by side and pushout by addition on $N$ adds them. Pushout by a scalar scales the error. This identifies Yoneda $\mathrm{Ext}^1_A(Q,N)$ with the **relation-compatible subspace modulo boundaries** inside the ambient cokernel. For example the relation $X=0$ forces zero error even though trivial endpoint actions give $D=0$. The checked represented product rule and naturality do not require a formal Yoneda construction.

[Ordered repairs](summands.md#ordered-repairs-for-a-marked-extension) separates this class by kernel and quotient summands, with a separate metric hypothesis for price.

## A certificate invisible to single operators

On $(x,y,z,u,v,t)$ over $ℂ$, project to $t$. Only the $u,v$ rows of $P,Q$ are nonzero, respectively $(x,y+t)$ and $(y,z)$. All pair products vanish. Each algebra element is $cI+aP+bQ$ with quotient action $cI$. Lift one with $t=1$, all other entries zero except

* for $b≠0$, take $z=-a/b$ (including $a=0$),
* for $b=0$, take $y=-1$ (including the scalar case).

The radical combination kills that lift. Yet $(Pw)_v-(Qw)_u=t$ annihilates every correction and evaluates to one on the unit lift. This single functional certifies the joint failure.

## Which actions come from ports?

For a well-founded decorated diagram with fixed base and equivariant slot injection, follow an ordered operand path from a fixed output. Induction fixes every reachable vertex. If the observer depends only on these vertices, pullback leaves the solved observation unchanged. The difference of slot states then lies in the response kernel, so its policy difference disappears in the defect quotient. Both defect actions are trivial and a common section exists. In particular a fully reachable diagram cannot supply this example.

Use instead the explicit **internal** observer reading all gate signals. Index copies of a repeated-input gate $k x^2$ by a tag in $\{1,P,Q,0\}$ and one of six coordinates. Nonidentity tag products are zero. Each gate has its own input. The six ordered roots are the zero-tag gates, so precisely that tag's gates and inputs are reachable. Right multiplication of tags preserves roots, labels and ordered operands. Pullback reverses composition. At input and gain one the compatible gate value is one. Vary only gate gains. Solving the linearized equations with inputs fixed returns exactly the gain table at the observer.

* **Free gains.** Test the six-coordinate table's last coordinate at every tag, then the whole table. Inserting those last coordinates with zeros elsewhere commutes with translation and splits the sequence.
* **Tied gains.** Inject $w$ as $(w,Pw,Qw,0)$. Evaluation at identity recovers $w$, and translation by $i$ gives the table of $iw$. Thus pullback determines the slot action uniquely. The first test restricts to $(t,0,0,0)$, identified with its scalar coordinate, and the second reads the whole tied slot in identity coordinates. The free insertion need not respect the ties. The detected response and the two tests identify the middle and first defects with the pencil and its quotient, intertwining both generators.

More generally the slot comparison uses a split slot map $r$, response kernel contained in $\ker r$, and tests $pr,r$ for a split projection $p$ with compatible actions. Passing to defects therefore retains exactly these slot coordinates. The obstruction belongs to the marked observer, invariant slot space and filtration together. The diagram alone supplies translations. The tied perturbations are invisible at the roots.

## Prediction under elimination

The [recorded prediction](https://github.com/barriecooper/computational-representation-theory/issues/320#issuecomment-7785998939) survives restoration of internal variables. The full linearized polynomial system observes $(Jx+Bu,Ox)$ for internal correction $x$ and slots $u$. Internal invertibility gives $x=-J^{-1}Bu$ at zero residual. Pullback acts on residual rows as well as vertices by Jacobian compatibility. With slot-only policies and matching slot actions, elimination identifies both defect spaces and intertwines their projection and actions. Separate success and joint failure therefore hold for the full system too. This transfer concerns linearized equations. It implies no nonlinear lifting or all-witness bound.

## How much joint error remains?

Encode the family in a finite-dimensional inner product space by a linear map $C$. Subtract the orthogonal projection of $Cd$ onto $\mathrm{im}(CD)$. The residual is attained because the projected part has a preimage. Pythagoras gives the exact excess squared error of any other section. For injective $C$ the minimum is zero exactly at splitting.

For positive weights $a,b$ on the two generator errors at a unit lift, completing the square gives

$$
a|x|^2+b|z|^2+(a+b)|y+a/(a+b)|^2+ab/(a+b).
$$

The minimum is $ab/(a+b)$ at $x=z=0$, $y=-a/(a+b)$. Thus replacing $P$ by $2P$ with unit weights changes the price from $1/2$ to $4/5$ while preserving the algebra and common-section test. This numerical comparison follows directly from the checked weighted formula. Transporting a price also requires compatible metrics. It measures no execution cost.

[Lean statements and source map](../../../lean/statements/incidence.md#common-sections)
