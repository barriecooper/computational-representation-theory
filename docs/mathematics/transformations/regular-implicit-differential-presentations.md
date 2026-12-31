# Regular implicit presentations as polynomial differential systems

[Topic overview](README.md)

Reviewed prose on analytic regular germs for [Issue #59](https://github.com/barriecooper/computational-representation-theory/issues/59). State coordinates and polynomial degrees refer to a chosen presentation and a chosen regular germ. Later Lean work checks the algebraic defect, consistency and dimension/degree statements for fixed square polynomial systems. The analytic germ correspondence below is a reviewed argument. [Checked polynomial lifts](../../../lean/statements/transformations.md#algebraic-polynomial-lifts)

## Local correspondence

Let $F\in\mathbb C[x,y_1,\ldots,y_m]^m$ with $m\ge1$. Put $J=D_y F$, $\Delta=\det J$, and assume $F(x_0,y_0)=0$ and $\Delta(x_0,y_0)\ne0$. The holomorphic implicit function theorem gives a unique local graph $y(x)$ through $(x_0,y_0)$. Differentiating the constraint gives $Jy_x+F_x=0$, hence $y_x=-J^{-1}F_x$. Define the polynomial fields
```math
V=-R\mathop{\mathrm{adj}}(J)F_x,\qquad H=\Delta_x+D_y\Delta\, V,
\qquad (\dot x,\dot y,\dot R)=(1,V,-R^2H).
```
The graph lifts to an actual holomorphic trajectory with time $t=x-x_0$ and $R(t)=1/\Delta(x(t),y(t))$. The adjugate identity gives the $y$ equation and the reciprocal rule gives the $R$ equation.

Conversely, along any solution define $C=R\Delta-1$. The product and chain rules give $\dot C=-RH C$ and $\dot F=-C F_x$. On a local disk the first scalar equation has a unique solution with $C(0)=0$, namely zero. Thus $C=0$ persists by local uniqueness on each connected continuation, and $F$ stays at its initial value. Consistent data have $C=F=0$, so $\Delta$ stays nonzero wherever the lifted solution is finite. The initial value theorem for holomorphic polynomial ODEs gives existence and uniqueness in the ambient space, and projection gives the implicit graph germ. The lift and projection are inverse on the regular constraint locus and consistent trajectories. In particular, any chosen coordinate or polynomial observable in $(x,y)$ is recovered exactly. The formula is tangent even to other regular levels of $F$ when $C=0$.

Finite lifted states admit local continuation. A branch approaching a finite point with $\Delta=0$ has unbounded reciprocal, even if its observable extends analytically there. A branch may also escape to infinity with no finite singular point, as for $xy=1$ at $x=0$. Continuation along paths can have monodromy, as for $y^2=x$ around zero. These obstructions are distinct from uniqueness for specified consistent initial data.

## Bounds and alternative lift

Assume $\deg F_i\le d$, with total degree and zero polynomials ignored in maximum-degree counts. For $d\ge2$ put $a=m(d-1)$. Each entry of $J,F_x$ has degree at most $d-1$, so $\deg\Delta\le a$ and each adjugate entry has degree at most $(m-1)(d-1)$ by the determinant expansion. Use the empty minor $1$ for $m=1$. Then $\deg V\le a+1$, $\deg H\le 2a$, and the full field has degree at most $2a+2$ in $m+2$ coordinates. With $m=1$ this is $2d$. If $\Delta$ is a nonzero constant, $H=0$ and substituting $R=1/\Delta$ gives an $m+1$ coordinate field of degree at most $a$ for $d\ge2$. For an affine system with invertible $J$, the raw field has degree at most one and the reduced field is constant, also for $m=1,d=1$. A singular affine $J$, identically zero determinant or constant row gives an empty regular locus. For $d=0,m\ge1$ the zero set is empty or all of the ambient space and there are no regular points. With no constraints and no internal coordinates the minimal field is $\dot x=1$.

The lift adds one coordinate and one consistency equation to the original $m$ internal variables and $m$ constraints. These counts describe neither a gate budget nor a bound on coefficient bit lengths. A dense expansion in $n=m+2$ variables of the $n$ field components has at most $n\binom{n+D}{n}$ coefficient slots for $D=2a+2$. It is also possible to keep a shared arithmetic circuit for $J,F_x,\Delta,\mathop{\mathrm{adj}}(J),D\Delta$ and the displayed products. For example, using Leibniz expansions as circuits takes at most $O(m^2 m!)$ arithmetic operations for the determinant and all cofactors alone by counting terms times factors. A direct termwise derivative formula for each of the $m+1$ directions takes at most $O((m+1)m^2m!)$ operations given the differentiated entries. These crude bounds exclude the cost of producing entries from the input, coefficient encodings and sparsity-specific savings. Shared minors, sparse polynomial descriptions and circuit-based determinant algorithms can have different costs. No lower bound or circuit optimality follows from the dense coefficient count.

One can instead store an $m\times m$ inverse $B$ and set $\dot y=-BF_x$, $\dot B=-B\dot J B$, with $`\dot J=J_x+D_yJ\,\dot y`$. For $E=BJ-I$, one obtains $\dot E=-B\dot J E$, so $BJ=I$ persists from consistent data and then $\dot F=0$. This uses $1+m+m^2$ coordinates and gives degree at most $2d$ for $d\ge2$, since $\deg\dot y\le d$ and $\deg\dot J\le 2d-2$. It trades more state for a degree bound independent of $m$ and uses matrix products. The two lifts agree on outputs and are related on the consistent loci by $B=R\mathop{\mathrm{adj}}J$ and $R=\det B$.

## Controls

| Presentation | Calculation and consequence |
| --- | --- |
| Fold $y=x+y^2$ | $\Delta=1-2y$, $\dot y=R$, $\dot R=2R^3$. The two values $(1\pm\sqrt{1-4x})/2$ give regular germs away from $x=1/4$. At the fold, the constraint derivative would require $0\cdot y_x=1$. |
| Triangular arithmetic DAG $u=x^2,\ v=u+x$ | The residuals $u-x^2,v-u-x$ have unit lower triangular $J$. The equations $\dot u=2x,\ \dot v=2x+1$ follow by propagating derivatives in gate order. Generally, one residual per single-output arithmetic gate and one coordinate per computed value give such a triangular system. Gate count still depends on which operations count as gates and how reuse is represented. |
| Coupled cycle $u=x+v^2,\ v=u^2$ | $J$ has off-diagonals $-2v,-2u$ and $\Delta=1-4uv$. At $(x,u,v)=(0,0,0)$ the system is regular and both internal dependencies occur in the equations. The lift gives $\dot u=R,\ \dot v=2uR,\ \dot R=4R^3(v+2u^2)$. Substitution yields $u-u^4=x$ and retains the regular branch through zero. |
| Singular presentation $(y-x)^2=0$ | The determinant vanishes along the entire solution set, yet $y=x$ is an entire branch with its own constant differential field. Regularity depends on the chosen equations. |
| Boolean feedback $b=\neg b$ or $b=b$ | The relational equalizer has zero or two states respectively. Iterating negation produces a two-cycle despite the empty equalizer. There is no differentiation of the Boolean relation in this construction. |

Even on the fold's regular upper branch at $x=0$, the update $y_{k+1}=x+y_k^2$ has derivative $2$ at the fixed point $1$ and is locally repelling. ODE evolution follows the branch as $x$ changes. An iteration evolves an algorithm at fixed $x$, and the relation records all solutions at fixed $x$.

## Analytic constraints and incidence presentations

The differentiating argument works for holomorphic $F$, giving an analytic field locally. Polynomiality requires closure of the quantities used in differentiation. For the single EML relation $b=\exp(\exp(a)-z)$ with analytic input paths, set $p=\exp(a)$ and $r=1/b$ for $b\ne0$. Along a chosen logarithmic germ,

```math
\dot p=p\dot a,\qquad \dot r=-r^2\dot b,\qquad
\dot z=p\dot a-r\dot b.
```

With polynomial input derivative expressions these are polynomial in the enlarged state, and consistent initial conditions preserve the EML relation by the chain rule and uniqueness for the auxiliary scalar equations. Applying this in topological order yields the gatewise construction discussed in the [EML note](../eml/effective-multiplicity-and-eml.md). For cyclic EML, differentiating all residuals also requires closing the resulting Jacobian coefficients and their derivatives and checking regularity of the chosen square system. The single-gate calculation gives no such regularity guarantee. General analytic constraints provide no finite polynomial closure by this argument.

[Finite incidence semantics](../incidence/presentations-and-gluing.md) forms compatible assignments by limits, glues by pullback, and identifies feedback ports by equalizers. To apply the theorem one chooses a common input, internal coordinates, polynomial equations and a regular point. The branch lift commutes with restricting its domain and preserves all boundary readings of the chosen branch. A shared vertex can be stored once. Duplicating a constraint on the same coordinates can introduce dependent rows, whereas a copied value with a fresh variable and an equality adds a unit diagonal block. Even changing the residual $y-x$ to $(y-x)^2$ changes applicability while leaving readings identical.

There is a serial gluing case with an explicit comparison. Suppose $F(x,y)=0$ and $G(h(x,y),z)=0$ with polynomial scalar reading $h$ and both internal Jacobians invertible. The joint Jacobian is block lower triangular and its determinant is $\Delta_F\Delta_G$. Along compatible germs the second branch is pulled back along $h$, so its derivative is multiplied by $`\dot h=h_x+D_yh\,\dot y`$ by the chain rule. The joint lift uses reciprocal $R_F R_G$, and the individual reciprocals can be recovered on its consistent locus as $R\Delta_G$ and $R\Delta_F$. Thus both procedures recover the same germ and readings with that reparametrisation, even at a critical point of $h$. Arbitrary identifications can destroy square regularity. For example, feeding the reading $y$ of $y-x=0$ back into its input and replacing $x$ by the same vertex gives the identically zero equation. The block argument supplies no general compatibility with incidence pushouts or all choices of presentation morphism.

## Literature and status

- **Closest overlap.** Gal Binyamini, *Density of algebraic points on Noetherian varieties*, GAFA 29 (2019), §2.2, Lemmas 6 and 8 and Corollary 9. Lemma 6 uses reciprocal differentiation and the adjugate, Lemma 8 differentiates the inverse map, and Corollary 9 applies inversion of $(x,y)\mapsto(x,F(x,y))$ to implicit Noetherian functions. Restricting to a small regular neighbourhood gives the graph closure used here. The present calculation tracks the specific ambient field, the consistent initial conditions and its degree bound. [Full text](https://arxiv.org/html/1704.00442).
- **Implicit differential systems.** W. C. Rheinboldt, *Differential-Algebraic Systems as Differential Equations on Manifolds*, Mathematics of Computation 43 (1984), 473–482. The manifold formulation is relevant to interpreting the differentiated equations as a tangent field on a regular constraint manifold. Full text was unavailable for this audit, so the comparison is at the level of the indexed record. [JSTOR record](https://www.jstor.org/stable/2008288).
- **Polynomialization.** E. H. Kerner, *Universal formats for nonlinear ordinary differential systems*, Journal of Mathematical Physics 22 (1981), 1366–1371. The abstract describes enlargement of differential systems by auxiliary variables and further reduction to quadratic systems. It starts with ODEs. The present input is an implicit constraint, which first requires regularity and differentiation. Full text was unavailable for this audit. [OSTI abstract](https://www.osti.gov/biblio/6186585).
- **Algebraic differential equations.** R. P. Stanley, *Differentiably finite power series*, European Journal of Combinatorics 1 (1980), 175–188, Theorem 2.1. An algebraic power series is D-finite, giving a scalar linear differential equation with polynomial coefficients. The lift here keeps all original coordinates and uses a first-order polynomial system with a regular initial value at the chosen point. These descriptions measure different costs. [Author's full text](https://math.mit.edu/~rstan/pubs/pubfiles/45.pdf).
- **Feedback.** A. Joyal, R. Street and D. Verity, *Traced monoidal categories*, Mathematical Proceedings of the Cambridge Philosophical Society 119 (1996), 447–468, introduction and §2. The trace axioms give a compositional setting for feedback. Application to the present lifts would require a category of admissible morphisms and a proof that the lift respects the required operations. [Full text](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/jsv.pdf).

| Claim | Dependencies | Status |
| --- | --- | --- |
| Local branch and trajectory correspondence | Holomorphic implicit function and ODE theorems, adjugate identity, scalar linear uniqueness | Reviewed prose proof at the regular germ scope |
| State and degree bounds, inverse lift | Determinant expansion, product rule, matrix linear uniqueness | Prose derivations here, without a review claim. See the [checked fixed polynomial case](../../../lean/statements/transformations.md#algebraic-polynomial-lifts) for its hypotheses |
| Restriction, observables and serial gluing | Regular graph correspondence, block determinant, chain rule | Prose proof for the stated case |
| General incidence transformations, cyclic analytic closure and global extension | Admissible morphisms, closure hypotheses and continuation data | Open beyond the cases described |

## Next questions

The [block differential lift note](block-differential-lifts.md) studies strongly connected components, degree propagation, expanded monomials and shared arithmetic circuits. The vector-field construction requires determinant and differentiation lemmas and the germ correspondence requires local analytic existence results.

Other open directions include changing charts or parametrisation at singular limits, tracking uniform regularity under deformation, and specifying which topology and resource bounds a KE density question uses. Fixed-graph parameter limits and growing presentations give different approximation questions. A representation category needs explicit choices about observable-preserving maps, witness sharing and regularity under gluing before its compositional structure can be tested.
