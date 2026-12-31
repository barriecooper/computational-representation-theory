# What can observers share?

[Previous · Reconstruction](probe-recovery.md) · [Question map](probe-reconstruction.md) · [Next · Coupling](monitor-coupling.md)

What does a supplier save us by exposing another coordinate? First compare the cost of decoding a target from two presentations. Then ask for a single program whose restrictions fit several observers. We work over the complex numbers. A quadratic term is the coefficient of the squared step, as in the [path calculation](probe-recovery.md#what-survives-a-change-of-path).

[Statement and proof status](../../../lean/statements/incidence.md#changing-the-observer) · [Local restrictions](../../../lean/statements/incidence.md#filtered-observer-changes). The rank arguments price products under the specified wiring rules. Finite replays check examples only.

## What does changing the observer cost?

Suppose the target is $x^8$ on the complex line. A supplier offers either $(x,0)$ or $(x,x^8)$. Both reveal $x$. With free affine operations and a charge of one for each shared binary product, the second saves **exactly three products** in decoding. Buy the upgrade for two extra units if products and purchases use the same currency. If you must manufacture the extra wire yourself, those three products reappear.

There is also a geometric difference. Near one, centre both coordinates and subtract eight times the first from the second in the graph presentation. Its first derivative now agrees with the padded line, but the second coordinate starts with $28h^2$. Which part of such a quadratic signal can a change of observer erase?

### The mixed restriction

Use the [half-Hessian convention](probe-recovery.md#what-survives-a-change-of-path). Work at zero in finite-dimensional complex spaces. Write a pointed observer from $W$ to $Y$ as $(L,Q)$ and the next from $Y$ to $Z$ as $(A,B)$, recording the derivative and a symmetric bilinear coefficient. Substitution through degree two gives

```math
(A,B)\circ(L,Q)=(AL,AQ+B(L,L)).
```

Here $B(L,L)(v,w)=B(Lv,Lw)$. The identity is $(I,0)$. With a third pair $(C,D)$ either grouping gives $CAL$ and $CAQ+CB(L,L)+D(AL,AL)$. For a path with coefficients $v,a$, the new second coefficient is $ALa+AQ(v,v)+B(Lv,Lv)$. Passing to $Z/\mathrm{im}(AL)$ removes the first term. The induced **linear** map from $Y/\mathrm{im}(L)$ sends $[y]$ to $[Ay]$. The correction $[B(Lv,Lv)]$ has to be added separately. A lossy $A$ can kill a normal direction and enlarge the velocity kernel. For example, projecting $(x,xy)$ to the first coordinate deletes the entire second component.

Fix $L$, put $K=\ker L$ and $N=Y/\mathrm{im}(L)$, and denote the quotient by $\pi$. Allow all target second jets $(I,B)$. Two normal coefficients are equivalent **exactly when they agree on $K\times W$**. Indeed, for $F=Q_2-Q_1$ the equation is

```math
\pi F(v,w)=\pi B(Lv,Lw).
```

Necessity follows by setting $Lv=0$. Conversely choose a linear $R:Y\to W$ with $LRL=L$ by splitting onto the image and extending. Replace $v$ by $RLv$, then $w$ by $RLw$. Both differences belong to $K$, so symmetry and the assumed restriction preserve the left side. Take $B(u,z)=F(Ru,Rz)$. This also works for data given only in $N$ by first choosing a linear section of $\pi$. The classification concerns normal coefficients. Equality of the full coefficients would require the same test before applying $\pi$.

For a finite group with $L,Q_i$ intertwining, replace $R$ by the mean of $\rho_W(g)R\rho_Y(g^{-1})$. Each summand still splits the image. Reindexing gives equivariance, so the same criterion works with an equivariant correction. With a group-stable complement $W=K\oplus V$, the residual space is

```math
\mathrm{Hom}_G(\mathrm{Sym}^2 K,N)\oplus
\mathrm{Hom}_G(K\otimes V,N).
```

Indeed the restriction gives these two blocks. Reflect the mixed block by symmetry and set the remaining block to zero to extend any pair. Thus disjoint irreducible supports of both source blocks from $N$ suffice for vanishing. The splitting is a choice, the restriction itself is canonical. As in the [copy test](probe-recovery.md#which-copies-must-be-observed), shared types only allow a map. Actual coefficients decide it.

* For injective $L$, choose $B=-Q(R,R)$ to cancel even the full coefficient.
* For $(x,y)\mapsto(x,xy)$, the kernel is the second axis. All its squares vanish, but the normal value at $(e_2,e_1)$ is $1/2$ in the second coordinate. The obstruction survives.
* For an invertible target derivative $A$, first identify the two normal spaces via $A$. The same test applies after that identification. If $L$ is held literally fixed and derivatives may vary, also take orbits under the induced action of $AL=L$. A source change $(P,D)$ gives $(LP,LD+Q(P,P))$. For invertible $P$ it transports the restriction by $P$ and the acceleration term drops out. This is also why time reparametrization with unit derivative leaves the old normal class unchanged.

The formal inverse of $(A,B)$ is $(A^{-1},-A^{-1}B(A^{-1},A^{-1}))$. The polynomial representative is locally invertible by the inverse function theorem. A global polynomial inverse need not exist, as $z+z^2$ on the line shows. Reimposing flat geometry in the new coordinates changes the experiment. If instead the ambient connection and metric are transported, the covariant acceleration transforms by $A$ alone. In new coordinates the transported connection at the point contributes $-2B(v,v)$ on the pair $Av,Av$, cancelling the second derivative of the coordinate change. A fixed noise ball also needs its own transport. The [phase comparison](probe-recovery.md#can-symmetry-replace-a-reverse-step) held its channels, nuisance ties and noise convention fixed throughout.

### Three thresholds for a target

For nested sets of individually affordable tests $T_b$, write $x\sim_b y$ when every such test agrees. Larger budgets refine the partition and induce surjections onto earlier quotients.

1. **Determination.** The target $f$ is constant on these classes. Equivalently it factors through the image of the full observation. Define the factor using any representative. Equality on fibres makes the choice immaterial.
2. **Acquisition.** One jointly affordable transcript determines $f$. If each coordinate belongs to $T_b$, this implies determination at $b$ and above.
3. **Charged return.** A bought transcript admits an allowed decoder. Keep purchase and decoder budgets separate, or specify their exchange rate before adding them.

For $d\ge1$ independent complex coordinates priced one each, take no informative test for free and only the individual coordinates as primitive tests. The whole family determines the sum at one. A joint transcript needs all $d$ since changing any omitted coordinate alone changes the sum. Free affine readout then suffices. Offering the sum itself at one leaves the generated algebra unchanged and cuts joint acquisition to one. With either catalogue the all-tests quotient at one is already equality.

Let $D_o(f)$ be the least number of products to compute $f$ from supplied $o$, infinite if impossible. If $p$ can be jointly produced from $o$ for $a$ products, and conversely for $b$, then

```math
D_o(f)\le a+D_p(f),\qquad D_p(f)\le b+D_o(f).
```

Append the second program to the first and substitute the available affine outputs. Each stored product stays available. The conversion is paid once across the tuple. Further sharing can make either inequality strict. Correctness is required only on the attainable inputs. This is the [polynomial transport](../../../lean/statements/incidence.md#polynomial-transport-and-blow-up-charts) argument with promises. It gives bounds for intrinsic minima using actual witnesses, without equating a stored implementation with a minimum. The [interface quotient](feedback.md#how-much-must-a-receiver-remember) likewise separates visible distinctions from their price. Here no evolution or coherent choice of future representatives is assumed.

### A sharp power family

Set $m\ge1$, $n=2^m$, $p(x)=x^n$. The observations $o(x)=(x,0)$ and $g(x)=(x,p(x))$ generate the same polynomial algebra since both include $x$. The global shears $H_c(x,y)=(x,y+cp(x))$ have inverse $H_{-c}$ and $H_1o=g$. Near $x=1+h$ the aligned second wire is

```math
(1+h)^n-1-nh=\binom n2 h^2+O(h^3).
```

Subtracting this exact polynomial in $h$ is itself a global shear tangent to the identity. Indeed dividing the aligned wire by $\binom n2$ gives the **same second jet for every m**, while the exact product cost below is unbounded. The affine alignment and nonzero scaling are reversible for free in this tariff. They need not preserve a Euclidean noise ball.

Use finite straight-line programs with arbitrary complex constants, free affine operations and unlimited reuse of earlier products. Count each binary product in the shared bank once. No division by inputs, branching, tables, free nonlinear preprocessing or approximations. This is a per-instance exact arithmetic count. Coefficient encoding, precision, uniform generation and parallel depth are separate questions.

After $k$ products all affine readouts have total degree at most $2^k$ by induction. If any such decoder works on $o$, precompose with the free padding $(z,w)\mapsto(z,0)$. Its output equals $z^n$ on the whole complex plane, hence as a polynomial. Thus $k\ge m$. Repeated squaring attains equality, using the same register twice at each stage. Projection from $g$ costs zero. Every nontrivial global shear costs exactly $m$ as well, by restricting its second output to $y=0$ and scaling back. On the promise alone, erasing the second wire costs zero. Producing $g$ from $o$ costs $m$ since projection after production would decode the target.

For example price either marked pair as a single purchase at one, with no free informative tests. In both catalogues determination and acquisition cost one. With unit product charge the total return costs are $1+m$ and one. If the graph costs an extra $a$ instead, choose the upgrade for $a\lt m$, tie at equality, and compute locally above it. Charging its actual production removes the decoding saving. The shear example and the sum example thus separate different thresholds.

On a [computational atlas](folding-and-sections.md#what-a-local-price-buys) these inequalities apply on each domain with a common promised state and usable local conversion. A global tariff must also account for locating the domain, failed tests, transition data and dispatch. Gluing a single decoder requires compatible outputs on overlaps and an allowed assembly procedure. Uniform bounds on the required witnesses and any accuracy losses must be proved before comparing filtrations across a family.

### Which noise is being priced?

Fix a complex Euclidean ball of radius $\epsilon\gt0$ and absolute target error. If noise is added to $o(x)$ and the entire observation is pushed through $H_1$, the feasible sets are exactly $H_1(o(x)+\mathrm{Ball}_\epsilon)$. Inverting the shear recovers the old experiment pointwise. Both unrestricted minimax risks agree. In particular $x=1\pm\epsilon$ can give the same reading $(1,0)$ before and $(1,1)$ after transport. Half their target separation is at least $n\epsilon$ by binomial expansion. Recomputing the power wire has not created a new sensor.

Now add **fresh** noise after selecting the coordinates. Linearize at one, subtracting the base values. For target $nh$ and two sensors $(h,dh)$ the exact risk against arbitrary estimators is

```math
\frac{n\epsilon}{\sqrt{1+d^2}},\qquad
\widehat{nh}=\frac{n(z_1+dz_2)}{1+d^2},\quad d\ge0.
```

Cauchy–Schwarz gives the upper price. Opposite real $h=\pm\epsilon/\sqrt{1+d^2}$ can both read zero, giving equality. Padded data have $d=0$, the graph has $d=n$. Reading the power alone costs $\epsilon$ in error, by projection and the opposite perturbations $h=\pm\epsilon/n$. Thus both wires improve even on the power wire locally. For the eighth power the squared errors in units of $\epsilon^2$ are 64, $64/65$ and one respectively.

Here are two checks on the nonlinear interpretation.

* On $|x-1|\le2\epsilon$, for fixed $n$ as $\epsilon$ tends to zero, the tangent formulas give the leading risks with error $O(\epsilon^2)$. Use the same rows with the base values restored. Taylor errors are uniformly quadratic there. For a matching lower bound take the opposite tangent displacements scaled by $1-C\epsilon$. Their noiseless observations differ from the base by at most $(1-C\epsilon)\epsilon+O(\epsilon^2)$. A sufficiently large fixed $C$ permits both to read the base. Their target separation gives the claimed leading constant.
* On the **whole line**, the fresh graph risk is exactly $\epsilon$, even with both wires. Projection suffices. For any $0\lt a\lt\epsilon$ choose positive real states $(R\pm a)^{1/n}$ for large $R$. Their first coordinates approach each other while the powers stay $2a$ apart, so the midpoint of the two noiseless graphs is feasible for both. Let $a$ increase to $\epsilon$. For the padded observer states $R\pm\epsilon$ instead have unbounded power separation and identical possible readings. The transported experiment inherits this infinite risk.

Run `python3 observer-check.py` here. The [rational replay](observer-check.py) checks mixed terms on a basis, centres full polynomials by shared squaring, tests the shear inverses, prices and opposite perturbations. The [proof map](../../../lean/statements/incidence.md#changing-the-observer) distinguishes Lean theorems from the nonlinear and geometric arguments.

## Which local observers can share one program?

Suppose nine complex coordinates arrive with a promise. Only a window of five consecutive coordinates may be active. You want half the sum of their squares and nobody tells you the window. **Buy three products.** Add coordinates with the same residue modulo five, giving five sums. Pair the first four sums and square the last. Each pair costs one product because $(a+ib)(a-ib)=a^2+b^2$. Only one coordinate in each residue can be active. Conversely the first five coordinates alone force polar rank five, and each product can supply at most two ranks. An unrestricted nine-coordinate sum costs five. The saving comes from knowing the permitted supports, without branching on them.

[Lean statements and boundaries](../../../lean/statements/incidence.md#filtered-observer-changes) · [Exact controls](observer-sharing.py) · [Commission](https://github.com/barriecooper/computational-representation-theory/issues/443)

### Read the joint price from the local data

Work over the complex numbers. A register holds the product of two affine combinations of inputs and previous registers. Constants, affine operations, readout and fan-out are free. Intermediate degrees and depth are unrestricted within the product budget. Padding by zero products makes a budget of $k$ equivalent to exactly $k$ slots. This measure excludes sensing, dispatch, coefficient precision, storage and stability. A selector or a nonlinear decoder is a separate resource.

Let $v_j$ be the visible input directions. On $t v_j$ require output $t^2 f_j$ for every complex $t$, with $f_j$ a vector. The chart label is hidden. Three questions give different tests.

1. **Determination.** A set-theoretic decoder exists exactly when equal visible inputs have equal requested outputs. In particular zero directions require zero readings, and replacing a direction by $a$ times itself must scale the reading by $a^2$.
2. **Existence of one polynomial.** Form the matrix with rows indexed by directions and columns by unordered input pairs, with entries $v_{jp}v_{jq}$. Each requested scalar trace must belong to its column space. Indeed these are exactly the evaluations of homogeneous quadratics. The extraction argument below proves necessity even for arbitrary degrees. On the four directions $(1,0),(0,1),(1,1),(1,-1)$ the scalar readings $0,0,0,1$ agree at all intersections. The first three force every quadratic coefficient to vanish. No global polynomial works.
3. **Joint acquisition.** Let $R$ be the row space of the output-by-direction table. Let $D$ be the space of traces of linear forms on the directions. Write $a\odot b$ for componentwise multiplication. The exact budget test is

```math
R\subseteq\mathrm{span}\{a_1\odot b_1,\ldots,a_k\odot b_k\},
\qquad a_s,b_s\in D.
```

This test uses only the supplied directions and readings. For finite data it is a finite system of polynomial equations in the factors and a common readout matrix. With rational or algebraic input one can decide complex feasibility by ideal membership of one, using the Nullstellensatz. No fast general solver is claimed. Enumerating budgets through the number of quadratic monomials suffices after the existence test. Separate affordable tests need not be jointly purchasable. If only a function of the readings is required, specify its decoder and optimize for that function.

**Why arbitrary register banks obey the test.** Restrict any output polynomial to one ray and take its coefficient of $t^2$. The result is its homogeneous quadratic part evaluated at the direction. For a multiplication of two earlier affine readouts the second component is

```math
(ab)_2=a_0 b_2+a_1 b_1+a_2 b_0.
```

Only the middle term can add a generator to the common quadratic span. Constants and higher-order cancellation therefore cannot defeat the bound. Conversely lift each pair of linear traces, multiply once and apply the common readout. This uses the existing CRT [shared quadratic normal form](../../../lean/CRT/Algebraic/Deformation/Lifting/QuadraticRank.lean). The extra step here is eliminating all unspecified output coefficients on the promised set. The same observer need not have the desired values off that set.

For a finite experiment, more than $\max(2,2^k)$ distinct scales per direction suffice for the same feasibility decision at budget $k$. A product bank of size $k$ has degree at most $2^k$, so univariate interpolation forces the full ray identity. This sufficient count need not be minimal. At scales zero and one alone, $t^2=t$ permits a free linear readout. A jet constraint, exact agreement on a ray and agreement on arbitrary finite data must therefore be distinguished.

### What does a curved input already supply?

On the path $tv_j+t^2w_j$, prescribe a pointed observer with derivative $A$ on the whole input space. Require second output $T_j$ only through linear coordinates $P$, for instance a quotient by a nuisance subspace. Use the preceding test on the **residual**

```math
f_j=P(T_j-Aw_j).
```

This is an equivalence at every budget. Substitution into any output polynomial gives second coefficient $Aw_j+H(v_j)$ where $H$ is its quadratic part. Projecting this part is free. Conversely lift the residual output by a fixed linear section on the image of $P$, then add $A$ as the linear part. This preserves the product count and the prescribed derivative. There is no assumption of a split input or an injective velocity map.

In the [observer change formula](#what-does-changing-the-observer-cost), use $v_j=Lx_j$ and $w_j=Q(x_j,x_j)$. Taking all velocities and quotienting by the tangent image tests normal corrections. Repeated visible directions must agree on residuals. In particular prescribing a quadratic correction that vanishes on the kernel alone misses mixed terms. For $(x,y)\mapsto x$, the correction $xy$ vanishes on the kernel but takes different values at $(1,0)$ and $(1,1)$. For independent visible directions any trace extends linearly by completing a basis. The joint price is then exactly $\dim R$. Use a basis of $R$ and one common second factor equal to one on each direction. Fewer products cannot span the rows. On coordinate axes this is the ordinary rank of the residual matrix. For example, with identity derivative and full output, requesting column $e_j$ on axis $j$ costs $n$ when $w_j=0$ and zero when $w_j=e_j$. The input carrying these second coefficients must itself be purchased or supplied.

Restriction or repetition of directions preserves feasibility. Invertible linear input or output recoding preserves price by free substitution in both directions. For successive changes with derivatives $L,A$ and quadratic terms $Q,B$, the new term is $AQ+B(L,L)$. Replay the second bank on linear images of the inputs, keep the first bank and add the outputs. Costs add as an upper bound. A full intermediate jet suffices for composition. A quotient alone needs a decoder insensitive to the discarded coordinates. Dropping a nonzero second coordinate and then asking for that coordinate gives an immediate failure. A separately charged exact conversion instead uses [shared substitution](../../../lean/CRT/Algebraic/Observation/Transcript.lean) on the actual image.

The jet construction leaves higher terms unconstrained. Squaring $t+t^2$ yields the requested second coefficient one but also a cubic and a quartic. In fact no polynomial in $t+t^2$ recovers $t^2$ exactly for every $t$, since zero and minus one have identical input. Even identical jets can hide the [power wire costs](#what-does-changing-the-observer-cost). None of the rank arguments controls worst-case error under fresh noise or says that an internal implementation respects a group action. Averaging several banks requires charging for their products. In particular an invariant corrected output need not have invariant factors.

### When is the largest local budget enough?

Suppose finitely many charts have linear block maps $P_c$ which fix the directions of chart $c$ and kill those of all other charts. Direct sums have this property. **A scalar global program costs exactly the maximum local price.** More generally a tuple fits $k$ precisely when each chart admits $k$ local product traces using the same output mixing matrix.

To prove necessity, restrict one common dictionary. For sufficiency, write the first factor in slot $s$ on chart $c$ as $a_{cs}$. Use $\sum_c a_{cs}P_c$ as the global first factor and do the same for the second. All cross terms vanish on the promised union. Read out with the common matrix. For a scalar, absorb each local weight into its first factor and pad with zeros. For tuples the weights cannot generally be absorbed. On $n$ independent axes the local outputs $t^2 e_j$ each cost one product but jointly cost $n$ by the rank law. Returning the same fixed nonzero vector times $t^2$ everywhere costs one.

The block hypothesis is stronger than pairwise trivial intersection. The four-line failure above shows why. Refining a cover without changing its union or revealing labels cannot change the single-program price. A [dispatched atlas](folding-and-sections.md#computational-atlases-and-charged-dispatch) can exploit labels only under its own permissions and must pay for selection and assembly. In an increasing family, a uniform local bound can coexist with escaping single-program costs. This is a separation of filtrations in the sense of [escape loci](escape-loci.md), without a claim about convergence in a new topology.

### When observing pairs forces extra products

For scalar data minimize the rank of a complex symmetric matrix $M$ subject to $v_j^T M v_j=2 f_j$. The price is half that minimum rounded up, or infinite if inconsistent. A product has symmetric polar rank at most two. Conversely a symmetric matrix of rank $d$ admits a congruence diagonalization into $d$ squares over the complex numbers, paired as in the opening example. This classical linear algebra argument uses transpose, not conjugate transpose.

Measure the axes and $e_i+e_j$ for the edges of a loopless graph. Read half the sum of squares on each ray. These constraints say $M_{ii}=1$ and $M_{ij}=0$ on edges. Nonedges are free. More generally the pair reading minus the two axis readings specifies the corresponding off-diagonal entry. Every feasible quadratic completion also works on each entire measured coordinate plane. Hence strengthening the promise from rays to those planes leaves the price unchanged.

A clique forces an identity minor. A proper coloring supplies a matrix with a one in each row at its color and zeros elsewhere. Its product with its transpose is feasible. More generally any assignment of bilinear unit vectors orthogonal on edges works. For the width $c$ window graph with $1\le c\le n$, join coordinates at positive distance below $c$. The first $c$ form a clique and residues modulo $c$ give a coloring. The exact global price is $\lceil c/2\rceil$. Each individual pair plane costs one. For $c=n$ this gives unbounded global price despite uniform local cost, full overlap agreement and an explicit global polynomial.

**Clique size can underestimate.** One product fits exactly the bipartite graphs. If the factors have coordinate values $a_i,b_i$, then $2a_ib_i=1$. The edge equations imply $a_i/b_i=-a_j/b_j$. The sign of the first nonzero real or imaginary part two-colors the vertices. The converse follows from the coloring construction. A five-cycle therefore costs two despite having no triangle.

**Coloring can overestimate.** The [reader control](observer-sharing.py) uses the standard four-dimensional Kochen–Specker parity construction (the 18-vector argument of Cabello, Estebaranz and García-Alcaine). Enumerate the 24 rays with entries zero or signed one, support size one, two or four, and first nonzero entry positive. Among their orthogonal tetrads the script extracts nine with each of eighteen rays used twice. Join vertices in each selected tetrad. Four colors would put each color in nine positions, impossible because each vertex appears twice. Yet normalizing the real vectors supplies a four-column code, and one tetrad forces rank four. Two products suffice where grouping by colors requires at least three. Joining $h$ copies with all cross edges gives a clique of size $4h$, a matching code in orthogonal blocks, and at least $5h$ colors. Thus the true price is $2h$ while the color prescription needs at least $\lceil5h/2\rceil$. This uses the parity obstruction as a design test, with no inference about physical observables.

Run `python3 docs/mathematics/incidence/observer-sharing.py` from the repository root. The script checks exact integer orthogonality before normalization, binary incidence elimination, rational ranks and the adverse cases. It tests at most $\binom{24}{4}$ candidate tetrads and 32 binary and 243 ternary cycle labelings. These are offline computations. The window implementation needs linear many additions and no chart lookup. A dense rank computation on an $m$ by $n$ trace table uses $O(mn\min(m,n))$ field operations, separate from online products and from bit complexity.

## What must cross an overlap?

Two inputs $x,y$ are shared. One chart adds $u$ and asks for $xu$. The other adds $v$ and asks for $yv$. Both answers vanish on the overlap. **Buy two products.** Replacing the second request by $xv$ reduces the bill to one, via $x(u+v)$. The local ranks and overlap matrices have stayed identical. What changed is which combinations of shared coordinates a private probe can detect.

[Proof map and Lean reader](../../../lean/statements/incidence.md#overlap-budgets) · [Rational replay](overlap.py) · [Investigation](https://github.com/barriecooper/computational-representation-theory/issues/445)

Use the [same register model](#read-the-joint-price-from-the-local-data) with a single scalar output. Each bag of coordinates $B_i$ supplies a complex symmetric matrix $A_i$. Check agreement on intersections first. Promise all scalar multiples of axes and within-bag pair sums, with reading $x^T A_i x/2$ in that bag. Transpose is bilinear throughout. The previous completion theorem prices every eligible program, even one with cancellations at high degree. A symmetric completion of rank $d$ costs $\lceil d/2\rceil$ products by diagonalization and pairing squares. Conversely $k$ products permit rank at most $2k$. This also prices the stronger promise of arbitrary inputs supported inside one bag. The rays give necessity and the synthesized quadratic agrees throughout each bag. No label, test of support, or charged dispatch is available.

### The calculation for one common separator

Assume a nonempty finite family covers the coordinates, with common part $S$ and otherwise disjoint bags. Read the separator rows of each bag and join them across columns, keeping shared columns once. Let $r_i$ be their rank inside bag $i$, $r$ their joined rank and $a_i$ the rank of the bag. Then the minimum completion rank and minimum product count are

```math
D=\max_i\{a_i+2(r-r_i)\},\qquad
K=\max_i\{\lceil a_i/2\rceil+r-r_i\}.
```

Thus the maximum local price $L$ works exactly when every loss $r-r_i$ fits in $L-\lceil a_i/2\rceil$. The surcharge is $K-L$. Losing one relation consumes two dimensions, so a spare dimension from an odd local rank alone cannot cover it. An invertible separator gives $r_i=r=|S|$. Singular separators can also be free, as for the repeated probe above. Empty separators recover independent scalar sharing.

**Lower bound.** Restrict all row vectors of a symmetric completion to the columns of one bag. Write $R$ for the rank of the bag rows before restriction. On the nested spans of separator, bag and all rows the dimensions lost are respectively $r-r_i$, $R-a_i$ and $\mathrm{rank}(M)-R$. The last identity uses transpose symmetry. Each loss is the dimension of intersection with the same kernel, so both larger spans lose at least $r-r_i$. Add their losses. This proof also applies to any measured bag and fully visible separator rows in a larger pattern.

**Odd rank control.** Share $x$. Ask for $y^2/2$ on $(x,y)$ and $xz$ on $(x,z)$. The first bag has rank one and loses one relation. The second has rank two. The joint rank is three and the price rises from one to two. Now add $w^2/2$ to the second request on $(x,z,w)$. The same rank three suffices via $(y+w)^2/2+xz$. The larger local budget now absorbs the loss. A minimal vector realization of the first bag kills $x$. Even dimension two cannot keep it nonzero there. The global program must allow that bag a larger ambient space than its own optimum requires.

### A tree criterion and the matching construction

Order bags with a root first. Each later bag has an earlier parent containing every previously seen coordinate of the child. Use the following test at dimension $d$ (take $d=2k$ for a budget). Let $V_i$ be the formal coordinate space on bag $i$ and $N_i=\ker A_i$. Choose **one** subspace $K_i$ per bag with

```math
K_i\subseteq N_i,\qquad
a_i+2(\dim N_i-\dim K_i)\le d.
```

On every parent edge require equal inverse images of the two chosen spaces under the coordinate inclusions of the separator. These conditions are necessary and sufficient. A bottom-up implementation sends the set of possible inverse images to the parent. Retain a local choice only if its restriction belongs to every child message, then project the surviving choices to the parent separator. A leaf has only the local test. Induction identifies survivors with extendible choices on that subtree. At the root test nonemptiness and backtrack for witnesses. The sets can be infinite.

**Why these states?** Factor a completion of rank at most $d$ as the Gram matrix of vectors in $\mathbb C^d$ with the standard dot pairing, using congruence diagonalization and padding. On each bag the map taking formal coordinates to vectors has actual kernel $K_i$. Its image has a regular part of dimension $a_i$ and radical dimension $t=\dim N_i-\dim K_i$. After removing the regular part, that radical lies in its own orthogonal complement, forcing $2t\le d-a_i$. Conversely the quotient by any permitted kernel embeds with precisely this cost. Take an orthonormal basis for its regular part and use disjoint pairs of remaining standard vectors $e+if$ for its radical basis. Their span is totally isotropic. All nonzero diagonal coefficients can be normalized over the complex numbers.

**Fixed witnesses.** On a separator equal kernels make the assignment of corresponding vectors a well-defined bijection of spans. Equal Grams make it an isometry. Gram equality alone fails even for $0$ versus $(1,i)$ in a plane. Padding the two fixed lists never repairs that failure. Rechoosing a realization can.

Here is the isometry extension argument (the symmetric bilinear case of Witt's lemma). Choose an orthonormal regular basis and radical basis $u_j$ in the first span and transport both by the specified map. In each ambient regular complement choose partners $v_j$ with $\langle u_i,v_j\rangle=\delta_{ij}$, possible by independence and nonsingularity. Replace each partner by

```math
v_j-\tfrac12\sum_l \langle v_l,v_j\rangle u_l .
```

The partners now pair to zero with one another and retain their dual pairings. The enlarged spaces are nonsingular with identical basis Grams. Complete both by orthonormal bases of their nonsingular complements. The resulting ambient orthogonal map extends the specified map even for a degenerate separator. Compose each child alignment with the parent's frame. Running intersection ensures consistency on all earlier entries, proving sufficiency. Conversely global vectors supply compatible states. This argument uses classical form theory. The budget decision comes from combining its state constraints with the shared program test.

**Finish the common-separator formula.** Inside the formal space on $S$, let $T_i=N_i\cap V_S$ and $T=\bigcap_i T_i$. Their codimensions are $r_i$ and $r$. Choose a complement of $T_i$ in $N_i$ and add $T$ to that complement to form $K_i$. These choices all restrict to $T$ and retain exactly $r-r_i$ radical dimensions. The tree construction realizes them at $D$. This gives synthesis using only local linear algebra, including when some probes vanish.

**Where parent transport stops.** On the five-cycle of edge bags with identity edge Grams, every edge has a plane realization with trivial kernel. Each adjacent match is possible. In a plane the next unit vector must lie on the unique perpendicular line, forcing alternation and contradicting the closing edge. Three coordinate directions suffice by coloring the cycle. A coordinate disappearing and returning invalidates the induction. See the [checked cycle price](../../../lean/statements/incidence.md#filtered-observer-changes).

### Different separators can encode an entire completion problem

Take a central bag on $S$ with zero form. For each private coordinate $z_j$ use a leaf meeting the center on a subset $S_j$, asking for $z_j\sum_{i\in S_j} b_{ij} x_i$. Every leaf fits one product. Form the rectangular table with entries $b_{ij}$ on these subsets, leaving all other cells free. **The price is its minimum completion rank.** Equivalently, find the smallest space $W$ of linear forms on the hub whose restrictions contain every requested column on its own subset. Once $W$ is fixed these are independent linear systems. A basis and coefficient vectors constitute a certificate.

Indeed, any symmetric completion has shape

```math
\begin{pmatrix}0&B\\ B^T&C\end{pmatrix}.
```

Its hub rows have rank $\mathrm{rank}(B)$ and restrict to zero on the hub. The nested loss argument forces at least twice this rank globally, whatever private block $C$ is chosen. Conversely take $C=0$. A factorization $B=UV^T$ gives one product per column pair by multiplying the corresponding linear forms on $x$ and $z$ and summing. The column span is the certificate $W$. Lean pads the table with zero columns on the hub and records cross entries in the hub-to-private orientation only. No unspecified cross entry has to be zero.

With full visibility this gives an ordinary rank computation. Use one probe per hub axis, with the identity table. Then $n$ products are necessary and sufficient, a gap of $n-1$ for positive $n$. Keep every probe pointed along the first axis instead and a single product works. Both designs have identical bag dimensions, local ranks and separator Grams. If the readout can be designed, sharing a low-dimensional space of forms saves products. If all independent readings are required, rearranging the bank cannot save them.

**A conflict despite running intersection.** Let each leaf read two hub coordinates $i,j$ with coefficients $(1,s)$, $s\ne0$. A one-dimensional $W$ requires a generator with $w_j=s w_i$ and both entries nonzero. Thus multiply gains along each cycle, inverting on reverse traversal. Price one for a nonempty edge family is equivalent to every cycle product being one. Necessity follows by cancellation. For sufficiency propagate from a nonzero root on each component, then scale per column. When this fails, two products always work. Label the vertices by distinct scalars and interpolate each pair of readings by an affine function of that label. The constant and label vectors span a common space.

For three hub coordinates take gains $1,1,-1$ around a triangle. The **bag tree is a star**. The cycle lives among constraints on the center. Any two leaves fit one product together. In ambient dimension two each leaf forces its unique separator relation, since its rank already fills the plane. The center could meet each such condition separately by mapping to an isotropic line. No single kernel meets all three. The interpolation construction gives price two. This distinguishes simultaneous choice from the failure of running intersection above.

**Change the observer.** On paths with first and second coefficients $v_j,w_j$, prescribe derivative $L$ and test one quotient coordinate $P$ of the second coefficient $y_j$. Apply the table test to $P(y_j-Lw_j)$ when those residuals are the hub readings on the indicated directions. For example let $L$ copy the first input into the first of two output coordinates and vanish in the second. Let $P$ select the first, and choose $w_j$ with first entry equal to the negative of the matched-probe reading on direction $v_j$. Requiring zero second output in the selected coordinate now costs $n$ products despite the constant target. Setting all curvatures to zero makes that target free. This prices the prescribed jet only. The tuple problem still requires common readout coefficients.

Deleting tests can only lower or preserve price. Splitting bags while retaining the same measured pairs preserves it, even if the new cover loses the tree property. Adding cross readings can obstruct a previously feasible space. Offline, elimination computes the common-separator formula and checks a proposed basis by solving for each leaf. For a general mask even these tree instances contain arbitrary rectangular rank completion. One can impose vanishing minors on unknown entries, without any efficiency claim. Online only register products count.

Run the [exact replay](overlap.py) with Python 3. It compares a supplied completion with the bound from measured entries, checks identity probes through size nine and tests all 729 absent or signed edge patterns on four vertices. Exhaustive sign assignments and products on even subgraphs agree. One empty pattern costs zero, 392 cost one and 336 cost two. Rational interpolation checks the two-product construction. These finite controls do not certify general complexity or floating-point stability.

## How much leakage can sharing tolerate?

Three hub inputs $x_i$ have three private probes $z_j$. Probe $j$ normally sees only the prefix through $j$. It should read $x_j z_j$ there. Each earlier coordinate may contribute at most $1/4$ in magnitude. A single later coordinate can leak in at amplitude $1/16$, with the same output tolerance. Assume the hub quadratic is exactly zero.

**Buy two products.** Use

```math
(x_1-4x_3)(z_1-z_3/4)+(x_2+x_3)(4z_1+z_2).
```

The mixed table has rows $(1,0,-1/4)$, $(4,1,0)$ and $(0,1,1)$. The largest reverse entry is four. A single product would force a reverse entry of at least sixteen. Its leakage would reach one. Below we turn this into a decision on **60 scalar readings** for every candidate using at most two products. With exact prefixes the same task costs three.

[Lean reader and proof map](../../../lean/statements/incidence.md#stable-sharing) · [Exact replay](stable-sharing.py) · [Commission](https://github.com/barriecooper/computational-representation-theory/issues/448) · [Original predictions](https://github.com/barriecooper/computational-representation-theory/issues/447#issuecomment-8147498233)

### What the singular construction certifies

The [tree criterion](#a-tree-criterion-and-the-matching-construction) and [common-separator price](#the-calculation-for-one-common-separator) now have Lean proofs. The checked construction extends a partial realization directly. Represent each bag by a subspace of one finite coordinate space $V$, with a projection onto it. Pad its form $A$ by that projection. Write $K$ for the desired actual kernel inside $\ker A$. For a nonsingular symmetric target of dimension $d$ the test is

```math
\dim V+\dim\ker A\le d+2\dim K.
```

The realized image needs $\dim V-\dim K$ dimensions and its radical needs $\dim\ker A-\dim K$ partners. Padding is harmless. Projecting a solution first kills the extra coordinates, and restricting a padded solution gives a witness on the bag.

To extend, first add missing kernel directions with image zero. If a vector $u$ in the current radical detects a new direction $x$, solve the prescribed pairings of $x$ with the current image. The functional descends because the killed vectors belong to the kernel. Adding a multiple of the image of $u$ changes the square by twice that multiple times $A(u,x)$ while keeping all old pairings fixed. The new image is independent since it pairs nontrivially with the radical.

Otherwise the current radical lies in the global kernel of the form. The domain so far and its orthogonal complement span the source. Take an orthogonal direction of nonzero square if possible. The dimension test leaves a nonzero square in the target complement modulo its radical, and complex rescaling matches the square. If only null directions remain, the test leaves at least two dimensions modulo that radical. Take one vector of nonzero square and an independent orthogonal vector there. A linear combination has square zero and remains outside the old span. This proves extension even for prescribed vectors on a degenerate overlap. For equal-dimensional nonsingular spaces and zero kernel it also yields the needed isometry extension.

Splice the extended map with the previous map on the sum of their domains. The parent condition makes the full intersection agree. The formal test compares every pair of intersections using the same kernel per bag. The common-separator construction maximizes those kernels with the shared invisible space fixed. The Lean program transfer assumes covered coordinates and all ordered within-bag pairs, including the diagonal. Opposite orientations must agree. Transporting already chosen vectors can still fail as in the [zero versus isotropic example](#a-tree-criterion-and-the-matching-construction).

### Prefix data and the price of a hidden response

Work over the complex numbers with transpose pairing. Use one hidden-label bank, free affine combinations, arbitrary intermediate degrees and $k$ product registers. Extract the degree-two homogeneous part $Q$ of the output polynomial. The mixed entry $B_{ij}$ is the coefficient of $x_i z_j$. Require the entire hub block to vanish. The private quadratic block is unrestricted. Calibrate $B_{ii}=1$ exactly. Bound $|B_{ij}|$ by $\varepsilon$ for $i\lt j$. Write $H$ for a cap on $|B_{ij}|$ for $i\gt j$. These last entries belong to the actual program even when the observer never sees them.

The prefix leaves have different separators. Use the [null hub](#different-separators-can-encode-an-entire-completion-problem). The polar matrix has rank at most $2k$ by quadratic extraction. Its hub rows restrict to zero on the hub, so the separator loss forces $\mathrm{rank}(B)\le k$. Conversely a rank factorization gives one product per column pair with both pure blocks zero. The checked implementation embeds the directed table, adds its transpose and compiles the homogeneous quadratic by the exact polar rank theorem. This controls **every** eligible program in the lower bound and supplies real registers in the upper bound.

At zero tolerance every completion is unit lower triangular. Each leaf alone costs one, yet their shared response space must have dimension $n$. At any positive tolerance take $B_{ij}=t^{j-i}$ for $0\lt t\le\min(1,\varepsilon)$. This outer product works without a reverse cap. Rank one forces $B_{ij}B_{jl}=B_{il}$ by a two-row minor. Propagation from the first column forces $1\le\varepsilon^{n-1}H$. Taking $t=\varepsilon\le1$ attains equality.

### Every intermediate budget

Fix $1\le k\lt n$ and $0\lt \varepsilon\le1$. Put $D_n=2^n n!$. The checked rejection inequality is

```math
1\le D_n\max(1,H)^k\varepsilon^{n-k}.
```

Subtract the strict upper part of the table. The determinant becomes one. Expand by multilinearity in the rows, choosing an original row or a correction at each position. A term with more than $k$ original rows vanishes by dependence. For each surviving term every permutation product has at least $n-k$ factors bounded by $\varepsilon$. The rest are bounded by $\max(1,H)$. Sum over permutations and row choices. This coarse constant suffices for the exponent. Below $\varepsilon=D_n^{-1/(n-k)}$ the unit floor is inactive for feasible caps.

For synthesis number the nodes from zero. Let $p_i$ be the polynomial of degree below $k$ taking value one at $i$ and zero at the next $k-1$ cyclic nodes. Multiply the corresponding linear factors and normalize at $i$. Use ordinary integer labels after wrapping. Set

```math
C=\max_{i,j}|p_i(j)|,\qquad B_{ij}=t^{j-i}p_i(j),\qquad 0\lt t\le1.
```

Evaluation factors through $k$ monomials. The diagonal scalings preserve that bound. The leading $k$ rows and columns are unit lower triangular. Surviving upper entries have $j-i\ge k$, and surviving lower entries have $i-j\le n-k$ because the zero window wraps. Thus the two caps are $Ct^k$ and $C/t^{n-k}$. Lean accepts any uniform bound $C\ge1$ and also constructs one from a sum. Set $t=(\varepsilon/C)^{1/k}$. The cap is at most $C^{n/k}\varepsilon^{-(n-k)/k}$. Together the inequalities pin down the growth of the infimum for fixed sizes, without assuming a minimizer. The constants depend on both sizes. Dividing the indices into independent integer blocks can lose the fractional exponent when $k$ does not divide $n$.

The [border phenomenon](observable-geometry-and-resources.md#shared-products-mixed-coefficients-and-border-escape) occurs after restricting the observation. Full rank-limited tables form a closed set, but their visible prefixes can approach unattainable data while hidden responses escape every finite cap. A fixed slot bound also bounds all responses by continuity on a compact parameter box. This gives no sharp slot exponent. The [sharp W height bounds](observable-geometry-and-resources.md#sharp-height-bounds-and-paired-border-directions) concern full coefficient error against a bound on individual slots. Here rescaling factors inversely changes their heights at fixed response. Polynomial interpolation, matrix factorization and coefficient precision are offline costs.

### Test the decision on finite values

Choose the largest rival budget $b$ before measuring and fix $N\gt \max(2,2^b)$ for everyone. For each of the $N$ roots of unity $s$, measure the output $f$ on the private axes and on all indicated pairs. For each pair form the contrast

```math
f(s(a e_i+u_j))-f(su_j),
```

where $e_i$ is a hub axis and $u_j$ a private axis. Take $a=1$ on and above the diagonal and $a=\eta\gt 0$ below. The diagonal contrast must equal $s^2$ exactly. Every other contrast must have modulus at most $\tau$ at every phase. This is a maximum error on differences, with one forbidden input active at a time.

Multiply by $s^{N-2}$ and average. The [cyclic character sum](regular-pencils.md#which-fourier-radius-survives-noise) selects degree two because each product at most doubles total degree. Here the grid avoids aliasing by covering the entire eligible degree range. The Fourier radius analysis for truncated multiplication instead balances wrap and noise. The private term cancels and the exact hub promise removes the pure hub term. What remains is $aB_{ij}$. Each raw reading error of modulus at most $\rho$ costs at most $\rho$ in a single averaged statistic and $2\rho$ in a contrast. Exact calibration still needs exact information. No small-noise inference of equality is implicit.

The survey uses $N(n^2+n)$ raw scalar outputs with private axes reused. A two-phase alternative samples independent roots on the two active coordinates and takes weight $(1,1)$, using $N^2n^2$ pair readings before any reuse. It selects the mixed coefficient directly. The common-phase survey gives an exact **existence** test. Passing forces the coefficient bounds, and a homogeneous synthesis from any feasible table passes every phase. A particular high-degree witness can fail the survey despite acceptable quadratic coefficients.

If the hub promise is not supplied, apply the same weight-two statistic to hub axes, sums of two distinct axes and doubled axes, plus the origin, then polarize. This literal implementation of the calibration test adds $N(2n+n(n-1)/2)+1$ raw readings, reusing the origin and reversed pairs. Homogeneity also lets one infer doubled axes and the zero value from the axis statistics alone, reducing the extra cost to $Nn(n+1)/2$. In the opening example $N=5$ and the exact hub is supplied. The optional reduced calibration adds 30 readings. Insufficient support aliases degrees two and $N+2$. Already $xz-(xz)^2$ vanishes on the unit pair at both signs and on both axes, despite unit mixed coefficient. Four corner values cannot generally determine that coefficient.

### How much forbidden input is safe?

The finite test is equivalent to rank at most $k$ with $\varepsilon=\tau$ and $H=\tau/\eta$. Thus for $0\lt \eta\le\tau\le1$,

```math
\eta^k\le D_n\tau^n.
```

For $\eta\gt \tau$ the unit floor instead rules out feasibility once $D_n\tau^{n-k}\lt 1$. The construction supplies $\tau=Ct^k$ and $\eta=t^n$, hence permits leakage up to $(\tau/C)^{n/k}$ by the same homogeneous witness. The threshold has order $\tau^{n/k}$ at fixed sizes. For one product the exact condition is $\eta\le\tau^n$. At three inputs and tolerance $1/4$ this means at most $1/64$. The opening decision therefore gives an alternative intervention if the product count cannot increase.

### Why the hub guarantee matters

Allow every hub polar entry magnitude at most $\delta\gt 0$, leaving the private block free. Now the exact mixed criterion is $\mathrm{rank}(B)\le 2k$. Necessity follows by taking a submatrix. Factor $B=L^T R$ with $2k$ rows after padding. Use the quadratic

```math
\tfrac12(tx_L+t^{-1}z_R)^T(tx_L+t^{-1}z_R),
\qquad x_L=Lx,\quad z_R=Rz.
```

The mixed table is unchanged. The hub block scales as $t^2$, the private block as $t^{-2}$. Pair the squares to realize the output with $k$ products. Thus at exact prefixes any positive allowance cuts the price to $\lceil n/2\rceil$. For $2k\lt n$ the coefficient law uses $2k$ in place of $k$. This assertion concerns coefficients. The weight-two component of a common-phase contrast now contains an extra pure hub term of magnitude at most $a^2\delta/2$. Remove it using an additional hub-axis measurement or use independent phases.

**A guard restores the exponent.** Cap every private polar entry at $H\ge1$ too and require $\delta\le\varepsilon\le1$. Swap the two column blocks of the polar matrix. Zero the hub block and subtract the strict upper errors in the mixed block and their transposes in the other copy. Every correction costs at most $\varepsilon$ per entry. The resulting block triangular determinant is one. The same perturbation argument gives

```math
1\le D_{2n} H^{2k}\varepsilon^{2(n-k)}.
```

The original synthesis has zero private and hub blocks. Hence the guarded coefficient exponent matches the exact-hub exponent. A reverse cap alone misses the private escape. The next section treats the caps independently.

Run the [standard-library replay](stable-sharing.py) with Python 3. It checks all 512 binary specifications on two triples sharing two coordinates by polynomial gcd of minors in the missing entry. It independently solves Vandermonde systems for 315 scaled tables through size fifteen, expands all row choices in 45 small cases, and checks aliasing, the intervention and private escape. These are exact arithmetic controls alongside the general proofs.
