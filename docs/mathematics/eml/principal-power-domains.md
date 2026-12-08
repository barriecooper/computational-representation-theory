# Domains of principal EML power circuits

[Topic overview](README.md)

This note addresses [Issue #29](https://github.com/barriecooper/computational-representation-theory/issues/29). Use direct EML with only the scalar $1$, no free affine wires, and holomorphic principal log off the nonpositive real axis. A circuit on an open domain must be defined at every reachable gate. The prose includes earlier constructions and exploratory boundary arguments. Lean checks the positive-power radius threshold, fixed-radius positive and radius-one inverse upper bounds, and the specific boundary cancellation and finite counting statements linked below. The optimal radius-one positive-power rate remains open. [Current Lean statements](../../../lean/statements/eml.md#principal-eml-periodicity-and-the-sharp-radius) Write $m=2^n$ with $n\ge1$ unless otherwise stated.

## A fast construction away from zero

Fix $\rho>0$ and work on the principal slit domain cut further by $|x|>\rho$. There $L=\mathop{\mathrm{Log}}x$ satisfies $|\mathop{\mathrm{Im}}L|<\pi$ and $\mathop{\mathrm{Re}}L>\log\rho$. Choose a positive integer $a$ with $a+\log\rho>0$. Use the [principal fragments](principal-local-powers.md#an-explicit-circuit-on-one-common-disk) $X(B)=E(B,1)$, the three-gate log, and $D(A,B)=A-B$ for $\mathop{\mathrm{Re}}A>0$, $|\mathop{\mathrm{Im}}B|<\pi$. Its shifted zero case $D(0,B)$ has the same strip requirement on $B$. The log fragment on $A$ first uses $A$ as right operand and then an exponential whose argument is $e-\mathop{\mathrm{Log}}A$, of imaginary part strictly between $-\pi/2$ and $\pi/2$. In $D$ the remaining variable right operand is $X(B)$. Thus $\mathop{\mathrm{Add}}(A,B)=D(A,D(0,B))$ is available under the same conditions.

Form $S=\mathop{\mathrm{Add}}(a,L)$, so $\mathop{\mathrm{Re}}S>0$. Set $Q=\mathop{\mathrm{Log}}S$, which satisfies $|\mathop{\mathrm{Im}}Q|<\pi/2$. Exponentiating $\mathop{\mathrm{Add}}(\log m,Q)$ gives $P=mS$, with $\mathop{\mathrm{Re}}P>0$. The subtraction $D(P,ma)$ gives $mL$: its variable log operand is in the right half-plane, and its other right operand is the positive constant $X(ma)$. The final exponential of $mL$ uses it only on the left. The initial log of $x$ also works on the full slit domain: the reflection in its three-gate implementation uses $X(e-L)$, which is off the cut since $|\mathop{\mathrm{Im}}L|<\pi$. These are all the principal-log requirements. No upper bound on $|x|$ is needed.

The integer $a$ can be built from $1$ by binary doubling and addition. Both $m$ and $ma$ have principal closed witnesses from the earlier integer and positive-real product recipes. Thus for a fixed cutoff $\rho$ the gate bound is $O(\log(n+1))$, with the domain-dependent scalar program for $a$ included as a fixed cost. This applies, for example, to each fixed disk $D(1,r)$ for $0<r<1$, with $\rho=1-r$, and to the right half-plane restricted by $|x|>\rho$. On the full slit plane or full right half-plane, positive real inputs can approach zero, so no fixed $a$ makes $\mathop{\mathrm{Re}}(a+L)>0$ everywhere. Replacing the shift by a positive multiple of $-L$ plus a constant instead loses its lower real bound as positive real inputs grow. A shifted-log argument alone therefore gives no circuit on either full domain. The other construction below handles bounded domains approaching zero without taking a logarithm of the coordinate.

## A construction on disks up to radius pi

Two auxiliary operations extend the previous fragments. For a real constant $\delta$, choose positive real constants $A,B$ with $B-A=\delta$. For a wire $W$ in the strip $|\mathop{\mathrm{Im}}W|<\pi$, use

```math
R_A(W)=E(\log A,X(W))=A-W,\qquad R_B(R_A(W))=W+\delta.
```

The constants are supplied by closed principal computations. Both exponentials used as right operands have arguments in the strip, as reflection negates the imaginary part. This implements a real shift in four gates above the constant wires. For a wire $F$ in the right half-plane and a positive scalar $c$, implement $cF$ by shifting $\mathop{\mathrm{Log}}F$ by the real constant $\log c$ and then exponentiating. The log fragment is valid and its output is in the smaller strip $|\mathop{\mathrm{Im}}\mathop{\mathrm{Log}}F|<\pi/2$. This scaling gadget does not use $cF$ as a right operand. All fixed positive rational scalars needed below can be built from $1$: integers use binary arithmetic, and for the reciprocal of an integer $B>0$ one computes $\exp(D(0,\log B))$ on real constants. Positive real multiplication uses the log-add-exp recipe of [Issue #21](global-eml-recursion-and-branch-cost.md#principal-choices-and-finite-alphabet-bounds) for the positive constants at hand.

Let $0<r\le\pi$. Pick positive integers $C>r$ and $B>2(1+r)$. Shift $x$ to $F=x+C$ using the strip shift: on the open disk $|\mathop{\mathrm{Im}}x|<\pi$ even at $r=\pi$. Now $\mathop{\mathrm{Re}}F>0$. Scale by $1/B$ and compute $D(F/B,C/B)$ to obtain $W=x/B$, with $|W|<1/2$. The minuend has positive real part and the subtrahend is real. This initial normalisation uses no logarithm of $x$ itself, so it remains valid at zero when zero belongs to the disk.

Here is a constant-size squaring fragment on the invariant region $|W|<1/2$.

1. Shift by $1$ to obtain $A=1+W$. Then $\mathop{\mathrm{Re}}A>1/2$, $|\mathop{\mathrm{Im}}A|<1/2$, and $|\arg A|<\pi/4$. Form $Q=\mathop{\mathrm{Log}}A$. Since $\mathop{\mathrm{Re}}Q>-\log 2$, the shift $Q+2$ has positive real part. Use $\mathop{\mathrm{Add}}(Q+2,Q)$ and shift down by $2$ to obtain $2Q$, whose imaginary part is strictly between $-\pi/2$ and $\pi/2$. Exponentiating produces $A^2$, with positive real part since $|\arg A|<\pi/4$.
2. Scale $A$ by $2$ as above and use $D(2A,1)=2A-1$. The result has imaginary part of magnitude less than one. Therefore $D(A^2,2A-1)=W^2$ satisfies both subtraction requirements. Its output again has modulus less than $1/2$.

Every shift, log and subtraction invoked in these steps meets the stated right-operand conditions, including the inner reflections. After $n$ such steps we have $W_m=(x/B)^m$. Shift by one, scale the resulting right-half-plane wire by the positive constant $B^m$, and subtract $B^m$ using $D$. This gives $x^m$ without ever taking a log of the final output. The constant $B^m$ can be formed by $n$ closed positive-real squarings of $B$. Any additional scalar wires for the final scaling can be built with fixed overhead from $B^m$: take its real log and add $1$ before taking the log of that positive scalar for the shift reflection, using the fixed constants and positive-real fragments above. Thus the total bound is $O(n)$ principal gates for each fixed disk in this range. The construction gives a polynomial even on disks containing zero, including the case $m=2$. At $r=1$ it works throughout the disk as inputs approach zero. It does not match the faster bound proved above for $r<1$.

## The radius-one boundary

This exploration under [Issue #78](https://github.com/barriecooper/computational-representation-theory/issues/78) starts from the [PR #77 merge](https://github.com/barriecooper/computational-representation-theory/commit/1e2e4e516e2c6ffd736a385232c5a297dacdc1fe) and its [independent review](https://github.com/barriecooper/computational-representation-theory/pull/77#issuecomment-7339414349). The researcher accepted the reviewed prose as a partial outcome. [PR #79 acceptance](https://github.com/barriecooper/computational-representation-theory/issues/78#issuecomment-7339849858) Set $U=D(1,1)$ and write $L=\mathop{\mathrm{Log}}z$. The uniform $O(n)$ upper bound above applies. The accepted logarithmic count on fixed smaller disks and the conditional multiplicity bound at an interior zero are recorded in the [Lean evidence](../../../lean/README.md#logarithmic-disk-power-bounds).

### Inverse powers and the principal cut

The sign-reversed version of the shifted-log construction gives a uniform $O(\log(n+1))$ circuit for **inverse powers** $z^{-m}$ on $U$. Take the fixed integer $a=1>\log 2$. Then $S=a-L$ has positive real part on all of $U$. Obtain $L$ by the three-gate log, and use the strip reflection $R_a(L)=S$, since $|\mathop{\mathrm{Im}}L|<\pi/2$. Scale $S$ by $m$ with the positive-real scaling fragment, subtract the real scalar $ma$ from the right-half-plane wire $mS$, and exponentiate the result $-mL$ on the left. The fixed-shift scalar recipes above supply the constants from one using $O(\log(n+1))$ gates. The same argument works for any fixed upper bound on $|z|$ in the principal slit domain, with $a$ chosen accordingly. For $m=2^n$ on $U$, the [Lean theorem](../../../lean/Incidence/PrincipalEMLLogDiskPower.lean#L183) checks a uniform stored-gate bound of `40 + 44 * (1 + Nat.log 2 (n + 1))`.

Reflecting $mS$ to perform the opposite subtraction would use $\exp(mS)$ as a right operand. The angles $\theta$ of $z$ range over $(-\pi/2,\pi/2)$, with $0<|z|<2\cos\theta$ at each angle. At $\theta=\pi/m$ for $m>2$, $\exp(mS)$ lies on the negative real axis. Inverting the final inverse power by the standard log-negate-exp recipe also fails: $z^{-m}$ lies on the cut at the same input. More generally, splitting $m$ into factors cannot justify taking the principal log of an intermediate $z^k$ for $k>2$, since $\theta=\pi/k$ gives the same failure. The case $k=2$ is safe for a single such log but does not remove the need to control later powers. The normalised repeated-squaring construction avoids these log operands by keeping its arithmetic wires small.

### A boundary bound for reachable logarithm operands

Lean checks the two-sided estimate in [`slitPlane_boundary_bounds`](../../../lean/Incidence/PrincipalEMLBoundary.lean#L28), its circuit consequence in [`DefinedOn.exp_re_ge_boundary`](../../../lean/Incidence/PrincipalEMLBoundary.lean#L131), and the power obstruction in [`not_represents_power_final_exp`](../../../lean/Incidence/PrincipalEMLBoundary.lean#L360). The final-gate hypothesis requires its right wire to evaluate to one on the whole disk.

Every reachable wire in a defined principal constant-one circuit is real on $0<x<2$, by induction. In particular a reachable right operand $V$ is positive on that interval and is holomorphic with values in the principal slit plane on $U$. Let $b=\sqrt{V(1)}>0$ and $H=\exp(\tfrac12\mathop{\mathrm{Log}}V)$. Then $\mathop{\mathrm{Re}} H>0$. Apply the classical [Schwarz lemma](https://www.iitg.ac.in/rksri/MA547%20Complex%20Analysis%20lecture%20notes%202025.pdf#page=74) to

```math
w\longmapsto \frac{H(1+w)-b}{H(1+w)+b}.
```

It is a disk self-map fixing zero. On $0<x<1$, the real quotient has magnitude at most $1-x$. Solving the two inequalities and squaring gives

```math
 V(1)\left(\frac{x}{2-x}\right)^2
 \le V(x) \le
 V(1)\left(\frac{2-x}{x}\right)^2 .
```

Thus for any gate $Y=E(A,V)$ and $0<x<1$,

```math
Y(x)\ge 2\log x-\log(4V(1)).
```

Here $\exp A(x)>0$ and the upper bound on $V$ controls the negative logarithm. For any circuit wire $Y$, including a coordinate or constant leaf, this yields $\exp Y(x)\ge c x^2$ for some $c>0$ depending on the circuit and wire.

Consequently $z^m$ for $m>2$ cannot be returned by a final $E(Y,1)$. In particular $mL$ itself cannot be a wire, regardless of how the shifted-log construction is rearranged. The power-two threshold is attained in both estimates. The inverse construction gives $V=z^{-2}$, which is principal-safe because $|2\arg z|<\pi$. It can be used in $E(1,V)=e+2L$. Subtract the fixed real shift $e$ by the strip shift and exponentiate on the left to produce $z^2$. The right operand $V(x)=x^{-2}$ has the limiting growth exponent two. Lean checks the inverse-square witness, its safety as a right operand, and its exact inverse-quadratic growth. The shifted inverse-square recipe remains a prose argument. Lean checks a separate threshold witness: take the existing circuit for $z^2$, apply the principal log (safe because $|2\arg z|<\pi$), and append a pure exponential with right operand one. Its left exponential equals $x^2$ on the real radius, so the relative error from one is identically one. [Checked boundary declarations](../../../lean/README.md#radius-one-boundary-growth)

A representation of $z^m$ for $m\ge 2$ excludes a leaf output by evaluation at $x=1/2$. For its final gate $E(Y,V)$, the operands are real and $V(x)>0$ on $0<x<1$. Lean checks

```math
\frac{\log V(x)}{\exp Y(x)}=1-\frac{x^m}{\exp Y(x)},\qquad
0<1-\frac{\log V(x)}{\exp Y(x)}\le \frac{x^{m-2}}{c}.
```

Here $c>0$ is the left wire’s constant in $\exp Y(x)\ge c x^2$. For $m>2$ the ratio tends to one from below and $V(x)>1$ eventually. Since $x^m\le 1$ and $V(x)\le 4V(1)/x^2$, the same identity gives $\exp Y(x)\le A+2\log(1/x)$ with $A=1+\log(4V(1))$ throughout $0<x<1$. On $0<x\le e^{-1}$ this is at most $(2+|A|)\log(1/x)$. [Checked boundary declarations](../../../lean/README.md#radius-one-boundary-growth)

The boundary estimate needed for a pointwise gate lower bound would bound the vanishing order of a **nonzero** final residual $\exp Y-\mathop{\mathrm{Log}}V$ in terms of the stored gate count. An explicit finite bound would bound the representable exponents at a given budget, while a quantitative rate would determine what lower bound follows for individual indices. The real-axis growth estimates alone permit arbitrary order: with $Y=0$ and $V=\exp(1-(z/2)^m)$, the principal logarithm equals its exponent on $U$, and the residual is exactly $(z/2)^m$. The checked analytic example satisfies the slit-plane and real-axis hypotheses. It makes no assertion about the circuit cost of producing $V$. [Investigation record](../../research/notebook/2026-12-03.md)

The interior-zero multiplicity argument uses a finite analytic trajectory through zero, including reciprocal coordinates for the right operands. A polynomial output alone gives no such extension. For an explicit example put $T=E(1,z)=e-L$, which has positive real part and diverges on the positive radius. Use its principal log and form $E(\mathop{\mathrm{Log}}T,X(T))=0$, since $|\mathop{\mathrm{Im}}T|<\pi/2$. This gives a reachable zero wire, and exponentiating it gives a wire of value one. Redirect a reachable one reference in a positive-depth polynomial witness to that wire. The output remains the same polynomial, while $T$ is still reachable and the right operand $z$ vanishes at the boundary, so its reciprocal has a pole there. This demonstrates the missing extension hypothesis for a given witness. It leaves open whether a budget-controlled replacement or a boundary multiplicity estimate is possible. Binyamini's [Corollary 1](https://arxiv.org/pdf/1406.1858) estimates order at a point of a nonsingular polynomial trajectory. The disk argument here uses the Schwarz lemma in place of such an initial point, with a conclusion about growth and cancellation.

### Exhaustion and gate counts

For a fixed $n$, the minimum reachable count on $U$ equals the supremum of the minimum reachable counts on the concentric disks $D(1,r)$, $0<r<1$. To see this, suppose the counts on an increasing exhaustion are bounded by $s$. Prune unreachable vertices, identify equal input leaves, and label gates in rank order. Only finitely many such syntax tables with at most $s$ gates remain. One table recurs on an unbounded subsequence of the exhaustion, so its deterministic principal evaluation is defined and equals the target on the union, which is $U$. Restriction gives the other inequality. The same minimum is obtained for stored gates, because pruning preserves definedness of the output and never increases cost.

Issue #98 checks the [stored-budget equivalence for an arbitrary fixed observable](../../../lean/Incidence/PrincipalEMLExhaustion.lean). The formal normalization keeps every stored gate, and the proof puts a counterexample to each candidate table in one smaller concentric disk if no table works on the full disk. The equivalence at every finite budget expresses equality of the full-disk minimum stored count and the supremum of the smaller-disk minima in the extended naturals, taking the minimum to be infinity when no circuit exists. The reachable-count formulation above uses the reviewed pruning argument.

On the full disk, the original shift $a+L$ has negative real part on $0<x<e^{-a}$ for every fixed $a$. On smaller disks the known $A_r+O(\log(n+1))$ bound has a radius-dependent scalar synthesis term. It does not supply a single budget for this exhaustion argument. Pointwise neighbourhood witnesses are weaker still, since one table recurring on a set of neighbourhoods need not cover any concentric exhaustion. Here the literal one and the principal branch rule need no scalar labels or lift indices. Synthesised scalar gates count in the budget. The finite-table step cannot be used unchanged with arbitrary scalar labels or encoded branch choices, and it gives no bound on arithmetic precision or evaluation time.

Lean certifies the stored-gate counting bound. Pad a ranked table to $s$ gates with unused gates, preserving the entire partial evaluation. Each of the $2s$ ordered operands and the designated output can be encoded by one of $s+2$ indices. This gives an upper bound $B(s)=(s+2)^{2s+1}$ even before enforcing the earlier-reference constraints. Fix a real evaluation point in $(0,1)$ inside the disk. The values of $x^{2^n}$ strictly decrease with $n$, so a padded table can witness at most one index. Thus among $1\le n\le N$ at most $B(s)$ indices have cost at most $s$. For $N\ge2$, whenever $B(s)^2\le N$, at least $N-\lfloor\sqrt N\rfloor$ of the first $N$ indices have cost greater than $s$. For example, $s=1$ satisfies this test from $N=729$ onward. The proof applies at radius one and every fixed smaller positive radius. [Checked counting declarations](../../../lean/README.md#finite-principal-eml-tables-and-concentric-exhaustion)

The asymptotic consequence is a prose derivation from the checked inequality. Put $L=\log N$ and take $s=\lfloor L/(8\log L)\rfloor$ for $L\ge 16$. Then $s+2\le L$ and

```math
\log B(s)=(2s+1)\log(s+2)\le L/4+\log L\le L/2.
```

For the last step use $\log L=\log 16+\log(L/16)\le \log 16+L/16-1\le L/4$, since $\log 16<4$ and $L\ge16$. Consequently at most $\lfloor\sqrt N\rfloor$ indices have cost at most $s$. The other indices have cost greater than $L/(8\log L)$ because their costs are integers. This yields an $\Omega(\log N/\log\log N)$ bound outside $O(\sqrt N)$ exceptional indices in the first $N$. A growing pointwise lower bound for each index remains open.

The optimal radius-one count remains open. In particular, these results leave open a uniform $O(\log(n+1))$ positive-power construction using cancellation and a boundary lower bound that would rule it out.

## Sharp disk obstruction for principal semantics

Let an open domain contain zero. If a reachable gate has the coordinate leaf as its right operand, the circuit is undefined at zero. With that possibility excluded, any use of the input by a gate is through the first argument of EML and hence through $\exp(x)$. For any two points $x,x+2\pi i$ in the domain, all reachable nonleaf wires have the same values at the two points by topological induction. Constant leaves agree and occurrences of the coordinate on the left give equal exponentials. The right operands then agree, so the deterministic principal log gives equal values. The argument would fail for lifts allowed to vary by analytic continuation: on any domain the exponential of the coordinate admits the holomorphic logarithm $x$, whose values at the pair differ.

If $r>\pi$, the disk $D(1,r)$ contains zero and its overlap with its translate by $2\pi i$ is nonempty and open. If a principal circuit computes a polynomial there by a nonleaf output, the polynomial satisfies $p(x+2\pi i)=p(x)$ on an open set and hence identically. A nonconstant polynomial has a nonzero highest-degree term in this difference, so $p$ must be constant. A coordinate-leaf output is possible but is never $x^m$ for $m\ge2$. Combined with the construction, the sharp range for principal power circuits on these disks is $0<r\le\pi$. The open disk at $r=\pi$ contains no pair separated by the full period. This argument does not use the punctured-plane obstruction.

For existential holomorphic lifts the same normalised squaring construction works on every finite disk. The only step that used the strip bound on the original coordinate was the initial shift of $x$. In its two reflections choose the input argument itself as the holomorphic log of its exponential, regardless of the cut. All subsequent wires satisfy the bounds already checked. There is no single circuit on the whole plane for the powers: the [global direct EML classification](global-eml-recursion-and-branch-cost.md#exact-recursion) applies on the plane as well as the punctured plane. Domain-dependent constants and topology matter in this distinction.

## Domain of a circuit and budgeted representability

For fixed principal syntax the defined locus is open, by topological evaluation and openness of the log domain. Two restrictions of that evaluation agree on overlaps, so the connected component containing a base point is the largest connected domain for that fixed syntax and branch rule. A budgeted pointwise locus can instead use different circuits on different neighbourhoods. Even the same observable on overlaps need not extend any particular internal representation. In the existential branch model, logarithms agreeing near $1$ can extend to two different slit domains whose union is $`\mathbb C^*`$, with no common logarithm on the union.

For the pinned power compiler the [redundant last correction](principal-local-powers.md#pinned-multiplication-at-the-base-point) subtracts zero but forces a log of $mL+e-1$. Redirecting the output of the multiplication fragment to the preceding correction and pruning unreachable gates preserves the germ and cannot increase gate count. It removes that specific zero test from the reachable domain conditions. It does not by itself certify a new maximal domain, since every remaining principal operand still needs checking. The normalised squaring witness is an alternative with explicit domain guarantees, not an assertion about minimum cost or about a single optimal circuit for all neighbourhoods.

The [finite–finite comparison](principal-local-powers.md#description-size-and-a-finite-global-comparison) still uses the enlarged arithmetic/exp/log class, where repeated squaring is globally available. No direct EML finite global witness on $`\mathbb C^*`$ is supplied by the disk results. Principal representability on the full right half-plane and full slit plane, faster gate bounds on disks meeting the origin, and numerical evaluation and verification costs remain open here.
