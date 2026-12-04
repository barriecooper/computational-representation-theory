# Polynomial degree in global MEL circuits

[EML overview](README.md) · [Issue #165](https://github.com/barriecooper/computational-representation-theory/issues/165)

A globally admissible circuit in the ranked multiplication, exponential and relational-logarithm (MEL) class on $\mathbb C^*$ has the following degree bound. If its output is a nonzero polynomial $P$ and its output cone contains $s$ multiplication vertices, then
$$
\deg P\le 2^s.
$$
For $z^{2^n}$ the minimum global stored cost is therefore $n$. The pointwise and uniform local costs are two for $n\ge2$, so the exact additive gap is $n-2$. This is a paper proof using classical exponential independence. The existing Lean result checks the full-class $z^8$ case independently. [Checked circuit class and finite case](../../../lean/statements/incidence.md#connected-multiplication-exponential-logarithm-gap)

## Model and extension of a specified witness

Use the actual [MELCircuit definition](../../../lean/Incidence/MulExpLog.lean). The circuit has finitely many vertices, one output vertex, and strictly decreasing rank along edges from a gate to its operands. Leaves are the coordinate $z$ or any complex scalar, including zero. A port reads a nonzero scalar multiple of the source wire, and the output has its own nonzero scaling. Each reachable vertex has a holomorphic wire on $\mathbb C^*$. For the scaled operand $G$ of a log gate and its wire $L$, the equation is $\exp L=G$. Any holomorphic branch satisfying this relation is admissible. The witness class charges **all stored operation vertices**. The degree estimate counts only the distinct reachable multiplication vertices and hence also bounds degree in terms of stored multiplications or total stored cost.

Every wire of this particular witness in the output cone extends to an entire wire. Process the cone by increasing rank, breaking ties arbitrarily. For a leaf use its prescribed entire function. For multiplication and exponential use the gate on its already extended, scaled operands. For a logarithm, $G$ is now entire and nonvanishing on $\mathbb C^*$ because $G=\exp L$ there. Since $G$ is not identically zero, in a disk about zero write $G(z)=z^r u(z)$ with $r\ge0$ and $u$ holomorphic and nonzero on a sufficiently small disk. Shrink the disk so $u$ has a holomorphic logarithm $K$ there. For example, choose a logarithm of $u(0)$ and add the principal logarithm of $u(z)/u(0)$ near $1$.

On the punctured disk, $\exp(L-K)=z^r$, so differentiation gives $(L-K)'(z)=r/z$. Choose a circle $z=\rho e^{it}$ inside the disk. Then $t\mapsto (L-K)(\rho e^{it})$ has derivative $ir$ and equal values at $0$ and $2\pi$. Thus $2\pi i r=0$, so $r=0$. Now $L-K$ takes values in $2\pi i\mathbb Z$ and is constant on the connected punctured disk. Adding that constant to $K$ extends the **given** $L$ and makes the equation hold across zero. This proof needs only a local logarithm of the nonzero factor and does not require choosing a new global branch. Zero-valued wires are allowed elsewhere. The resulting entire readout agrees with $P$ on $\mathbb C^*$ and hence at zero by continuity. [Existing winding and local-log lemmas](../../../lean/Incidence/HolomorphicSections.lean) · [Earlier extension via winding](global-cost-and-parameter-jets.md#unbounded-global-cost-on-the-punctured-plane)

## Exponential independence and two consequences

Use the polynomial-coefficient statement given on p. 2402 of Eremenko and Rubel. For nonzero complex polynomials $p_j$ and entire $g_j$, linear dependence over $\mathbb C$ among the functions $p_j\exp(g_j)$ forces two of the exponentials $\exp(g_j)$ to be proportional by a nonzero constant. The exponents may be arbitrary entire functions. Proportionality holds exactly when the exponent difference is constant. In one direction this follows from the exponential addition formula. In the other direction differentiate the nonzero constant $\exp(g_j-g_k)$ to see that $(g_j-g_k)'=0$. An equivalent form sufficient here is
$$
\begin{gathered}
g_1,\ldots,g_m\text{ entire and pairwise distinct},\qquad g_j(0)=0,\\
\sum_{j=1}^m p_j(z)\exp(g_j(z))=0\quad\text{for all }z\in\mathbb C
\quad\Longrightarrow\quad p_j=0\text{ for all }j.
\end{gathered}
$$
To deduce this form, discard any zero coefficients first. The surviving family would otherwise have a nontrivial dependence with scalar coefficients all one, and normalization at zero rules out proportional distinct exponentials. [Eremenko–Rubel, *On the Zero Sets of Certain Entire Functions*, p. 2402](https://www.math.purdue.edu/~eremenko/dvi/rubel.pdf#page=2)

Let $W$ be a complex vector space of entire functions containing the constants. Write $\mathcal E_D(W)$ for the functions admitting a finite sum of terms $p(z)\exp(g(z))$ with $g\in W$ and $\deg p\le D$. Allow zero polynomial coefficients and the empty sum. To put a sum in normal form, replace $g$ by $g-g(0)$ and multiply $p$ by $\exp(g(0))$. Combine equal normalized exponents and discard zero polynomials. The exponents stay in $W$, and grouping preserves the degree cap. Applying independence to the difference of two normal forms shows that at each normalized exponent their polynomial coefficients agree, treating missing terms as zero. In particular the zero function has empty normal form.

- **Logarithm recovery.** If $F\in\mathcal E_D(W)$ and an entire $H$ satisfies $F=\exp H$, compare the normal form of $F$ with the single term $\exp(H(0))\exp(H-H(0))$. The coefficient $\exp(H(0))$ is nonzero. Hence there is exactly one surviving term, its coefficient is the constant $\exp(H(0))$, and its exponent is $H-H(0)$. Thus $H\in W$. In particular a nowhere-zero entire member is a nonzero constant times $\exp(g)$ with $g\in W$, using the classical entire logarithm on the simply connected plane for that general statement. At a circuit log gate the entire $H$ is already supplied by the extension argument.
- **Polynomial extraction.** If $F\in\mathcal E_D(W)$ equals a nonzero polynomial $P$, compare with the single term $P\exp(0)$. The coefficient at normalized exponent zero is $P$ and every other coefficient is zero. The degree cap therefore gives $\deg P\le D$.

## Degree bound through the output cone

Choose a topological list of the reachable vertices. After processing its first $i$ vertices let $s_i$ be the number of multiplication vertices in that prefix, and let $W_i$ be the complex span of $1$ and the entire wires of that prefix. Maintain that every processed wire is in $\mathcal E_{2^{s_i}}(W_i)$. The spaces and degree caps are increasing. Finite sums and scalar multiplication preserve each $\mathcal E_D(W)$, so the prefix invariant also implies $W_i\subseteq\mathcal E_{2^{s_i}}(W_i)$.

- A leaf has a polynomial of degree at most one with exponent zero.
- A multiplication takes two scaled earlier wires. Distributing their finite sums multiplies polynomial coefficients and adds exponents. The exponent stays in the previous span and the coefficient degree grows from at most $2^{s_{i-1}}$ to at most $2\cdot2^{s_{i-1}}=2^{s_i}$.
- An exponential has coefficient one and exponent the scaled operand, which belongs to the previous span.
- At a logarithm, the scaled operand lies in $\mathcal E_{2^{s_{i-1}}}(W_{i-1})$. Its entire logarithm is the current wire. Logarithm recovery gives membership of this wire in $W_{i-1}$, so the previous span bound applies without increasing the coefficient cap. In particular the exponent used to recover this wire involves only earlier wires.

The output scale preserves the cap. Apply polynomial extraction to the resulting entire readout to obtain $\deg P\le2^s$. A shared operand can be used twice in the polynomial product while the multiplication vertex that uses it increases the prefix count just once. No formula unfolding is involved.

The same argument also bounds degree by $2^d$, where $d$ is the largest number of multiplication vertices on an output-to-leaf path. For a vertex $v$, take its exponent space to be the span of $1$ and its strict ancestors, meaning the vertices reached from $v$ by one or more operand edges. In rank induction the spaces of the operands are contained in this span. For a log gate every strict ancestor has multiplication depth at most that of the log gate, so their linear combinations obey its cap. For multiplication, doubling the maximum of the two operand caps is allowed by its one extra level. The leaf and exponential steps are unchanged. Strict rank makes each path simple, giving $d\le s$.

## Exact local and global minima

A global witness for $z^{2^n}$ must have at least $n$ reachable multiplications and hence at least $n$ stored operation vertices. A chain of $n$ repeated squarings with unit scales realizes the bound. Both ports of each squaring read the same previous vertex, as in [MELCircuit.chain](../../../lean/Incidence/MulExpLog.lean). Thus the intrinsic global cost on $\mathbb C^*$ is $n$.

For $m=2^n$ and every point of $\mathbb C^*$, choose a neighbourhood with a holomorphic logarithm $L$ of $z$. A log gate followed by an exp gate with port scale $m$ gives $\exp(mL)=z^m$. When $m>2$, no witness with at most one stored gate can give this monomial on a nonempty open subset of $\mathbb C^*$.

- A leaf readout or a multiplication of leaves gives a polynomial of degree at most two, so polynomial identity excludes equality.
- A scaled exponential of a scaled leaf is entire and nowhere zero. Equality on an open set would extend to the plane and contradict the zero of $z^m$ at zero.
- For a log gate read with output scale $\mu\ne0$, equality would imply $\exp(z^m/\mu)=G(z)$ on the open set, with $G(z)$ a scaled leaf. Both sides extend to entire functions, hence equality would hold everywhere. A coordinate leaf gives $G(0)=0$, which is impossible. A scalar leaf gives a constant, whereas $\exp(z^m/\mu)$ has derivative nonzero at $1$.

If the lone stored gate is unreachable, its readout is a leaf. The exclusions therefore cover the full competing class. For $n\ge2$ every point cost is two, and their supremum, the local cost in [IntrinsicCost](../../../lean/Incidence/IntrinsicCost.lean), is two. For $n=1$ a single squaring is optimal locally and globally by the leaf exclusion. For $n=0$ the identity leaf costs zero.

## Controls, provenance and certification boundary

- A global $\log(\exp F)$ can differ from $F$ by a constant period. Exponentials with opposite exponents can cancel under multiplication. Both cases are covered by normalization and keep constant branches inside the span. A log of the zero wire would violate its own equation. A log of the product $\exp(z^2)\exp(z)$ can produce $z^2+z$ plus a period, so one cannot use a monomial-only induction.
- A bound on polynomial coefficients alone does not pass through log for freely supplied exponents. For instance $\exp(z^N)$ has coefficient one and entire logarithm $z^N$. The prefix span is what charges this exponent to earlier wires in a circuit. On a small disk in $\mathbb C^*$, the cheap log–exp realization of $z^m$ has no multiplication gates. Its first log does not extend over the origin, so the global degree bound cannot be inferred from local equations.
- Henson, Rubel and Singer prove the normalized polynomial-coefficient normal form for arbitrary entire exponents in Theorem 1.1, and discuss its group-ring interpretation. The repository already uses the polynomial-coefficient independence result from Brownawell’s Theorem 1, whose introduction attributes that case to Narasimhan. Here the application is to the increasing span of the actual predecessor wires and a shared-gate resource count. The cited normal-form work is classical. This source comparison does not establish priority for the circuit consequence. [Henson–Rubel–Singer, §1](https://singer.math.ncsu.edu/papers/Henson_Rubel_Singer.pdf#page=3) · [Brownawell, pp. 968–969](https://doi.org/10.4153/CJM-1976-094-9) · [Existing independence ledger](../../evidence/README.md#global-eml-sources)
- The earlier differential-ideal proof gives a uniform vanishing-order bound at each fixed budget even for nonpolynomial outputs. The degree filtration gives exact minima for the polynomial power family without replacing that multiplicity result. PR #111 remains the independently checked finite full-class case. The bound here concerns the precise MEL witness model and gate metric. Principal constant-one EML, other domains, stronger addition-chain bounds, bit complexity and the permanent certificate are separate questions. [Earlier multiplicity proof](global-cost-and-parameter-jets.md#unbounded-global-cost-on-the-punctured-plane) · [PR #111](https://github.com/barriecooper/computational-representation-theory/pull/111)

## Proposed conditional Lean certification

Keep the normalized independence implication as the sole external premise. The following proposition definitions elaborate against the pinned library in the `Incidence` namespace. Their elaboration checks the interface.

```lean
open scoped BigOperators

def PolynomialExponentialIndependence : Prop :=
  ∀ (m : ℕ) (p : Fin m → Polynomial ℂ) (g : Fin m → ℂ → ℂ),
    (∀ i, Differentiable ℂ (g i)) →
    Function.Injective g →
    (∀ i, g i 0 = 0) →
    (∀ z, ∑ i, (p i).eval z * Complex.exp (g i z) = 0) →
    ∀ i, p i = 0

def MELDegreeTarget : Prop :=
  PolynomialExponentialIndependence →
    ∀ {V : Type} [Fintype V] (D : MELCircuit V) (p : Polynomial ℂ),
      p ≠ 0 →
      D.Assignment punctured (fun z => p.eval z) →
      p.natDegree ≤ 2 ^ Nat.card {v : V //
        D.dag.Reachable v ∧ ∃ n, D.dag.node v = .gate .mul n}
```

A bounded first certification would prove `MELDegreeTarget` in three stages.

1. Extend the reachable wires by rank. Use `AnalyticAt.exists_eventuallyEq_pow_smul_ne_zero_iff` for the local factorization, `AnalyticAt.clog` and the existing `local_log_section` for the chart, and adapt `log_monomial_deriv` and the existing circle argument to a circle of arbitrary sufficiently small positive radius. Then patch the actual branch inside the disk using the exponential period theorem. This leaves the analytic extension as a proof obligation and avoids requiring a separately formalized global primitive.
2. Use a finite family of polynomial coefficients and entire normalized exponents in a submodule of functions. Normalize and group by equal exponents under classical choice. Derive logarithm recovery and polynomial extraction from the premise. Polynomial degree inequalities and span induction cover the algebraic operations. The resulting theorem is existential, with no requirement for an effective test of equality between entire functions.
3. Transfer rank induction to the actual output cone using `operand_lt` and `MELCircuit.operand_reachable`. Relate the multiplication subtype cardinality to stored cost using the existing gate inclusion. A later corollary can reuse `MELCircuit.chain_within`, `intrinsic_le_iff` and `pointCost_le_iff` for the exact cost formulas. Leave the path-depth refinement until the charged-count theorem is in place.

The pinned source contains analytic factorization, identity, exponential period and circle derivative lemmas. The targeted library search did not locate the required Borel independence theorem. This checkpoint records the proof and a conditional certification target. It leaves new Lean declarations and any Nevanlinna formalization for a separate decision.
