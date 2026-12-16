# Local and global costs of analytic circuits

Can a function be cheaper to compute near each point than on its entire domain? Around a nonzero complex number we can choose a logarithm. Taking that choice around zero changes its value. The cost of a circuit can depend on whether it must work all the way around.

Fix a class of admissible circuits and count their stored gates. Lean defines intrinsic cost as an infimum in the extended naturals over witnesses defined on the whole domain. A nonempty witness class has an attained minimum because stored costs are natural numbers. The empty class has infimum infinity. Point cost is the infimum over open neighbourhoods within the domain, and local cost is the supremum of point costs (zero on an empty domain). Each point can use its own neighbourhood and circuit. [Cost definitions and finite-budget characterization](../../../lean/CRT/Representations/Sections/IntrinsicCost.lean#L30)

[Shared holomorphic lifts](jet-matching.md) use the same principal evaluation semantics to test compatible coefficient changes on a fixed bank of circuits. The metric there measures repair of output coefficients.

## Two local gates and three global gates for $x^8$

In the ranked directed acyclic graph (DAG) class with multiplication, exponential and relational logarithm (MEL), leaves are the single input coordinate or arbitrary complex scalars. Multiplication has two ports, exp and log have one each, and every operand points to an earlier wire. Nonzero scaling at ports and the output is free. Reachable wires have holomorphic values satisfying the gate equations, and the cost counts all stored operation gates. For $x^8$ on the punctured plane choose a local holomorphic logarithm $L$ with $\exp L(z)=z$. One log gate followed by an exp gate with operand scaled by eight gives $\exp(8L(z))=z^8$. Globally the three gates $z^2,z^4,z^8$ are successive shared squarings, and the low-budget classifications give exact costs two locally and three globally. Lean checks the full-class result unconditionally in `mel_power8_connected_gap`. The two-template identity example has a different witness class and the identity wire collapses that template gap when admitted. [Local cost](../../../lean/CRT/Analytic/MEL/Results/PowerEight.lean#L61) · [Global cost](../../../lean/CRT/Analytic/MEL/Results/PowerEight.lean#L39) · [Joint statement](../../../lean/CRT/Analytic/MEL/Results/PowerEight.lean#L68) · [Accepted verification](../../evidence/README.md#connected-intrinsic-circuit-gap) · [Class and declarations](../../../lean/statements/incidence.md#connected-multiplication-exponential-logarithm-gap)

Under the stated polynomial-coefficient exponential independence premise, Lean certifies that any nonzero polynomial output of a global MEL circuit with $s$ reachable multiplications has degree at most $2^s$, and that $z^{2^n}$ has global cost $n$ for $n\ge2$. Lean checks branch extension and the exact local cost of two unconditionally. [Proof and certification scope](global-mel-degree-filtration.md)

Under the same independence premise, a global MEL polynomial with $s$ reachable multiplications has a shared arithmetic program with at most $s$ products of affine forms. [Arithmetic extraction and cost model](global-mel-arithmetic-extraction.md)

The [multivariate argument](multivariate-mel-arithmetic.md) checks the multivariate arithmetic transfer under the same independence premise and derives the multivariate independence implication. Lean also unconditionally extends the actual torus witness, preserving the values of all reachable wires.

The [domain classification](maximal-mel-domains.md) identifies the connected domains supporting a two-gate witness of $z^m$ for $m>4$ and checks principal slit maximality. The paper proof extends actual polynomial witnesses from exteriors and related domains and gives a winding-one counterexample to extension of an individual log wire.

## Principal EML disk bounds

In principal exp-minus-log (EML), the only operation gate is $E(x,y)=\exp(x)-\mathop{\mathrm{Log}}y$, with the scalar leaf $1$ and every reachable right operand off the nonpositive real axis. Write $n$ for the number of squarings in the target exponent $2^n$. For $n>0$, a circuit for the positive power $z^{2^n}$ exists on the open disk of radius $r>0$ centred at $1$ exactly when $r\le\pi$. For each fixed $0<r<1$ its checked upper bound is $A_r+44(1+\lfloor\log_2(n+1)\rfloor)$ stored gates. At $r=1$ the inverse power $z^{-2^n}$ has the bound $40+44(1+\lfloor\log_2(n+1)\rfloor)$. These are $O(\log(n+1))$ as $n$ grows, an upper bound in terms of the iteration depth. At radius one the optimal rate for positive powers stays open despite the checked final-gate cancellation and finite most-index counting results. [Disk powers](principal-power-domains.md) · [Sharp radius](../../../lean/statements/eml.md#principal-eml-periodicity-and-the-sharp-radius) · [Upper bound statements](../../../lean/CRT/Analytic/EML/Results/LogDiskPower.lean#L139) · [Boundary controls](../../../lean/statements/eml.md#radius-one-boundary-growth)

With compatible holomorphic lifts and $s$ distinct reachable gates, the checked polynomial ODE encoding uses $3s+1$ coordinates, vector field degree at most $s+1$ and readout degree at most one. For disks containing zero within the admissible radius, the checked lower bound of order $n/\log(n+2)$ for the power sequence takes `PolynomialMultiplicityEstimate` as an explicit premise. Global entire-extension and branch accounting arguments have separate external inputs and prose evidence. [Conditional lower bound](../../../lean/CRT/Analytic/EML/LogBound.lean#L85) · [Branch accounting](global-eml-recursion-and-branch-cost.md) · [Quantitative sources](../../evidence/README.md#quantitative-sources)


## In this folder

[Principal power domains](principal-power-domains.md) · [Constant-one local recipes](principal-local-powers.md) · [Bounded strips](bounded-strip-polynomials.md) · [Global lifts and branch costs](global-eml-recursion-and-branch-cost.md) · [Checked disk examples](../../../lean/CRT/Examples/Analytic/EML/DiskPowerExamples.lean) · [Lean statements](../../../lean/statements/eml.md)

[Mathematics](../README.md) · [Repository home](../../../README.md)
