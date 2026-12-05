# Domain-dependent EML complexity

Fix a class of admissible circuits and count their stored gates. The global intrinsic cost is the minimum over witnesses defined on the whole domain, or infinity if none exists. At each point take the minimum over open neighbourhoods within the domain. The local cost is the supremum of those point costs, so each point can use its own neighbourhood and circuit.

## Two local gates and three global gates for $x^8$

In the ranked directed acyclic graph (DAG) class with multiplication, exponential and relational logarithm (MEL), leaves are the single input coordinate or arbitrary complex scalars. Multiplication has two ports, exp and log have one each, and every operand points to an earlier wire. Nonzero scaling at ports and the output is free. Reachable wires have holomorphic values satisfying the gate equations, and the cost counts all stored operation gates. For $x^8$ on the punctured plane choose a local holomorphic logarithm $L$ with $\exp L(z)=z$. One log gate followed by an exp gate with operand scaled by eight gives $\exp(8L(z))=z^8$. Globally the three gates $z^2,z^4,z^8$ are successive shared squarings, and the low-budget classifications give exact costs two locally and three globally. This is the checked full-class result of PR #111. The two-template identity example has a different witness class and the identity wire collapses that template gap when admitted. [Local cost](../../../lean/Incidence/MulExpLog.lean#L543) · [Global cost](../../../lean/Incidence/MulExpLog.lean#L435) · [Class and declarations](../../../lean/statements/incidence.md#connected-multiplication-exponential-logarithm-gap)

Issue #165 proves and conditionally certifies that the degree of any nonzero polynomial output is at most $2^s$ for $s$ reachable multiplications in the global MEL class. It gives global cost $n$ and local cost two for $z^{2^n}$ when $n\ge2$. The Lean degree and global cost theorems take classical exponential independence as an explicit premise. Branch extension and the local cost theorem are unconditional. [Proof and certification scope](global-mel-degree-filtration.md)

Issue #168 certifies a stronger transfer under the same independence premise. A global MEL polynomial with $s$ reachable multiplications has a shared arithmetic program with at most $s$ products of affine forms. [Arithmetic extraction and cost model](global-mel-arithmetic-extraction.md)

Issue #170 checks the multivariate arithmetic transfer under the same independence premise and derives the multivariate independence implication. Lean also unconditionally extends the actual torus witness, preserving the values of all reachable wires. [Multivariate proof, certification boundary and projective examples](multivariate-mel-arithmetic.md)

Issue #173 identifies the connected domains supporting a two-gate witness of $z^m$ for $m>4$ and checks principal slit maximality. The paper proof extends actual polynomial witnesses from exteriors and related domains and gives a winding-one counterexample to extension of an individual log wire. [Maximal MEL power domains](maximal-mel-domains.md)

## Principal EML disk bounds

In principal exp-minus-log (EML), the only operation gate is $E(x,y)=\exp(x)-\operatorname{Log}y$, with the scalar leaf $1$ and every reachable right operand off the nonpositive real axis. Write $n$ for the number of squarings in the target exponent $2^n$. For $n>0$, a circuit for the positive power $z^{2^n}$ exists on the open disk of radius $r>0$ centred at $1$ exactly when $r\le\pi$. For each fixed $0<r<1$ its checked upper bound is $A_r+44(1+\lfloor\log_2(n+1)\rfloor)$ stored gates. At $r=1$ the inverse power $z^{-2^n}$ has the bound $40+44(1+\lfloor\log_2(n+1)\rfloor)$. These are $O(\log(n+1))$ as $n$ grows, an upper bound in terms of the iteration depth. At radius one the optimal rate for positive powers stays open despite the checked final-gate cancellation and finite most-index counting results. [Disk powers](principal-power-domains.md) · [Sharp radius](../../../lean/statements/eml.md#principal-eml-periodicity-and-the-sharp-radius) · [Upper bound statements](../../../lean/Incidence/PrincipalEMLLogDiskPower.lean#L139) · [Boundary controls](../../../lean/statements/eml.md#radius-one-boundary-growth)

With compatible holomorphic lifts and $s$ distinct reachable gates, the checked polynomial ODE encoding uses $3s+1$ coordinates, vector field degree at most $s+1$ and readout degree at most one. For disks containing zero within the admissible radius, the checked lower bound of order $n/\log(n+2)$ for the power sequence takes `PolynomialMultiplicityEstimate` as an explicit premise. Global entire-extension and branch accounting arguments have separate external inputs and prose evidence. [Conditional lower bound](../../../lean/Incidence/HolomorphicEMLLogBound.lean#L85) · [Branch accounting](global-eml-recursion-and-branch-cost.md) · [Quantitative sources](../../evidence/README.md#quantitative-sources)


## In this folder

[Principal power domains](principal-power-domains.md) · [Constant-one local recipes](principal-local-powers.md) · [Bounded strips](bounded-strip-polynomials.md) · [Global lifts and branch costs](global-eml-recursion-and-branch-cost.md) · [Checked disk examples](../../../lean/Incidence/PrincipalEMLDiskPowerExamples.lean) · [Lean statements](../../../lean/statements/eml.md)

[Mathematics](../README.md) · [Repository home](../../../README.md)
