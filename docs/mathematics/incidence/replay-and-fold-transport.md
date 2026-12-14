# Transport through polynomial replay and coherent copies

The marked objects are the indexed product programs, their actual affine operand slots and readouts, and their coefficient directions. The [chronological transfer](register-quiver-transfer.md) computes the derivative from propagation, injection and readout. This note compares those data under two specified transformations.

## Replay after supplied readouts

Let $S$ be a $k$-product source program over $s$ input coordinates. For each of the $r$ inputs of a $t$-product target program $P$, choose an affine readout $T_i$ of $S$. This gives the polynomial substitution $\phi$ with $\phi(X_i)=S.\mathrm{output}(T_i)$. Use the supplied affine forms to replace the input coefficients at each target stage and readout. Old target register coefficients retain their relative slots. Since a push inserts the newest register first, each stage's register list consists of the replayed registers followed by the source registers. The explicit construction keeps $S$ as a syntactic prefix and uses $k+t$ products. This is a witness count with the coordinate block already supplied. The cost of obtaining suitable $S,T_i$ is a separate question. [Earlier replay and suffix tariff](quantitative-composition.md)

Freezing the prefix means its coefficient direction is zero and its supplied readouts stay fixed. The same slot formula defines a linear map $L$ on every target coefficient direction, including variations of baseline zero slots and of readout coefficients. Lean verifies the actual register and tuple baselines and the evaluation identity over dual numbers. In particular, writing $`\phi_*`$ for componentwise substitution on the output polynomial tuple,

```math
J_{\mathrm{replay}}L=\phi_*J_P .
```

This gives the forward kernel map, the forward map on the obstruction quotients by the corresponding images, and transport of a lift with its specified coefficient direction. If $\phi$ is injective, the converse kernel and liftability tests hold for the transported directions. The replay program has additional permitted directions, including through the source block. These tests concern the image reached by $L$.

The [joint replay continuation](joint-replay-obstructions.md) varies the actual prefix and supplied readouts and computes their relative contribution. The claims below record the fixed-prefix comparison.

For a control, a single square supplies $T=x^2$ to the target square. The two products give $x^4$. The target input-readout variation has derivative $X$, transported to $X^2$. Supplying the zero coordinate instead kills that nonzero target response. For the zero-product identity target, the replay reads the supplied square directly. Varying a constant slot of the prefix square adds the response $X$. With the prefix frozen, the replay responses in this identity control lie in the span of $1,X^2$, so this additional direction is distinct.

## Shared and duplicated squaring

The marked two-product program uses a single $x^2$ register twice in its final square. The marked three-product program computes two copies of $x^2$, then multiplies the copies. Both read out $x^4$. The fold goes from duplicated syntax to shared syntax, while the coherent state map goes from the shared state to the duplicated state. In chronological order this map is $\Delta(u,v)=(u,u,v)$. The last propagation coefficient is $2x^2$ in the shared system and the sum of the two contributions $x^2$ in the duplicated system. Lean verifies $A_{\mathrm{copy}}\Delta=\Delta A_{\mathrm{shared}}$. The general rectangular intertwiner result follows from the two-sided finite inverses of $1-A$; it handles differing nilpotence cutoffs.

The coefficient map sends the entire first-stage variation to the two copies. The additional earlier-register slot in the second copy is zero. Both perturbations of the final operand forms keep their constant and input slots and send the shared-register coefficient to the selected copy for that operand. Readout directions keep the shared final register and read the early register from one designated copy, with a zero slot for the other copy. This handles every permitted original slot. Lean checks the injection and readout identities and the resulting $J$ square for all these mapped directions. The other possible directions of the duplicated program need their own comparisons.

The duplicated state module splits into coherent states and the anti-diagonal states $(b,-b,0)$. Averaging the first two coordinates projects to the coherent state, and the difference gives the other component. The anti-diagonal is killed by propagation and readout, so the finite transfer preserves it as an output-blind state. Opposite coefficient perturbations of the two first stages inject precisely the associated anti-diagonal signal, and the induced output derivative vanishes. This calculation concerns the marked state representation. The counts two and three refer to the two constructed witnesses.

## Branch coherence and further comparisons

The arithmetic copy control is a deterministic instance of the [ordered fold and coherent-assignment distinction](folding-and-sections.md). For two actual holomorphic logarithm sections on a connected open, Lean checks that their difference is a single integral multiple of $2\pi i$ throughout the domain. The same integer witnesses equality of the difference under restriction. Agreement at one point forces coherence. The proof uses uniqueness for coordinate log sections from the maximal two-gate MEL analysis. On a disconnected extension, the existing folding example allows independent shifts on a new component and failure of descent. The existing incomparable seed-normalized maximal slit domains continue to constrain coherent global extension.

For richer diagrams an intrinsic coalgebra could record ordered cuts of a path and distinguish coherent duplication from aggregation. The coproduct, ground bimodule conventions and a twisting cochain would need definitions supported by the actual transformation. The existing diamond pairing and Hilbert identity serve as calibration. A second algebra obtained by dualization is optional when it gives a specific mathematical advantage. [Researcher clarification](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7458765618)

These comparisons preserve specified frame equations and direction maps. They leave semantic equivalence, general fold transport, simultaneous variation of the prefix and supplied readouts, and suffix tangent replay as separate questions. Analytic and geometric extension, effective complexity, and observer instrumentation and selective erasure retain their separate objectives. [Programme](../../research/programme.md)


[Issue #200](https://github.com/barriecooper/computational-representation-theory/issues/200) starts from accepted main commit `244ba7084f4151352f4da467bca72282f2cf6b7a`.
