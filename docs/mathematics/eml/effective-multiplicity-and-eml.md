# Effective multiplicity bounds and direct EML circuits

[Topic overview](README.md)

This note extends the [global cost and parameter jet results](global-cost-and-parameter-jets.md) in the scope of [Issue #15](https://github.com/barriecooper/computational-representation-theory/issues/15). This note records the prose treatment. The separate checked holomorphic EML encoding and near-zero lower bound retain the lift hypotheses and the explicit external multiplicity premise respectively. [Checked conditional bound](../../../lean/statements/eml.md#conditional-multiplicity-lower-bound) Bounds imported from the multiplicity literature and the upstream Lean-checked gadget are identified where used.

## Addition, subtraction and free affine wires

Enlarge the unary-input DAG class on $`\mathbb C^*`$ to the binary operations $+,-,\times$ and the unary operations exp and multivalued log. A free affine wire applies $w\mapsto aw+b$ to a single source, with arbitrary complex $a,b$. This includes constants and encompasses the previous scaling convention. A sum of two separate wires still requires a gate. Count reachable operation gates and require a single holomorphic assignment to them over the chosen domain.

Every global witness extends to entire functions gate by gate. The entire operations and affine wires preserve extension. At a logarithm gate its extended operand is nonzero on $`\mathbb C^*`$ and has winding zero there because the witness supplies a logarithm. Its order at zero equals its winding on a small circle. Hence it also avoids zero at the origin, and an entire logarithm can be shifted by a constant period to agree with the witness. See the [extension proof](global-cost-and-parameter-jets.md#unbounded-global-cost-on-the-punctured-plane).

For $n\ge2$, the local minimum for $x^{2^n}$ is exactly two. A local logarithm of $x$, a free scaling by $2^n$ and exponentiation attain it. Zero gates give an affine function. An addition, subtraction or multiplication gate with affine operands and output gives degree at most two. A nonconstant exponential case $Ae^{ax+b}+B$ cannot equal the target on an open set: entire continuation would give equality everywhere, but the exponential plus a shift omits $B$, which the monomial attains. In the logarithm case, the derivative of a nonconstant affine transform of a log of an affine operand is $Aa/(ax+b)$. Equality on an open set would force the polynomial identity $2^n x^{2^n-1}(ax+b)=Aa$, impossible for $aA\ne0$. The constant cases also fail.

To encode the differential equations uniformly, collapse each chain of free affine wires into one slope and intercept per operand port and one output pair. A scalar leaf can be encoded as a wire from $x$ with zero slope. With $s$ operation gates, include the input, at most $s$ gate values, at most $s$ reciprocal coordinates for logarithm operands, and at most $4s+2$ scalar coordinates for the port and output pairs. Their derivatives are zero. Thus the ambient dimension is at most $6s+3$. There are finitely many source-reference and gate-label patterns at each budget. Branch choices and chosen scalars enter through initial values.

Take $d\ge1$ to bound the total degrees of all current polynomial derivative expressions, starting with $x'=1$. An affine operand $W=aY+b$ has degree at most two and $W'$ has degree at most $d+1$. Addition and subtraction increase the derivative bound by at most one, multiplication by at most three, and exponentiation by at most two. At a logarithm, $R=1/W$ satisfies $R'=-R^2W'$ and $Z'=RW'$, increasing the bound by at most three. Thus all vector-field components have degree at most $3s+1$, and the affine output is a polynomial of degree at most two in the coordinates. The derivative-ideal argument applies with these coordinates. The explicit estimates below also bound the vanishing order of every nonzero global output.

## Direct EML gates

Now use the binary EML relation $\exp(\exp(u)-z)=v$, with unary input and either arbitrary complex scalar leaves or only the scalar $1$. There are no free affine wires in this model. Count reachable EML gates and require a holomorphic witness on $`\mathbb C^*`$ for all of them. Assume the predecessors of a gate have already extended to entire functions. The right predecessor $v$ is nonzero on $`\mathbb C^*`$ and its logarithm there is $\exp(u)-z$. As above, winding zero forces $v(0)\ne0$. Choose an entire logarithm $L$ of $v$ agreeing with $\exp(u)-z$ on $`\mathbb C^*`$, and extend $z$ by $\exp(u)-L$. This preserves the selected gate equation and works even when $u$ or the gate output has zeros.

For each gate include its output $Z$ and two auxiliary coordinates $H=\exp(u)$ and $R=1/v$. The differential rules are

```math
H'=Hu',\qquad R'=-R^2v',\qquad Z'=Hu'-Rv'.
```

Starting at degree one, each gate adds at most two to the maximum degree of the derivative polynomials, so the final bound is $2s+1$. The output polynomial has degree at most one. With arbitrary scalars, at most $2s+1$ scalar leaves can be reachable, by counting their references at operand ports or the output. Use a constant coordinate of derivative zero for each, giving dimension at most $5s+2$ including $x$ and the three coordinates per gate. For the constant-one model use $1$ directly as a polynomial constant instead. This gives dimension at most $3s+1$. Both encodings have finitely many patterns at fixed budget and give uniform multiplicity bounds across all admissible global witnesses, with separate bounds below.

## Explicit bounds

Work over $\mathbb C$. For a polynomial vector field of degree at most $q\ge1$ on $\mathbb C^N$, consider an analytic trajectory through a nonsingular point of the field, and a polynomial $P$ of degree at most $p$ with $p\ge N-1$. Assume its restriction to the trajectory is nonzero as a germ. The estimates of Gabrielov (Theorem 3, equation (7)) and Binyamini (Corollary 1, equation (4)) bound the order of the restriction by

```math
G(N,p,q)=2^{2N-1}\sum_{j=1}^{N}(p+(j-1)(q-1))^{2N},
\qquad
B(N,p,q)=2^{N+1}(p+(N-1)(q-1))^N,
```

respectively. See the [source audit](../../evidence/README.md#effective-multiplicity-sources). Constant coordinates and padding to a larger stated dimension by zero coordinates are permitted: the input component is always one, so the padded field is nonsingular at the initial point, even at $x=0$. Translation to that point preserves degree bounds. Our analytic parameter is the input coordinate, and the polynomial restriction is the extended output. Thus the multiplicity is precisely its order at the puncture.

With $p=N-1$ in all the padded cases below, the displayed Binyamini bound simplifies to $2^{N+1}((N-1)q)^N$:

| Class | Padded $N$ | $q$ | Order bound |
| --- | --- | --- | --- |
| Arithmetic, exp and log with free affine wires | $6s+3$ | $3s+1$ | $2^{6s+4}((6s+2)(3s+1))^{6s+3}$ |
| Direct EML with arbitrary scalars | $5s+2$ | $2s+1$ | $2^{5s+3}((5s+1)(2s+1))^{5s+2}$ |
| Direct EML with the sole scalar $1$ | $3s+2$ | $2s+1$ | $2^{3s+3}((3s+1)(2s+1))^{3s+2}$ |

The last row pads the natural dimension by one to keep $p\ge1$ even at zero gates. Substitution of the same $N,p,q$ into $G$ supplies the corresponding Gabrielov bounds. Each row therefore gives an explicit bound $M(s)$ computable from the budget alone. For any global representation of $x^{2^n}$ one must have $2^n\le M(s)$. In particular $n=O((s+1)\log(s+2))$ and any finite global cost is $\Omega(n/\log(n+2))$ as $n$ grows. Repeated squaring supplies a global upper bound $n$ in the enlarged arithmetic/exp/log class. The EML estimates are conditional on global representability. An order bound can rule out a gate budget but does not synthesise circuits, decide global existence, supply scalar descriptions or bound the bit complexity of verification.

## A costed local EML construction

For any base point $`a\in\mathbb C^*`$ pick a local holomorphic log $L$ of $x$. In EML notation $E(u,v)=\exp(u)-\log(v)$ with the chosen lift, build $H=E(1,x)=e-L$, then $X=E(H,1)=\exp(H)$ using log $1=0$, and $E(1,X)=e-H=L$ using $H$ as a logarithm of $X$. All three gates admit these holomorphic choices near $a$. To multiply $L$ by $2^n$, take the [pinned EML compiler](https://github.com/barriecooper/eml-theory/blob/ef17fcf2b2177ddc542d16a4a453faa1a0a774bc/lean/Formalisation/PointedArithmeticCompiler.lean) on a one-multiplication source whose two input germs are $L$ and the constant germ $2^n$. The declarations `compiled_eval`, `compiled_allStored` and `compiled_gateCount` provide a single compatible local evaluation at cost $3+109$ gates. Substitute the reference to the three-gate log construction for the first input and a scalar leaf for the second. Each compiled wire then represents the same germ as in the certified evaluation, by topological substitution with its prescribed lift. Finally exponentiate with $E(2^n L,1)$ using log $1=0$. The output is the germ of $x^{2^n}$, at cost at most $3+112+1=116$ gates.

Finitely many compatible germs have holomorphic representatives on a common neighbourhood after shrinking. This gives a local section and a uniform bound on local gate cost over $`\mathbb C^*`$ for the arbitrary-scalar model, with scalar encoding and branch search outside the gate count. Together with the global order bound, it excludes every fixed global budget for sufficiently large $n$. The singleton scalar model lacks the supplied leaf $2^n$. Applying the pinned compiler instead to $n$ repeated squarings of the input gives a local bound $3+109n$ with only the inserted $1$ leaf as a scalar, since the source has no scalar leaves. The arbitrary-scalar proof gives no constant bound in this submodel. Also the first log in the constant-cost construction has monodromy on $`\mathbb C^*`$. The local sections from the construction do not yield a global section. The [follow-up note](global-eml-and-integer-exponents.md) rules out global direct EML power witnesses in both scalar models and gives a constant gate bound for local constant-one witnesses.

## Highest homogeneous parameter coefficients

For regular normalised EML, let $T_k$ be the homogeneous part of input degree $k+1$ in the parameter coefficient of order $k$, as in the [jet recurrence](global-cost-and-parameter-jets.md#all-orders-of-regular-normalised-eml). Coherent unfolding with the same input and scalar interpretation gives the same holomorphic parameter germ by induction along the copied gates. Hence every coefficient, and in particular $T_k$, survives unfolding and the corresponding coherent folding. This comparison concerns the regular fixed branch.

Under regular composition, the highest allowed part can be calculated from the highest allowed parts of the two stages. Indeed a monomial of degree $r$ from order $j$ of the outer map contributes at order $k$ only by using inner coefficients whose indices sum to $k-j$. Its input degree is at most $r+k-j\le k+1$. Equality needs $r=j+1$ and maximal allowed degree in every inner factor. Thus one may compose the series of highest parts and extract order $k$, allowing cancellation at that order. This gives a rule for compatible ordered input and output coordinates and fixed regular syntax. It makes no classification claim for arbitrary graph quotients, alternate branches or singular changes of parameter.
