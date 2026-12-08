# Global holomorphic EML and exact integer exponents

[Topic overview](README.md)

This note answers [Issue #18](https://github.com/barriecooper/computational-representation-theory/issues/18) for the [direct EML models](effective-multiplicity-and-eml.md#direct-eml-gates). Only the input and scalar leaves are available, and there are no free affine wires. The arguments are unformalised. The exponential independence theorem and the upstream gadget bounds are cited at their points of use.

## Global polynomial obstruction

The winding argument from the preceding note extends every reachable wire of a global holomorphic witness on $`\mathbb C^*`$ to an entire function. At an EML gate $\exp(\exp(u)-z)=v$, the extended right operand $v$ is nowhere zero, including at the puncture. Its entire logarithm $h$ can be chosen to agree with the witness's $\exp(u)-z$. In particular, the holomorphic identity theorem may be applied on the entire plane if the observable agrees with a polynomial on $`\mathbb C^*`$.

Use the following one-variable case of Borel–Narasimhan exponential independence. If $f_1,\ldots,f_m$ are entire and the pairwise differences are nonconstant, the functions $\exp(f_i)$ are linearly independent over $\mathbb C[x]$. In Brownawell's Theorem 1, one takes the order parameter zero, since polynomial coefficients have order zero. The exponent zero may be included as a representative for the constants. Thus a finite sum of exponential terms with constant coefficients and a polynomial part can be compared by grouping exponents modulo additive constants. Within each group, $\exp(f+c)=\exp(c)\exp(f)$ gives the combined coefficient. After this grouping the polynomial part and every remaining nonconstant exponential coefficient are uniquely determined for the chosen representatives. See the [source audit](../../evidence/README.md#global-eml-sources).

Order the reachable wires topologically. Each entire wire has an expansion
```math
b+\sigma x+\sum_j c_j\exp(f_j),\qquad \sigma\in\{0,1,-1\},
```
with constant coefficients and with each $f_j$ an earlier wire. Constant exponents may be absorbed in $b$. The assertion holds for the input and scalar leaves. To prove the gate case, take the expansion of its nowhere-zero right operand $v$ and compare it with $\exp(h)$ for the chosen entire log. If $h$ is constant, the log is itself a constant. If $h$ is nonconstant, the coefficient on its exponential class must cancel against a term in $v$: otherwise the difference $v-\exp(h)=0$ violates independence. Hence $h=f_j+c$ for an earlier wire $f_j$ in the expansion of $v$. This step uses the exact identity and applies to arbitrary entire right operands produced by the circuit, including nested exponentials with cancellation.

The gate output is $\exp(u)-h$. In the constant case its polynomial slope is zero, and in the nonconstant case it is the negative of the slope of $f_j$. Its exponential terms have earlier wire exponents, including $u$ when nonconstant. This completes the induction. If a wire is a polynomial, independence against the constant exponent forces every nonconstant exponential group to cancel. Its polynomial therefore has the form $b+\sigma x$.

Consequently no $x^m$ with integer $m\ge2$ has a global holomorphic witness on $`\mathbb C^*`$ in either scalar model. A multiplication gadget defined for all pairs in $`(\mathbb C^*)^2`$ would also give such a squaring witness by restricting every wire to the diagonal. The result does not rule out multiplication on smaller domains. It relies on the direct EML gate and its allowable leaves. It does not cover the enlarged arithmetic/exp/log class in which multiplication is already a gate.

Simple growth arguments would not suffice for this conclusion. With $X(w)=E(w,1)$ using log $1=0$, the right operand $X(w)$ is globally allowed whenever $w$ is entire. In $E(1,X(w))$ one may use $w$ itself as the logarithm and obtain $e-w$, even when $w$ has very rapid growth. In contrast, the local power construction starts with $x$ as a right operand and its proposed logarithm has winding obstruction on $`\mathbb C^*`$. The independence argument addresses all alternate finite direct EML circuits as well as that particular failed global construction.

## Exact integers from the sole scalar one

Let $\tau=2\pi i$ and fix a positive integer $m$. In the following closed circuits every wire is a constant function, so any chosen compatible logarithm is a global constant branch. Write $E(u,v;h)=\exp(u)-h$ when $\exp(h)=v$. Define $X(w)=E(w,1;0)$ and $R(w)=E(1,X(w);w)=e-w$, using two gates for $R$. Then

```math
R(E(1,1;j\tau))=j\tau
```

uses three gates for each $`j\in\{1,m\}`$. The only right operands used so far are $1$ and exponentials.

For any nonzero constant $v$ already constructed, choose a logarithm $\ell$ of $v$. Compute $H=E(1,v;\ell)=e-\ell$, then apply $R(H)$ to recover $\ell$ in three gates total above the cost of $v$. This uses right operands $v$, $1$ and $X(H)$, all nonzero. Apply this to $m\tau$ and $\tau$. Subtract their logarithms using the [pinned 16-gate subtraction gadget](https://github.com/barriecooper/eml-theory/blob/ef17fcf2b2177ddc542d16a4a453faa1a0a774bc/lean/Formalisation/PointedSubtraction.lean), then apply $X$. The pinned gadget proves evaluation of the difference on constant input germs, including its exceptional-value shift. Keep the reachable part of that evaluation. By taking the values at the base point and using them as constant functions, each reachable right operand is the exponential of the corresponding constant lift, hence is globally nonzero. The result is $\exp(\log(m\tau)-\log\tau)=m$ for every pair of these chosen logarithms. The total is at most $6+6+16+1=29$ stored gates. All leaves are $1$. This construction computes exact integers, with no density or approximation premise.

The [116-gate local construction](effective-multiplicity-and-eml.md#a-costed-local-eml-construction) uses exponentiation of $m\log x$ and applies to any positive integer $m$ by using its scalar leaf in place of $2^n$. Append the closed synthesis of $m$ and redirect that scalar reference to its output, retaining the common constant-one leaf and substituting the same constant germ in the pointed multiplication gadget. The remaining references and chosen lifts still agree gate by gate. Equivalently this is an explicit witness of the scalar synthesis needed by the upstream constant-elimination result. The local section then costs at most $145$ stored gates, uniformly in $m$ and the base point. All its right operands are nonzero on a common sufficiently small neighbourhood, because the finite pointed evaluation supplies a logarithm germ for each. Together with the global obstruction, this gives uniformly bounded local gate cost and **infinite global cost** for every $m\ge2$ in the constant-one model. It yields no finite–finite gap.

The gate count excludes representation of the lifts. In the convention of an explicit binary period index, the lift $m\tau$ of $1$ alone uses $\lfloor\log_2 m\rfloor+1$ bits for the positive index, so it uses $n+1$ bits for $m=2^n$. Other choices in the ratio and local compiler still need a branch convention and certified evaluation. This counts the displayed index, with no lower bound for other encodings or other integer synthesis strategies. In particular the gate argument gives no uniformly bounded total description length, precision cost or effective certification algorithm. The structural construction works equally for rapidly growing positive integer families, with their index lengths accounted for in the same way. It does not use an exp tower as a source of exact integers.

For polynomial targets the obstruction supersedes the finite multiplicity lower bound in the direct model. Sharper bounds for nonpolynomial outputs or the enlarged gate class, a branch-encoded model and further homogeneous-parameter invariants are separate questions.
