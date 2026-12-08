# Principal local powers with an explicit encoding

[Topic overview](README.md)

This note addresses [Issue #25](https://github.com/barriecooper/computational-representation-theory/issues/25). Work with the direct constant-one EML gate $E(u,v)=\exp(u)-\mathop{\mathrm{Log}}v$, where $\mathop{\mathrm{Log}}$ is the holomorphic principal logarithm off the nonpositive real axis. The input base point is $1$, and $m=2^n$ for an integer $n\ge1$. The new arguments are unformalised. The encoding and explicit decoding argument here remain prose. Separate Lean developments check principal fragments and fixed-disk power bounds with the stated gate costs. [Checked principal statements](../../../lean/statements/eml.md#principal-eml-fragments)

## Pinned multiplication at the base point

Use the [principal closed scalar construction](global-eml-recursion-and-branch-cost.md#principal-choices-and-finite-alphabet-bounds) for $m$ and the three-gate log of the coordinate. The log germ $L=\mathop{\mathrm{Log}}x$ has value zero at $1$. In the pinned multiplication fragment, put $g=m$ first and $h=L$ second. The zero tests therefore select the unshifted $g$ and the shifted $h+1$. The fixed prelude builds $0,2,\log 2$. The two stored unit shifts are reflections through real constants applied to real base values. In these reflections the right operands are exponentials of real values or $1$, and the lifts are respectively those real arguments or zero. The log fragment selects right operands with base values $m$ and $1$ for the nonzero product, and the corresponding log values are $\log m$ and zero.

The sum of these log germs uses two subtraction fragments. In the pinned subtraction code, the first minuend is zero for negation and is shifted to $e-1$ before the chosen log. The second minuend is $\log m>0$. At base point the subsequent product is $m$. The three correction fragments then subtract $0,m,0$ from successive minuends with base values $m,m,0$, respectively. Their chosen-log operands at base point are $m,m,e-1$. The last uses the exceptional shift and undo shift. All stored reflections, including those in the unused alternatives, exponentiate real base values before using the exponential as a right operand. The inner log gadget for each chosen log likewise uses only its nonzero positive selected operand, $1$, and the exponential of a real base value. Hence all reachable right operands have positive base value and all prescribed lifts are real, so their period indices relative to the [deterministic reference](global-eml-recursion-and-branch-cost.md#cost-of-branch-choices) are zero. This uses the actual branches of the pinned fragments, rather than an inference from the multiplication output. A final gate $E(mL,1)$ uses $1$ as its right operand. Finitely many continuous germs with positive right values at $1$ therefore give a common principal neighbourhood for each $n$. See the [compiler source audit](../../evidence/README.md#principal-power-sources).

This particular pinned circuit has no fixed disk about $1$ on which all reachable gates are defined for every $n$. The third correction's selected log operand is $mL+e-1$ since the previous correction outputs $mL$, zero at the base point. It vanishes at $x=\exp(-(e-1)/m)$, which approaches $1$. The correction still selects this log even though it subtracts zero. Deleting it by an identity at the level of observables is a circuit change.

## An explicit circuit on one common disk

Write $X(B)=E(B,1)=\exp(B)$. The three-gate logarithm gadget is

```math
H=E(1,A),\qquad X(H),\qquad E(1,X(H))=\mathop{\mathrm{Log}}A .
```

On any domain where $\mathop{\mathrm{Re}} A>0$, the first log is principal and $|\mathop{\mathrm{Im}}H|<\pi/2$. The inverse identity $\mathop{\mathrm{Log}}(\exp H)=H$ holds there because the imaginary part lies in $(-\pi,\pi)$. The right operands in this gadget are $A,1,X(H)$ and all stay in the principal domain.

When $\mathop{\mathrm{Re}}A>0$ and $|\mathop{\mathrm{Im}} B|<\pi$, define

```math
D(A,B)=E(\mathop{\mathrm{Log}}A,X(B))=A-B .
```

The log in this formula is produced by the preceding gadget. The final right operand $X(B)$ stays off the cut and its principal log is $B$. This costs five gates. To produce $D(0,B)$, first use $D(e-1,B)$ and then shift down by $e-1$ via the two reflections $R_e(W)=E(1,X(W))$ and $R_1(W)=E(0,X(W))$ in that order. The scalar $0$ is supplied by the constant-one prelude. The scalar $e-1=R_e(1)$ is positive. Shifts and reflections keep the absolute imaginary part of their operands, so all right operands are still allowed when $|\mathop{\mathrm{Im}} B|<\pi$. This gives nine gates above the fixed constants. Thus

```math
\mathop{\mathrm{Add}}(A,B)=D(A,D(0,B))=A+B
```

costs fourteen gates under the same two hypotheses on $A,B$. It handles real signs or zeros in $B$, and the special $A=0$ case can instead use the same shifted subtraction on the outer call. The circuits below use the positive-real-part case for the outer call.

Take the fixed disk $|x-1|<1/4$. There $\mathop{\mathrm{Re}}x>0$ and the power series at $1$ gives $|L|=|\mathop{\mathrm{Log}}x|<-\log(3/4)<1/3$. Use the following gates or fixed fragments, with all scalar computations shared:

1. Compute $L$ by the log gadget and $S=\mathop{\mathrm{Add}}(1,L)=1+L$. Then $\mathop{\mathrm{Re}}S>2/3$.
2. Compute $Q=\mathop{\mathrm{Log}}S$ by the log gadget. It has $|\mathop{\mathrm{Im}} Q|<\pi/2$. Use $\mathop{\mathrm{Add}}(\log m,Q)$ and exponentiate to obtain $P=mS$. Here $\log m>0$ is a closed scalar, made by the same log gadget, and $\mathop{\mathrm{Re}}P>2m/3$.
3. Compute $D(P,m)=mL$. In the log gadget on $P$ the imaginary part of $\mathop{\mathrm{Log}}P$ remains bounded by $\pi/2$ regardless of $m$. The other final right operand is $X(m)$, a positive real constant.
4. Use $E(mL,1)=\exp(mL)=x^m$. There is no restriction on the imaginary part of $mL$: it is a left operand only.

The checks on the log, subtraction and addition fragments cover every right operand on the disk. In particular, moving a large variable intermediate to the left operand in the last step avoids any inverse-exponential branch requirement on it. Counting separately the shared closed scalar construction and fixed constants, the listed steps cost at most $3+14+3+14+1+5+1=41$ gates, with three additional gates for the closed log of $m$ if it was not already retained. The construction is principal on a fixed domain and has no nonzero period indices. At a different positive base point one could try a rescaled disk and adapt the input shifts. This note gives a fixed-point result at $1$, and the identities do not supply a principal compiler at arbitrary complex points.

## Description size and a finite global comparison

Construct the closed $m=2^n$ from the binary digits of $n$ as in the [principal scalar algorithm](global-eml-recursion-and-branch-cost.md#principal-choices-and-finite-alphabet-bounds). Its addition and multiplication routines use only real logs of positive operands, inverse exponentials of real arguments, and a fixed number of gates per arithmetic operation after the prelude. The arithmetic is exact in this model. Thus the whole principal circuit has $O(\log(n+1))$ gates and uses only the literal $1$. The domain and base point are fixed and the reference at each gate is deterministic.

In a binary gate table with a fixed gate alphabet, two explicit earlier wire indices per gate, a designated output index and a length header, the description has $O(\log(n+1)\log\log(n+2))$ bits as $n$ grows. This includes constant-sized index-zero fields if the schema has period fields, or omits them under fixed principal semantics. In a second, expressly macro-based encoding, use a fixed prelude, a binary digit stream of $n$ with a self-delimiting length, fixed templates for doubling and adding one on the current register, and a fixed final scalar and local-power template. A deterministic decoder expands the templates and assigns consecutive wire IDs, maintaining references to the fixed constants and the current register. Only the digit stream and its framing vary, giving $O(\log(n+1))$ bits with this decoder. It supplies the same expanded topology. Neither bound assumes uncharged large scalar literals or branch indices.

These are description bounds, with a uniform procedure to expand the circuit. They are separate from the cost of numerically evaluating complex exponentials and logarithms, certifying right-operand separation from cuts, or verifying an arbitrary claimed identity from encodings. Although the analytic proof above supplies nonvanishing, real magnitudes and derivatives can grow with $n$. Floating-point overflow in an exponential of a large positive constant would not be mathematical undefinedness. No exact bit-complexity bound for evaluation follows.

In the [enlarged arithmetic/exp/log model](effective-multiplicity-and-eml.md#addition-subtraction-and-free-affine-wires), apply the same fixed-literal and branch conventions. For a local upper bound, build $n$ by binary arithmetic on $1$, compute $m=\exp(n\mathop{\mathrm{Log}}2)$ using real positive operands, and return $\exp(m\mathop{\mathrm{Log}}x)$ on the same disk. Equivalently the principal EML construction compiles into exp, log and subtraction with a constant operation overhead. The local upper bounds on gates and on both descriptions hold in this model. Globally, $n$ repeated squarings give a witness with only multiplication and no branch fields. The effective multiplicity lower bound for the full enlarged class gives $\Omega(n/\log(n+2))$ global gates, including when all scalar and branch fields are charged or restricted as here.

For explicit tables charging at least one bit per gate, this gives a finite local–global gap also for description size, with global upper bound $O(n\log(n+1))$ in the explicit index schema. With a general macro decoder the gate lower bound need not imply a bit lower bound because a loop can generate many squarings from a short description. Direct EML has a different outcome: the [global polynomial obstruction](global-eml-and-integer-exponents.md#global-polynomial-obstruction) makes global cost infinite for this family. The finite–finite comparison is for the enlarged class.
