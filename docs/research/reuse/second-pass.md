# Try the same import on new data

Start at the [question index](../../../lean/statements/README.md#find-a-result-by-question). Each example below is a separate Lean file with one import. Before running it, predict which conclusion would survive a change of model.

- [Character](Character.lean.in) specializes the separation family to dimension twelve. Even matching every characteristic polynomial leaves opposite answers to feasibility in closure at six products.
- [Products](Products.lean.in) keeps four low coefficients. Four products reach the closure in the stated box. Exact equality would force seven or more.
- [Repair](Repair.lean.in) uses two edges of lengths two and three and rises five and five. It proves the harmonic energy is twenty and proves feasibility **iff** the uniform rate is at least two. Try replacing the second length by zero. The positivity proof should fail before either price can be inferred.

Run from the repository root with Git, Bash and Elan. The example files here use the library at [the selective import merge](https://github.com/barriecooper/computational-representation-theory/commit/de9d4a4f47ae99bb510a829eec961dd2de6c6576). It uses Lean 4.36.0. This reuses the [client manifest template](../library-audit/client/lakefile.toml) in a fresh directory. Allow room for the pinned packages and build, or use [warm inputs](../../contributing/development-environment.md#space-and-warm-starts).

```bash
set -eu
src=$PWD/docs/research/reuse
rev=de9d4a4f47ae99bb510a829eec961dd2de6c6576
client=$(mktemp -d)
git show "$rev:lean/lean-toolchain" > "$client/lean-toolchain"
sed "s/^rev = .*/rev = \"$rev\"/" docs/research/library-audit/client/lakefile.toml > "$client/lakefile.toml"
cd "$client"
unset LEAN_PATH LEAN_SRC_PATH
lake update
test "$(git -C .lake/packages/crt rev-parse HEAD)" = "$rev"
lake build CRT.Algebraic.Deformation.Lifting.PrimarySeparation \
  CRT.Algebraic.Deformation.Lifting.TruncatedMultiplication CRT.Algebraic.Affine.CycleHarmonic
for name in Character Products Repair; do
  cp "$src/$name.lean.in" "$name.lean"
  lake env lean -DwarningAsError=true "$name.lean"
done
```

Expect three silent successful elaborations. [Run record and cache conditions](https://github.com/barriecooper/computational-representation-theory/issues/486). The [pilot](README.md) has its own earlier pins and controls.
