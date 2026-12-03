# External machine foundation validation

[Issue #131](https://github.com/barriecooper/computational-representation-theory/issues/131) · [Source assessment](machine-foundation-assessment.md) · [Local machine semantics](../mathematics/execution/bounded-tm0.md)

Lean 4.36.0 checks a finite two-input control from CSLib’s single-tape transition to the local bounded TM0 runner. The same project pin also checks the legacy V1 tableau satisfiability equivalences for its own nondeterministic model. Frontier’s deterministic tableau consumes a different, multitape machine and remains a candidate pending its build and declaration audits. A representation theorem and researcher approval gate any dependency choice.

## Provenance and probe setup

The checkout started detached at `1bf2363` with prebuilt modules and a local Lean executable outside PATH. The requested base `e8fdd7a729307827c24be768b6570039e5aef0fb` was fetched from `origin/main`. PR #130 and the older prebuilt snapshot have identical Lean sources and pins. The baseline uses Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Builds and package acquisition for external probes use disposable directories.

| Trial | Immutable source and its native manifest |
| --- | --- |
| Frontier | [cslib-community/cslib-frontier at eb7faf65](https://github.com/cslib-community/cslib-frontier/tree/eb7faf65e4cc45c81ec0eedc8d0932e394342066). The former `cslib-community/complexitylib` URL resolves here. Lean 4.37.0-rc1, CSLib `5d861be63267a0680e6123f6a0e90a56b4c9fc22`, Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. [Manifest](https://github.com/cslib-community/cslib-frontier/blob/eb7faf65e4cc45c81ec0eedc8d0932e394342066/lake-manifest.json) |
| Legacy V1 | [SamuelSchlesinger/complexitylib-v1 at 1d31cd76](https://github.com/SamuelSchlesinger/complexitylib-v1/tree/1d31cd7627ebca5290ae808c15ed74a49d227baa). The historical `SamuelSchlesinger/complexitylib` URL resolves here. Lean 4.35.0-rc3, CSLib `311d27ad8458b61e9b7461fc83a480e4be97aef2`, Mathlib `728a93eeff833da3173895bb0575752fdc24edb0`. [Manifest](https://github.com/SamuelSchlesinger/complexitylib-v1/blob/1d31cd7627ebca5290ae808c15ed74a49d227baa/lake-manifest.json) |

Fetch each revision into an empty Git repository with `git fetch --depth=1 <url> <sha>` and `git checkout --detach FETCH_HEAD`. Record `git rev-parse HEAD`, `cat lean-toolchain` and `jq -cr '.packages[]|[.name,.url,.rev]' lake-manifest.json`. Put each extracted official Linux toolchain on PATH only for its trial and verify `lean --version`. Use a writable disposable `XDG_CACHE_HOME` and `MATHLIB_CACHE_DIR`.

## Native build and audit commands

Run each block at the historical root with its native Lean selected. The cache request prepares the Mathlib dependencies. The named Lake targets restrict compilation to the imports of the declarations being investigated.

```sh
# Frontier
time timeout 200 lake exe cache get \
  CslibFrontier/Computability/Circuit/Boolean/Tableau/Succinct.lean \
  CslibFrontier/Computability/Complexity/CookLevin/Completeness.lean \
  CslibFrontier/Computability/Circuit/Boolean/UniformFanIn.lean
time timeout 360 lake build \
  CslibFrontier.Computability.Circuit.Boolean.Tableau.Succinct \
  CslibFrontier.Computability.Complexity.CookLevin.Completeness \
  CslibFrontier.Computability.Circuit.Boolean.UniformFanIn

# Legacy V1
time timeout 180 lake exe cache get \
  Complexitylib/SAT/CookLevin.lean Complexitylib/SAT/CookLevin/Assembly.lean \
  Complexitylib/Classes/PPoly/Uniform/Unrolling/Containment.lean
time timeout 250 lake build \
  Complexitylib.SAT.CookLevin Complexitylib.SAT.CookLevin.Assembly \
  Complexitylib.Classes.PPoly.Uniform.Unrolling.Containment
```

For Frontier's effective circuit writer, the additional build target is `CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness`. Save each of the following audit inputs separately. After building its imports, use `time lake env lean <audit-file>` to expose the exact signatures and transitive axiom dependencies. Accept only roots whose elaborated hypotheses match the intended claim and whose axiom reports contain only `propext`, `Classical.choice` or `Quot.sound`, or report no axioms. An upstream release or a source search cannot replace this check.

<details>
<summary>FrontierAudit.lean</summary>

```lean
import CslibFrontier.Computability.Circuit.Boolean.Tableau.Succinct
import CslibFrontier.Computability.Circuit.Boolean.UniformFanIn
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
#check @Cslib.Circuits.Boolean.Tableau.evalOutput_gates
#print axioms Cslib.Circuits.Boolean.Tableau.evalOutput_gates
#check @Cslib.Circuits.Boolean.Tableau.satisfiable_succinctCNF_iff
#print axioms Cslib.Circuits.Boolean.Tableau.satisfiable_succinctCNF_iff
#check @Cslib.Circuits.Boolean.Tableau.length_of_mem_succinctCNF
#print axioms Cslib.Circuits.Boolean.Tableau.length_of_mem_succinctCNF
#check @Cslib.Circuits.Boolean.Tableau.length_succinctCNF
#print axioms Cslib.Circuits.Boolean.Tableau.length_succinctCNF
#check @Cslib.Circuits.Boolean.Tableau.lt_two_pow_labelBits_of_mem_vars
#print axioms Cslib.Circuits.Boolean.Tableau.lt_two_pow_labelBits_of_mem_vars
#check @Cslib.Circuits.Boolean.Unbounded.isLogspaceUniform_toFanInTwo
#print axioms Cslib.Circuits.Boolean.Unbounded.isLogspaceUniform_toFanInTwo
#check @Cslib.Complexity.CookLevin.reduce_mem_SAT_iff
#print axioms Cslib.Complexity.CookLevin.reduce_mem_SAT_iff
#check @Cslib.Complexity.CookLevin.computableInPolyTime_reduce
#print axioms Cslib.Complexity.CookLevin.computableInPolyTime_reduce
#check @Cslib.Complexity.CookLevin.SAT_npComplete
#print axioms Cslib.Complexity.CookLevin.SAT_npComplete
#check @Cslib.Complexity.CircuitValue.computableInLogSpace_tableauInstance
#print axioms Cslib.Complexity.CircuitValue.computableInLogSpace_tableauInstance
```

</details>

<details>
<summary>LegacyAudit.lean</summary>

```lean
import Complexitylib.SAT.CookLevin.Assembly
import Complexitylib.Classes.PPoly.Uniform.Unrolling.Containment
#check @Complexity.SAT.tableauCNF_satisfiable_iff
#print axioms Complexity.SAT.tableauCNF_satisfiable_iff
#check @Complexity.SAT.tableauCNFFlat_satisfiable_iff
#print axioms Complexity.SAT.tableauCNFFlat_satisfiable_iff
#check @Complexity.SAT.emitTime_polyBnd
#print axioms Complexity.SAT.emitTime_polyBnd
#check @Complexity.SAT.reductionFn_mem_FP
#print axioms Complexity.SAT.reductionFn_mem_FP
#check @Complexity.SAT.cookLevin_reduction
#print axioms Complexity.SAT.cookLevin_reduction
#check @Complexity.TM.DecidesInTime.directUnrollingCircuitFamily_decides
#print axioms Complexity.TM.DecidesInTime.directUnrollingCircuitFamily_decides
#check @Complexity.TM.DecidesInTime.mem_UniformPPoly
#print axioms Complexity.TM.DecidesInTime.mem_UniformPPoly
#check @Complexity.TM.directUnrollingCircuitFamily_size_bigO
#print axioms Complexity.TM.directUnrollingCircuitFamily_size_bigO
#check @Complexity.TM.paddedDirectUnrollingCode_mem_FL
#print axioms Complexity.TM.paddedDirectUnrollingCode_mem_FL
#check @Complexity.UniformPPoly_eq_P
#print axioms Complexity.UniformPPoly_eq_P
```

</details>

## Observed evidence

- **Checked at the project pin.** `Cslib.Turing.SingleTapeTM.step` elaborates as `(tm : SingleTapeTM Symbol) → tm.Cfg → Option tm.Cfg` for inhabited finite symbols. The pilot's `transport` theorem, `SingleTapeTM.step` and local `Incidence.BoundedTM0.accepts_iff` each report exactly `[propext, Classical.choice, Quot.sound]` on `#print axioms`. Ten evaluation guards passed. The warm `lean Transport.lean` run took 6.65 seconds while other builds were running. Re-extracting the probe from this document into a fresh artifact directory took 47.1 seconds to compile the CSLib closure against warm Mathlib, then 6.06 seconds to check the transport. The fresh closure used 3.5 MiB. Proof elaboration, axiom inspection and interpreter evaluation ran in this same invocation. Their individual times are unknown. Independent proof export and replay were outside this probe.
- **Native Frontier setup and cache.** Shallow source acquisition took 16.6 seconds and the 659,694,066-byte Lean release download and extraction took 12.5 seconds. Inside Frontier, the initial `timeout 180 lake exe cache get` failed after 25.3 seconds at the default `/home/agent/.cache/lake` with `failed to cache artifact: read-only file system (error code: 30)`. Using a writable `XDG_CACHE_HOME`, the file-based request above finished in 17.7 seconds including cache-tool construction. It restored 145 of 148 requested Mathlib artifacts. The exact-commit artifact mapping requests to the two Frontier cache origins failed at the network proxy with `CONNECT tunnel failed, response 403`.
- **Native Frontier targets.** The 360-second build stopped in the Mathlib dependencies, with the last logged success `Mathlib.Order.IsBotOne`. A further 90-second incremental `lake build Cslib.Computability.Machines.Turing.SingleTape.Deterministic` also stopped during Mathlib compilation. No requested root had built at the native pin. The checkout and local cache then occupied 1.5 GiB and 22 MiB respectively. The toolchain initially occupied 3.3 GiB. The transitive axiom sets for the Cook–Levin roots, tableau roots, fan-in transport and effective circuit writer remain unverified. Source-level hypotheses and intended audit declarations are recorded above and below.
- **Same-pin tableau route.** The first direct invocation used Frontier's `autoImplicit=false` for both packages and failed at CSLib's `Circuit.Signature`. Using each package's setting got past it and exposed a missing prebuilt Mathlib `Data.PFunctor.Univariate.Basic`. Compiling missing Mathlib sources directly exposed a split search-root failure for `Mathlib.Data.W.Basic`. A disposable overlay with links to the existing Mathlib module tree resolved that search-root issue. The 260-second retry of `python closure.py CslibFrontier.Computability.Circuit.Boolean.Tableau.Succinct` then stopped while elaborating the Mathlib closure at `Mathlib.Analysis.CStarAlgebra.Classes`, before reaching the requested root. The disposable artifact tree reported 178 MiB, including links to existing artifacts. This is a resource limit and leaves compatibility open.
- **Native legacy setup and cache.** The historic source fetch took 2.84 seconds. The 595,611,952-byte official Linux archive was accessible. A disk-saving extraction without `.olean.server` files took 39.3 seconds and produced `unknown namespace Lake` while reading Mathlib's lakefile on the cache command. A full extraction took 23.1 seconds and fixed that setup failure. Its cache command took 47.8 seconds including remaining dependency setup and cache-tool compilation, and restored zero of the three requested Mathlib artifacts. The 250-second native build then stopped in its dependency closure, with `Batteries.Data.Except` the final logged success and none of the named targets built. The native checkout occupied about 720 MiB plus the 3.0 GiB toolchain. Native external signatures and transitive dependencies remain pending.
- **Same-pin legacy model.** In a separate artifact tree, the historical `Complexitylib.Models.TuringMachine` compiled in 3.73 seconds against the project Mathlib. A 2.68-second Lean invocation elaborated and audited `Complexity.TM.step` and `Complexity.NTM.DecidesInTime`. Both depend on exactly `[propext, Classical.choice, Quot.sound]`. The wider source probe `timeout 180 python closure.py Complexitylib.SAT.CookLevin Complexitylib.Classes.PPoly.Uniform.Unrolling` reached and compiled `CookLevin` before stopping after 65.6 seconds in the circuit closure. A separate `lean TableauAudit.lean` took 7.09 seconds and elaborated both `(tableauCNF N steps x).Satisfiable ↔ N.AcceptsInTime x steps` and the flat formulation, for `N : NTM 1`. Both have the same three allowed axioms. This checks satisfiability and acceptance for the legacy encoding, including its read-only input, one work tape and output tape.
- **Same-pin legacy emitter.** `timeout 130 python closure.py Complexitylib.SAT.CookLevin.Assembly` stopped during its machine-subroutine closure at `Complexitylib.Models.TuringMachine.Subroutines.Internal`. The successful tableau audits above give no axiom evidence for `emitTime_polyBnd`, `reductionFn_mem_FP` or `cookLevin_reduction`.
- **Same-pin legacy circuit obstruction.** Unmodified `Complexitylib/Circuits/Basic.lean:56` failed to synthesize `InfSet (WithTop ℕ)`, with downstream order-instance and `sInf_le` failures. A disposable copy adding only `public import Mathlib.Order.ConditionallyCompleteLattice.WithTop` after the Nat lattice import compiled individually under the project pin in 2.96 seconds using `lean -o Complexitylib/Circuits/Basic.olean Complexitylib/Circuits/Basic.lean`. This localizes one import gap. The failed module’s recovery warnings about `sorry` arise during erroneous elaboration. That output was excluded from the audit. Reusing its artifacts in the disposable overlay, `timeout 100 python closure.py Complexitylib.Classes.PPoly.Uniform.Unrolling` got past the original import failure and stopped in the Mathlib closure at `Mathlib.NumberTheory.Real.Irrational`. The direct unrolling, padded serializer and class-equivalence roots remain unaudited.
- **Limits of source review.** The source walk identified a conditional alternative to the completed legacy padded generator. Its generator is a stated hypothesis in the unpadded seam. Decoder correctness and fan-in transport have different hypotheses from generator computation. No disallowed axiom was observed in the audited transport and legacy roots. The alternative routes and unelaborated roots still require a transitive traversal before adoption.

## Transport and cost obligations

The pilot writes the opposite of the initial bit at absolute cell zero and moves right onto blank cell one. CSLib uses `none` for blank and `some false` and `some true` for input symbols. The local encoding is 0, 1 and 2 respectively. Both inputs start with the head at zero. The split machine selects a private intermediate row on the write and enters an accept or reject row on the move. The external step enters the absent state on that very transition. The external machine halts on either input. The example interprets the bit in the cell just left of the head as an inverted outcome code for the local classification. External halt alone carries no accept/reject predicate. The theorem checks the external terminal flag, the two tape observations, the local status and absolute head and the insufficient local fuel boundary. Lean evaluation guards also check both initial configurations. The table handles these two starts. Its missing blank entry would be stuck, whereas the external transition is total on active states.

For a restricted single-tape adapter, prove the following next, with the machine and encoding explicit.

1. At a synchronized configuration, relative read at offset `i - h` agrees with absolute lookup at `i`, and input cells and blanks agree at initialization. Require a finite transition table and an injective symbol encoding with a distinguished blank.
2. A live external write-and-move transition lifts to exactly two successful local steps with a fresh intermediate state carrying the direction and destination. A write-only transition uses one step. Transport the resulting tape at all coordinates and the signed change of head. Terminal rows must reflect a specified output decoder, and missing transitions need an explicit domain invariant or stuck status.
3. Lift bounded runs across synchronized endpoints with fuel the sum of per-transition charges, at most twice the external count. At a strict partial transition only the required intermediate state is reachable. Match halt classification at exact fuel separately from transition count. Terminal repetition in tableau rows is semantic padding with zero further successful transitions.

This argument applies to the specified single-tape fragment. For Frontier's multitape tableau, start with a restricted machine whose work tape represents the local tape and give separate invariants for the read-only input markers, copy-in or initialization and append-only output. State startup and terminal-output overhead separately. Legacy counts synchronous steps of a read-only input, work tapes and output tape. Its NTM also ranges over a choice bit, requires all branches to halt for the decision interface and uses accepting-path existence. Connecting a deterministic local trace to that model requires a separate branch and witness specification.

Each local window contains `max(1,L)+2*T` cells with `T+1` potential rows. Relating it to Frontier's work window and input columns requires the applicable horizon inequality `n < 2*T`, valid initialized rows, uniqueness of control and heads, legal successors, frame conditions and terminal padding. The circuit correctness invariant pins the reachable features by deterministic evaluation. CNF auxiliary valuations need their own projection or extension argument. Fixed local update arity applies to specified constraints and gate schemas, and one-hot or global uniqueness may require multiple constraints or an explicit fan-in conversion. The existing observer transition charge counts successful Post operations, excluding probes and padding. It is a source tariff. Native elapsed time, encoded bit-time and machine-certified generator bounds each require their own evidence.

## Reuse decision

- **Frontier Boolean tableau as a source-level candidate.** Its deterministic local update, width-three CNF, bit-label bounds and circuit-value writer fit the intended deterministic adapter. Its import cost and unresolved trust audit weigh against immediate adoption. Seek `evalOutput_gates`, `satisfiable_succinctCNF_iff`, the clause count, width and label bounds, and a halted-outcome specialization. The external output view `.one true` can occur before halt. Fix either a certified stable terminal output discipline or an explicit halted-accept flag. Frontier's width-three clauses and label width give a payload bound proportional to the clause count times label bit width under a specified literal encoding, plus sign and framing. The serializer requires a separate effective computation theorem. The separate Cook–Levin reduction has a verifier witness of a prescribed length and a halted-output hypothesis. The source of `SAT_npComplete` combines `SAT.mem_NP` with `SAT_npHard`, which calls both `computableInPolyTime_reduce` and `reduce_mem_SAT_iff`. The emitter composes parameter formation, tableau emission and relabeling. Keep that workflow distinct from deterministic acceptance. [Tableau](https://github.com/cslib-community/cslib-frontier/tree/eb7faf65e4cc45c81ec0eedc8d0932e394342066/CslibFrontier/Computability/Circuit/Boolean/Tableau) · [Cook–Levin](https://github.com/cslib-community/cslib-frontier/tree/eb7faf65e4cc45c81ec0eedc8d0932e394342066/CslibFrontier/Computability/Complexity/CookLevin)
- **Effective generation.** Frontier's `computableInLogSpace_tableauInstance` targets framed full input words and emits a circuit-value instance including the input bits. Its writer uses length and gate index for gate chunks, and length for the trailer. It gives a specific route to a length-only generator: feed a canonical word of unary-specified length and prove logspace extraction of the circuit component, or specialize the writer directly to length. Audit the writer theorem and its actual transitive dependencies before transport. The succinct decoder's `ofFn_eval_decoder` and `size_decoder_le` concern a circuit decoding clause indices. The noncomputable `decoderCode` definition and these statements leave effective generation of that decoder to be checked separately. `isLogspaceUniform_toFanInTwo` assumes an already uniform source. [Circuit-value writer](https://github.com/cslib-community/cslib-frontier/blob/eb7faf65e4cc45c81ec0eedc8d0932e394342066/CslibFrontier/Computability/Complexity/Problems/CircuitValue/Completeness.lean#L229) · [Decoder assembly](https://github.com/cslib-community/cslib-frontier/blob/eb7faf65e4cc45c81ec0eedc8d0932e394342066/CslibFrontier/Computability/Circuit/Boolean/Tableau/Decoder/Assembly.lean) · [Fan-in transport](https://github.com/cslib-community/cslib-frontier/blob/eb7faf65e4cc45c81ec0eedc8d0932e394342066/CslibFrontier/Computability/Circuit/Boolean/UniformFanIn.lean)
- **Legacy serializer as the fallback.** The direct unrolling correctness and size results give a family of small circuits for a bounded decider. The padded generator is an additional single logspace machine operating on unary lengths, including zero, with normalized polynomial horizon and advance knowledge of the gate count. Audit `paddedDirectUnrollingCode_mem_FL`, `TM.DecidesInTime.mem_UniformPPoly` and `UniformPPoly_eq_P` at the historical pin. Use the padded route when investigating uniformity. Legacy’s checked tableau equivalences already provide a reference for the reduction correctness, with a separate emission-cost and deterministic transport obligation. The conditional unpadded seam asks for a separate generator hypothesis. The CNF emitter's `reductionFn_mem_FP` and `emitTime_polyBnd` address the legacy model and coding. Descriptive complexity remains a same-pin relational lead. [Legacy unrolling](https://github.com/SamuelSchlesinger/complexitylib-v1/tree/1d31cd7627ebca5290ae808c15ed74a49d227baa/Complexitylib/Classes/PPoly/Uniform/Unrolling) · [Legacy emitter](https://github.com/SamuelSchlesinger/complexitylib-v1/blob/1d31cd7627ebca5290ae808c15ed74a49d227baa/Complexitylib/SAT/CookLevin/Assembly.lean)

Keep Issue #131 open at this partial outcome. The next bounded gate is a narrow import and audit of an exact root, initially Frontier’s `evalOutput_gates`. Check the refreshed environment and standard Lake/cache acquisition route before allocating further build resources. The direct compiler overlay is an exploratory diagnostic. Agree a resource budget before retrying the wider closures. Legacy V1 already provides admissible same-pin evidence for the two CNF correctness statements in its nondeterministic model, with the generator and package-level interoperability still open. Frontier remains the better semantic fit if its import and trust gate succeeds.

Only after an admissible import and root audit, commission a restricted adapter theorem converting output at the horizon to local deterministic acceptance under a stated initialization and stable output discipline. Use an explicit wire map preserving ordered operand slots, topological order, repeated input indices, the output selection and Boolean evaluation. Prove separate stored vertex and serialized bit bounds. The local Tseitin result is equisatisfiability with matching input values, and requires a valuation map if composed with Frontier's labeled CNF. A `P/poly` size family permits separate circuit choices at each length. A uniform claim needs one length generator and verified encoding, decoding and composition costs. [Local circuit and Tseitin interface](../mathematics/boolean-sat/boolean-circuits.md)

Prefer dependency reuse once trust, compatible closure and downstream reproducibility are established. Frontier and CSLib carry Apache-2.0 provenance, with a Frontier NOTICE. Legacy V1 carries Apache-2.0. Preserve notices and attribution if redistributing or porting. Consider an upstream narrow adapter if it belongs with the upstream machine models. An isolated port should target the first measured compatibility obstruction with an exact fresh consumer check. A project-local adapter should cover the semantics and code boundary only. Dependency, redistribution and license choices remain for researcher approval. [Frontier LICENSE](https://github.com/cslib-community/cslib-frontier/blob/eb7faf65e4cc45c81ec0eedc8d0932e394342066/LICENSE) · [Frontier NOTICE](https://github.com/cslib-community/cslib-frontier/blob/eb7faf65e4cc45c81ec0eedc8d0932e394342066/NOTICE) · [CSLib LICENSE](https://github.com/leanprover/cslib/blob/5d861be63267a0680e6123f6a0e90a56b4c9fc22/LICENSE) · [Legacy LICENSE](https://github.com/SamuelSchlesinger/complexitylib-v1/blob/1d31cd7627ebca5290ae808c15ed74a49d227baa/LICENSE)

## Reproduce the isolated Lean 4.36.0 transport

Use the producer at the baseline with its ordinary prebuilt modules or build it using its pinned instructions. In a disposable directory, fetch the above Frontier commit into `frontier/` and the above exact CSLib pin into `cslib-same/`. Set `PROBE_LEAN` to the absolute Lean 4.36.0 executable and `PROBE_PRODUCER` to the absolute producer's `lean/` directory. The following source-closure probe uses the producer's Mathlib artifacts by reference and writes newly compiled artifacts in the disposable directory. It tests source elaboration against the pinned producer's imports under the specified options. This probe checks elaboration and kernel acceptance in the assembled environment. Lake manifest resolution and independent certificate replay require separate checks.

For the wider tableau attempt, overlay the Mathlib module tree to keep missing-module builds and existing imports on the same search root. Do this in the disposable workspace before running the script.

```sh
mkdir -p same-oleans/Mathlib
cp -asn "$PROBE_PRODUCER/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/." same-oleans/Mathlib/
```

Save the following as `closure.py`. Invoke it first with `Cslib.Computability.Machines.Turing.SingleTape.Deterministic`, then separately with `CslibFrontier.Computability.Circuit.Boolean.Tableau.Succinct` for the wider probe.

```python
import os
import re
import subprocess
import sys
from pathlib import Path

producer = Path(os.environ["PROBE_PRODUCER"])
lean = os.environ["PROBE_LEAN"]
output = Path("same-oleans").resolve()
mathlib = producer / ".lake/packages/mathlib"
sources = [Path("cslib-same"), Path("frontier"), mathlib]
search = [output, *producer.glob(".lake/packages/*/.lake/build/lib/lean")]
env = os.environ | {"LEAN_PATH": os.pathsep.join(map(str, search))}
imports = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+([\w.]+)", re.M)

def compile_module(name):
    relative = Path(*name.split("."))
    object_file = relative.with_suffix(".olean")
    if any((directory / object_file).is_file() for directory in search):
        return
    for root in sources:
        source = root / relative.with_suffix(".lean")
        if source.is_file():
            break
    else:
        if name.startswith(("Cslib.", "CslibFrontier.", "Mathlib.")):
            raise RuntimeError(f"Missing source for {name}")
        return
    for dependency in imports.findall(source.read_text()):
        compile_module(dependency)
    target = output / object_file
    target.parent.mkdir(parents=True, exist_ok=True)
    options = ["-DautoImplicit=false"] if root == Path("frontier") else []
    print(name, flush=True)
    subprocess.run(
        [lean, *options, "-o", str(target), str(source.relative_to(root))],
        cwd=root, env=env, check=True,
    )

for name in sys.argv[1:]:
    compile_module(name)
```

### Reproduce the checked legacy tableau roots

In a separate disposable directory, point `cslib-same` at legacy CSLib `311d27ad8458b61e9b7461fc83a480e4be97aef2` and `legacy-src` at legacy V1 `1d31cd7627ebca5290ae808c15ed74a49d227baa`. Use the same `PROBE_LEAN` and `PROBE_PRODUCER` as above. In `closure.py`, use:

```python
sources = [Path("cslib-same"), Path("legacy-src"), mathlib]
# In the missing-source check
if name.startswith(("Cslib.", "Complexitylib.", "Mathlib.")):
    raise RuntimeError(f"Missing source for {name}")
# In the compiler invocation
options = []
```

Create the Mathlib link overlay shown above in this legacy workspace. The model probe used a fresh external artifact tree against the existing pinned Mathlib cache. The combined invocation then reused the model artifact and compiled the previously unbuilt `CookLevin` root before failing in the unrolling closure. For a repeat limited to the checked tableau, omit the unrolling target from the second command.

```sh
time timeout 120 python closure.py Complexitylib.Models.TuringMachine
time timeout 180 python closure.py Complexitylib.SAT.CookLevin Complexitylib.Classes.PPoly.Uniform.Unrolling
export LEAN_PATH="$PWD/same-oleans:$PROBE_PRODUCER/.lake/build/lib/lean:$(find "$PROBE_PRODUCER/.lake/packages" -path '*/.lake/build/lib/lean' -type d | paste -sd:)"
time "$PROBE_LEAN" TableauAudit.lean
```

Save this independent audit input as `TableauAudit.lean`. It consumes the successfully built tableau artifact.

```lean
import Complexitylib.SAT.CookLevin
#check @Complexity.SAT.tableauCNF_satisfiable_iff
#print axioms Complexity.SAT.tableauCNF_satisfiable_iff
#check @Complexity.SAT.tableauCNFFlat_satisfiable_iff
#print axioms Complexity.SAT.tableauCNFFlat_satisfiable_iff
```

The successful invocation took 7.09 seconds. Its output was:

```text
Complexity.SAT.tableauCNF_satisfiable_iff : ∀ (N : Complexity.NTM 1) (steps : ℕ) (x : List Bool),
  (Complexity.SAT.tableauCNF N steps x).Satisfiable ↔ N.AcceptsInTime x steps
'Complexity.SAT.tableauCNF_satisfiable_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
Complexity.SAT.tableauCNFFlat_satisfiable_iff : ∀ (N : Complexity.NTM 1) (steps : ℕ) (x : List Bool),
  (Complexity.SAT.tableauCNFFlat N steps x).Satisfiable ↔ N.AcceptsInTime x steps
'Complexity.SAT.tableauCNFFlat_satisfiable_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The separate circuit prerequisite diagnostic used this complete source change in a disposable copy of `Complexitylib/Circuits/Basic.lean`:

```diff
 public import Mathlib.Order.Lattice.Nat
+public import Mathlib.Order.ConditionallyCompleteLattice.WithTop
 public import Complexitylib.Circuits.Basis.Defs
```

The tableau audit used the unmodified legacy source. The repaired module supplied only a circuit prerequisite for the later unrolling attempt.

### Reproduce the finite two-input control

Save the following as `Transport.lean`. Run it from the disposable directory.

```sh
export LEAN_PATH="$PWD/same-oleans:$PROBE_PRODUCER/.lake/build/lib/lean:$(find "$PROBE_PRODUCER/.lake/packages" -path '*/.lake/build/lib/lean' -type d | paste -sd:)"
time "$PROBE_LEAN" Transport.lean
```

```lean
import Cslib.Computability.Machines.Turing.SingleTape.Deterministic
import Incidence.BoundedTM0

open Incidence.BoundedTM0
open Cslib.Turing

def combined : SingleTapeTM Bool where
  State := Bool
  q₀ := false
  tr := fun _ symbol => (⟨some (symbol != some true), some .right⟩, none)

-- Local codes: 0 is blank, 1 is false, 2 is true.
def split : Table 4 2 :=
  #v[.active #v[none, some (1, .write 2), some (2, .write 1)],
     .active #v[none, none, some (3, .move .right)],
     .active #v[none, some (4, .move .right), none],
     .reject, .accept]

def externalView (b : Bool) (fuel : Nat) : Bool × Option Bool × Option Bool :=
  let s := combined.initCfg [b]
  let t := if fuel == 0 then s else (combined.step s).getD s
  (t.state.isNone, t.BiTape.head, t.BiTape.moveLeft.head)

def localView (b : Bool) (fuel : Nat) : Status × Int × Nat × Nat :=
  let s := initial [if b then 2 else 1]
  let t := run split fuel s
  (classify split fuel s, t.head, (read t 1).val, (read t 0).val)

#guard externalView true 0 == (false, some true, none)
#guard externalView false 0 == (false, some false, none)
#guard externalView true 1 == (true, none, some false)
#guard externalView false 1 == (true, none, some true)
#guard localView true 1 == (.exhausted, 0, 0, 1)
#guard localView false 1 == (.exhausted, 0, 0, 2)
#guard localView true 2 == (.accepted, 1, 0, 1)
#guard localView false 2 == (.rejected, 1, 0, 2)

#check @SingleTapeTM.step
#print axioms SingleTapeTM.step
#print axioms Incidence.BoundedTM0.accepts_iff

def decode (n : Nat) : Option Bool :=
  if n == 0 then none else some (n == 2)

theorem transport (b : Bool) :
    externalView b 1 =
      (true, decode (localView b 2).2.2.1, decode (localView b 2).2.2.2) ∧
    (localView b 2).1 = (if b then .accepted else .rejected) ∧
    (localView b 2).2.1 = 1 ∧
    (localView b 1).1 = .exhausted := by
  cases b <;> decide

#print axioms transport

#guard ((combined.step (combined.initCfg [true])).bind combined.step).isNone
#guard ((combined.step (combined.initCfg [false])).bind combined.step).isNone
```
