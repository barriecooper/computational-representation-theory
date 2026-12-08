import Incidence.Examples.Execution.EventErasureExamples

open Incidence.Instrumentation
open Incidence.Instrumentation.EventErasure
open Incidence.Instrumentation.EventErasure.Examples

inductive Variant where
  | fullProject | selective | product | separate | erased
  deriving Inhabited

def Variant.label : Variant → String
  | .fullProject => "full-project"
  | .selective => "selective"
  | .product => "product"
  | .separate => "separate"
  | .erased => "erased"

@[noinline] def fullProject (width steps : Nat) : Nat × Nat :=
  runObserved (exampleProgram width).full.step (sumScalar.project (Packet.project evenScalar))
    steps steps 7

@[noinline] def selective (width steps : Nat) : Nat × Nat :=
  (exampleProgram width).compile evenScalar sumScalar steps steps 7

@[noinline] def product (width steps : Nat) : Nat × (Nat × Nat) :=
  (exampleProgram width).runProduct evenScalar scalar sumScalar sumScalar steps steps 7 10

@[noinline] def separate (width steps : Nat) : Nat × (Nat × Nat) :=
  let p := exampleProgram width
  let left := p.compile evenScalar sumScalar steps steps 7
  let right := p.compile scalar sumScalar steps steps 10
  (left.1 + right.1, left.2, right.2)

@[noinline] def erased (width steps : Nat) : Nat :=
  StagedStep.runErased (exampleProgram width).next steps steps

@[noinline] def measureVariant (variant : Variant) (width steps : Nat) : IO (Nat × Nat) := do
  let start ← IO.monoNanosNow
  let checksum := match variant with
    | .fullProject => let (s, x) := fullProject width steps; s + x
    | .selective => let (s, x) := selective width steps; s + x
    | .product => let (s, x, y) := product width steps; s + x + y
    | .separate => let (s, x, y) := separate width steps; s + x + y
    | .erased => erased width steps
  let finish ← IO.monoNanosNow
  return (finish - start, checksum)

def sweep : IO Unit := do
  let variants := #[Variant.fullProject, .selective, .product, .separate, .erased]
  IO.println "steps,width,trial,position,variant,elapsed_ns,checksum"
  for (steps, width) in [(512, 512), (2000, 0), (2000, 32), (2000, 256),
                       (20000, 0), (20000, 32), (20000, 256)] do
    let expected := selective width steps
    let expectedProduct := product width steps
    unless fullProject width steps == expected && separate width steps == expectedProduct &&
        erased width steps == expected.1 do
      throw (IO.userError "result equivalence check failed")
    for trial in [:12] do
      for position in [:variants.size] do
        let variant := variants[(position + trial + 3) % variants.size]!
        let (elapsed, checksum) ← measureVariant variant width steps
        if trial >= 2 then
          IO.println s!"{steps},{width},{trial - 2},{position},{variant.label},{elapsed},{checksum}"

@[noinline] def fullCount (steps : Nat) : Nat × Nat :=
  runObserved (exampleProgram steps).full.step (count.project (Packet.project occurrences))
    steps steps 7

@[noinline] def compiledCount (steps : Nat) : Nat × Nat :=
  (exampleProgram steps).compile occurrences count steps steps 7

def occurrenceControl : IO Unit := do
  IO.println "steps,width,trial,position,variant,elapsed_ns,count"
  for steps in [128, 512, 1024] do
    for trial in [:8] do
      for position in [:2] do
        let compiled := (trial + position) % 2 == 1
        let start ← IO.monoNanosNow
        let result := if compiled then compiledCount steps else fullCount steps
        let finish ← IO.monoNanosNow
        unless result == (0, steps + 7) do
          throw (IO.userError "occurrence count check failed")
        if trial >= 2 then
          let variant := if compiled then "compiled" else "full-project"
          IO.println s!"{steps},{steps},{trial - 2},{position},{variant},{finish - start},{result.2}"

def main (args : List String) : IO Unit :=
  if args == ["--occurrence-counter"] then occurrenceControl else sweep
