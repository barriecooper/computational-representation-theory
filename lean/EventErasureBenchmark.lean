import Incidence.EventErasureExamples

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

def main : IO Unit := do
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
