module

public import CRT.SAT.Affine.Rows.Cost
public import CRT.Controls.SAT.Affine.Classification
meta import CRT.SAT.Affine.Rows.Core
meta import CRT.SAT.Affine.Rows.Projection
meta import CRT.SAT.Affine.Rows.Witness
meta import CRT.SAT.Affine.Rows.Composition
meta import CRT.SAT.Affine.Rows.Cost
meta import CRT.Algebraic.Affine.Partition
meta import CRT.Algebraic.Affine.Boundary
meta import CRT.SAT.Affine.Summaries.Encoding
meta import CRT.Controls.SAT.Affine.Summaries
import CRT.SAT.Bounded.Core
meta import CRT.SAT.Bounded.Core

namespace Incidence.AffineRows.Controls

open AffineSummary.Controls (path boundary hiddenPath)

private def pathRows := withBoundary (edgeRows path) boundary
private def pathResult := summarize 4 pathRows

private def table (s : Option (Rows k)) : List Bool :=
  (BoundedSAT.Tree.rows (List.finRange k)).map (member s)

private def graphTable : List Bool :=
  (BoundedSAT.Tree.rows (List.finRange 2)).map (AffineSummary.test hiddenPath)

#guard table pathResult.1 == graphTable
#guard table pathResult.1 == [false, true, true, false]
#guard (AffineSummary.encode hiddenPath).length == 7
#guard pathResult.1.map (fun rs => 1 + rs.length * 3) == some 4
#guard (table pathResult.1).length == 4

private def pathWitness : Bits 4 :=
  pathResult.2.lift (basis (1 : Fin 2)) ∘ Fin.natAdd 2

#guard test (edgeRows path) pathWitness
#guard List.ofFn (pathWitness ∘ boundary) == [false, true]
#guard hiddenPath.map (fun s => s.query (basis 1)) == some (true, 2)
#guard ((AffineSummary.solve path).2.checks, (AffineSummary.solve path).2.scans) == (2, 2)
private def graphLiftTests : Option Nat :=
  (AffineSummary.solve path).1.map fun s =>
    let slots := fun i => s.get (boundary i)
    ((List.finRange 4).map fun v => (AffineSummary.searchSlot slots (s.get v).root).2).sum

#guard graphLiftTests == some 5
#guard eliminationCharges 4 pathRows == ⟨10, 16, 30, 102⟩
#guard eliminationCharges 2 (eliminate 4 pathRows).1 == ⟨8, 8, 3, 15⟩
#eval (eliminationCharges 4 pathRows, eliminationCharges 2 (eliminate 4 pathRows).1,
  pathResult.2.fieldCount)

private def parity : Rows 4 := [⟨#v[true, true, true, true], false⟩]
private def parityResult := (summarize 0 parity).1
#guard (table parityResult).length == 16
#guard (table parityResult).count true == 8
#guard member parityResult (fun i => i == 0 || i == 2)
#guard !(member parityResult (basis 0))
#guard parityResult.map (fun rs => 1 + rs.length * 5) == some 6

private def freeHidden := summarize (k := 0) 4 ([] : Rows 4)
private def pinnedHidden := summarize (k := 0) 4 (pinRows (basis 2))
private def rejected := summarize (k := 0) 1 [pin 0 false, pin 0 true]

#guard table freeHidden.1 == table pinnedHidden.1
#guard table freeHidden.1 == [true]
#guard List.ofFn (freeHidden.2.lift Fin.elim0) == [false, false, false, false]
#guard List.ofFn (pinnedHidden.2.lift Fin.elim0) == [false, false, true, false]
#guard table rejected.1 == [false]
#guard rejected.1.isNone
#eval (freeHidden.2.fieldCount, pinnedHidden.2.fieldCount)
#eval eliminationCharges (k := 0) 4 (pinRows (basis 2))
#guard readPinLabels (pinRows (basis (2 : Fin 4))) == [false, false, true, false]

private def boundaryRows : Rows 2 := [equalRow 0 1 true]
private def extendedFree := summarize 4 (adjoin boundaryRows ([] : Rows 4))
private def extendedPinned := summarize 4 (adjoin boundaryRows (pinRows (basis (2 : Fin 4))))

#guard table extendedFree.1 == graphTable
#guard table extendedPinned.1 == graphTable
#guard List.ofFn (extendedFree.2.lift (basis 1)) == [false, true, false, false, false, false]
#guard List.ofFn (extendedPinned.2.lift (basis 1)) == [false, true, false, false, true, false]
#eval (extendedFree.2.fieldCount, extendedPinned.2.fieldCount)

private def aliased := project ([pin 0 true] : Rows 1) (fun _ : Fin 2 => 0)
#guard table aliased.1 == [false, false, false, true]
#guard (compose (some ([pin 0 true] : Rows 1)) (some ([pin 0 false] : Rows 1))
  id id (Fin.elim0 : Fin 0 → Fin 1)).isNone

end Incidence.AffineRows.Controls
