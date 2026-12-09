module

public import CRT.Controls.SAT.Affine.Summaries
public import CRT.SAT.Affine.Results.Expressivity
import Mathlib.Tactic.FinCases
meta import CRT.Controls.SAT.Affine.Summaries
meta import CRT.SAT.Affine.Canonical
meta import CRT.Algebraic.Affine.Boundary
meta import CRT.SAT.Affine.Summaries.Encoding
meta import CRT.SAT.Affine.Results.Expressivity

namespace Incidence.AffineSummary.Controls

private def alternate : Summary 2 where
  rows := #v[⟨1, true⟩, ⟨1, false⟩]
  normalized := by
    intro i
    fin_cases i <;> decide

#guard encode (summarize path.reverse boundary) == encode hiddenPath
#guard encode (some alternate) != encode hiddenPath
#guard (decode 2 (encode (some alternate))).map encode == some (encode (some alternate))
#guard encode (some (canonicalize alternate)) == encode hiddenPath
#guard (summarize ([] : List (Edge 1)) (fun _ : Fin 2 => 0)).map (·.rows.toList) ==
  some [⟨0, false⟩, ⟨0, false⟩]
#guard encode (summarize ([] : List (Edge 0)) (Fin.elim0 : Fin 0 → Fin 0)) == [true]
#guard encode (summarize ([⟨0, 0, true⟩] : List (Edge 1)) (Fin.elim0 : Fin 0 → Fin 1)) ==
  [false]
#guard decide (even4 (twoOn 0 2))
#guard !(decide (even4 (fun i => i == 0)))
#guard !(decide (even3 (fun _ => true)))

private def rootLists (k : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | size + 1 => (rootLists k size).flatMap fun roots =>
    (List.range k).map fun r => r :: roots

private def weightedCount (k : Nat) : Nat :=
  1 + ((rootLists k k).map fun roots =>
    let rows := roots.zipIdx
    if rows.all (fun (r, i) => r ≤ i && roots[r]? == some r)
    then 2 ^ (rows.filter fun (r, i) => r != i).length
    else 0).sum

#guard (List.range 5).map weightedCount == [2, 2, 4, 12, 50]
#eval (List.range 5).map weightedCount

end Incidence.AffineSummary.Controls
