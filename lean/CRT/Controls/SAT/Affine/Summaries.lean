module

public import CRT.SAT.Affine.Summaries.Gluing
public import CRT.SAT.Affine.Summaries.Encoding
meta import CRT.Algebraic.Affine.Partition
meta import CRT.Algebraic.Affine.Boundary
meta import CRT.SAT.Affine.Summaries.Composition
meta import CRT.SAT.Affine.Summaries.Encoding

@[expose] public section

namespace Incidence.AffineSummary.Controls

def path : List (Edge 4) := [⟨0, 1, true⟩, ⟨1, 2, false⟩]
def boundary (i : Fin 2) : Fin 4 := if i.val = 0 then 0 else 2
def visible (i : Fin 3) : Fin 4 := if i.val = 0 then 0 else if i.val = 1 then 2 else 3

def hiddenPath := summarize path boundary
def withIsolate := summarize path visible

def even : Option (Summary 2) := summarize ([⟨0, 1, false⟩] : List (Edge 2)) id
def odd : Option (Summary 2) := summarize ([⟨0, 1, true⟩] : List (Edge 2)) id

def incompatible : Option (Summary 0) := compose even odd id id Fin.elim0
def compatible : Option (Summary 2) := compose odd odd id id id

def shapes : List Bool :=
  [ test (summarize ([⟨0, 1, true⟩, ⟨0, 1, true⟩] : List (Edge 2)) id) (fun i => i.val = 1)
  , test (summarize ([⟨0, 1, true⟩, ⟨0, 1, false⟩] : List (Edge 2)) id) (fun i => i.val = 1)
  , test (summarize (path ++ [⟨2, 0, true⟩]) boundary) (fun i => i.val = 1)
  , test (summarize (path ++ [⟨2, 0, false⟩]) boundary) (fun i => i.val = 1)
  , test (summarize (path ++ [⟨3, 3, false⟩]) boundary) (fun i => i.val = 1)
  , test (summarize (path ++ [⟨3, 3, true⟩]) boundary) (fun i => i.val = 1)
  , test (summarize (path ++ [⟨3, 3, true⟩]) (Fin.elim0 : Fin 0 → Fin 4)) Fin.elim0
  , test (summarize ([] : List (Edge 0)) (Fin.elim0 : Fin 0 → Fin 0)) Fin.elim0
  , test (summarize ([] : List (Edge 1)) (fun _ : Fin 2 => 0)) (fun i => i.val = 1)
  , test (summarize ([] : List (Edge 1)) (fun _ : Fin 2 => 0)) (fun _ => true)
  , test incompatible Fin.elim0
  , test compatible (fun i => i.val = 1)
  , test compatible (fun i => i.val = 0)
  , test withIsolate (fun i => i.val > 0)
  , test withIsolate (fun i => i.val = 1)
  , test (project withIsolate (fun i : Fin 2 => if i.val = 0 then 1 else 2)) (fun i => i.val = 1)
  ]

#guard shapes == [true, false, true, false, true, false, false, true,
  false, true, false, true, true, true, true, true]
#eval shapes

def reconstructed : Option (List Bool) :=
  (solve path).1.map fun s =>
    List.ofFn (reconstruct s boundary (fun i => i.val = 1))

#guard reconstructed == some [false, true, true, false]

def hiddenRows := hiddenPath.map fun s => s.rows.toList
#guard hiddenRows == some [⟨0, false⟩, ⟨0, true⟩]
#eval hiddenRows
#eval ((solve path).2, (solve (path ++ [⟨3, 3, true⟩, ⟨3, 3, false⟩])).2)
#eval [(encode hiddenPath).length, (encode withIsolate).length,
  (encode (summarize ([] : List (Edge 0)) (Fin.elim0 : Fin 0 → Fin 0))).length]
#guard ((decode 2 (encode hiddenPath)).map encode) == some (encode hiddenPath)
#guard ((decode 2 (encode hiddenPath ++ [false])).map encode).isNone

def disjoint : Option (Summary 4) :=
  compose even odd (fun i => Fin.castAdd 2 i) (fun i => Fin.natAdd 2 i) id

def rebased : Option (Summary 2) :=
  project (summarize path (fun i : Fin 3 => if i.val = 1 then 2 else 0))
    (fun i => if i.val = 0 then 1 else 2)

#guard test disjoint (fun i => i.val = 3)
#guard (rebased.map fun s => s.rows.toList) == some [⟨0, false⟩, ⟨0, true⟩]
#guard (withIsolate.map fun s => s.query (fun _ => false)) == some (false, 2)
#eval (withIsolate.map fun s => (s.query (fun _ => false), s.query (fun i => i.val = 1)))

end Incidence.AffineSummary.Controls
