module

public import CRT.Machines.NativePost.Run

@[expose] public section

namespace NativePost.Controls

open Incidence.BoundedTM0

/-- The same nine typed rows as the accepted Frontier control in
WritableTransport.revisit. Only the transition data are restated here. -/
def revisit : Table 8 2 :=
  #v[.active #v[none, some (8, .move .left), some (1, .move .left)],
     .active #v[some (2, .write 2), none, none],
     .active #v[none, none, some (3, .move .right)],
     .active #v[none, none, some (4, .move .left)],
     .active #v[none, none, some (5, .move .right)],
     .active #v[none, none, some (6, .move .right)],
     .active #v[some (7, .move .right), none, none],
     .accept, .reject]

def immediate : Table 0 2 := #v[.accept]

def writes : Table 3 2 :=
  #v[.active #v[some (1, .write 1), some (1, .write 1), some (1, .write 1)],
     .active #v[none, some (2, .write 2), none],
     .active #v[none, none, some (3, .write 0)],
     .accept]

def right : Table 1 2 :=
  #v[.active #v[some (1, .move .right), none, none], .accept]

theorem local_controls :
    classify revisit 7 (initial (word (fun _ : Fin 1 => true))) = .accepted ∧
    classify revisit 7 (initial (word (fun _ : Fin 1 => false))) = .rejected ∧
    classify revisit 6 (initial (word (fun _ : Fin 1 => true))) = .exhausted ∧
    classify revisit 0 (initial (word Fin.elim0)) = .stuck ∧
    classify immediate 0 (initial (word Fin.elim0)) = .accepted ∧
    classify writes 3 (initial (word Fin.elim0)) = .accepted ∧
    (run right 1 (initial (word Fin.elim0))).head = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end NativePost.Controls
