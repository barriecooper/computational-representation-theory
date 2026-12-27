module

public import CRT.Representations.Feedback.TariffScan

/-!
# Why the boundary needs protection

An invalid repeated label can redirect a merge to the chosen child.
This control uses the same rows and tests throughout and shows that
even the eventual number of scans can then depend on price.
-/

@[expose] public section
namespace Incidence.Join.HiddenRoot
open Shape

/-- Give both copies of zero two choices. Only false can pass label one. -/
def input (cheap : Bool) : Input (Fin 3) Bool where
  rows i := if i = 0 then [false,true] else [false]
  test _ j x _ := if j = 1 then !x else true
  price _ x := if x = cheap then 0 else 1

/-- Both left traces read their chosen right representative at zero. -/
def repeated : Shape (Fin 3) := join (tip 0) (tip 0)

/-- One more join observes the pruning caused by the hidden root. -/
def invalid := join (join repeated (tip 1)) (tip 2)

/-- Dropping visibility changes ordered boundaries and actual scan counts. -/
theorem differs :
    front (input false) repeated = [false,false] ∧
    front (input true) repeated = [true,true] ∧
    (run (input false) invalid).2 = 8 ∧ (run (input true) invalid).2 = 6 := by
  decide

end Incidence.Join.HiddenRoot
