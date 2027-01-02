module

public import CRT.Algebraic.Observation.ReliabilityLaw

/-!
# Refining a blind sign read

The enhanced sign protocol records the flag on both arms. First
emulate any blind reader, using the same tape and ignoring this new
information. Only a change of continuation uses the flag for allocation.
The two path theorems expose the complete resource vector by arbitrary
event tariffs, before terminal lookup and emission.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Fair
open Finset
open scoped Classical

namespace Reliability

variable {d : ℕ}

/-- Zero or either sign of three possible magnitudes. -/
abbrev Code := Option (Bool × Fin 3)

/-- A single common terminal table. -/
def value : Code → ℝ
  | none => 0
  | some (b,i) => sign b * (if i = 0 then 3/8 else if i = 1 then 1/2 else 1)

/-- Decoder for a purchased bit. -/
def exactCode (b : Bool) : Code := some (b,2)

/-- False names the initial read, true the last query. -/
def base (s : World) (i : Bool) := if i then truth s else s.1

/-- The additional address returns the reliability flag. -/
def richer (s : World) : Option Bool → Bool
  | none => s.2.1
  | some i => base s i

/-- The initial read always records the extra answer, even though the
old reader cannot branch on it. Final queries are copied verbatim. -/
def upgrade : Adapter base richer where
  code
    | false => .get (some false) (.get none (.ret true) (.ret true))
        (.get none (.ret false) (.ret false))
    | true => .get (some true) (.ret true) (.ret false)
  correct i s := by cases i <;> simp [Block.bit,richer,base]; split_ifs <;> simp_all

/-- Ask the sign then run the chosen draw tree. -/
def ordinary (P : Bool → Choice Code d) : Plan Bool Code d :=
  .ask false ((P true).play true) ((P false).play true)

/-- Ask sign and flag and allow separate continuations. -/
def enhanced (P : Bool × Bool → Choice Code d) : Plan (Option Bool) Code d :=
  .ask (some false)
    (.ask none ((P (true,true)).play (some true)) ((P (true,false)).play (some true)))
    (.ask none ((P (false,true)).play (some true)) ((P (false,false)).play (some true)))

private theorem carry (C : Choice Code d) :
    upgrade.lift (C.play true) = C.play (some true) := by
  induction C with
  | quit => rfl
  | buy => rfl
  | toss _ _ hl hr => simp [Choice.play,Adapter.lift,hl,hr]

/-- An operational identity for *every* blind strategy, even if its draw
tree depends on the sign. Hence Adapter.gain applies to this comparison. -/
theorem emulation (P : Bool → Choice Code d) :
    upgrade.lift (ordinary P) = enhanced (fun z => P z.1) := by
  unfold ordinary enhanced
  rw [Adapter.lift,carry,carry]
  rfl

/-- Two worlds that no blind sign log separates can be distinguished
by the emulation before any subsequent decision. -/
theorem strict :
    let P := ordinary (d := 0) (fun _ => .quit none)
    let u : Tape 0 := fun _ => false
    let s : World := (true,true,false)
    let t : World := (true,false,false)
    P.log u (base s) = P.log u (base t) ∧
      (upgrade.lift P).log u (richer s) ≠ (upgrade.lift P).log u (richer t) := by
  decide

/-- The blind record includes the sign even if the policy immediately quits. -/
theorem ordinaryPath (P : Bool → Choice Code d) (s : World) (u : Tape d)
    (c : Option Bool → ℝ) :
    let C := P (blind s)
    let R := ordinary P
    charge c (R.log u (base s)) =
      c (some false) + (C.bits u * c none + C.use u * c (some true)) ∧
    R.answer u (base s) = C.out u (truth s) := by
  have add (b : Bool) (l : Record Bool) :
      charge c ((some false,b)::l) = c (some false) + charge c l := rfl
  have z := (P (blind s)).path u true (base s) c
  cases h : s.1 <;>
    simp only [ordinary,Plan.log,Plan.answer,base,blind,h,add,ite_true,Bool.false_eq_true,
      ite_false] at z ⊢ <;> exact ⟨congrArg (c (some false) + ·) z.1,z.2⟩

/-- Separate tariffs for sign, flag, executed draws and exact query.
Only the selected continuation incurs its bill. -/
theorem enhancedPath (P : Bool × Bool → Choice Code d) (s : World) (u : Tape d)
    (c : Option (Option Bool) → ℝ) :
    let C := P (flag s)
    let R := enhanced P
    charge c (R.log u (richer s)) =
      c (some (some false)) + (c (some none) +
        (C.bits u * c none + C.use u * c (some (some true)))) ∧
    R.answer u (richer s) = C.out u (truth s) := by
  have add (i : Option Bool) (b : Bool) (l : Record (Option Bool)) :
      charge c ((some i,b)::l) = c (some i) + charge c l := rfl
  have z := (P (flag s)).path u (some true) (richer s) c
  cases h : s.1 <;> cases k : s.2.1 <;>
    simp only [enhanced,Plan.log,Plan.answer,richer,base,flag,h,k,add,ite_true,
      Bool.false_eq_true,ite_false] at z ⊢ <;>
    exact ⟨congrArg (fun t => c (some (some false)) + (c (some none) + t)) z.1,z.2⟩

end Reliability

end Incidence.Transcript.Fair
