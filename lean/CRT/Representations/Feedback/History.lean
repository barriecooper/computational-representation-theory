module

public import CRT.Representations.Feedback.SiteCover
public import CRT.Representations.Feedback.TemporalSplit

/-!
# Infinite histories of complete incidence assignments

A window leaves the final bank free. Use `recover` to read a coherent
tower and `realization` to compare matching charts with a single history.
-/

@[expose] public section
namespace Incidence.TimeExpansion.Slice
variable {S : Signature} {B : Slice S} {M : Model S} {I O : Type*}

/-- Fixed observations and initial condition for every horizon. -/
structure Request (B : Slice S) (M : Model S) (I O : Type*) where
  read : B.Readouts M I O
  start : B.Bank M
  input : ℕ → I
  output : ℕ → O

namespace Request
variable (P : Request B M I O)

/-- Actual expanded assignments with no demand on the last bank. -/
@[ext] structure Window (n : ℕ) where
  val : Assignment (B.expand n) M
  first : B.atBank val 0 = P.start
  sees : ∀ i, P.read.input ((B.toSchedule val).frame i) = P.input i.val ∧
    P.read.output ((B.toSchedule val).frame i) = P.output i.val

/-- A bank at each boundary and a full witness at each tick. -/
@[ext] structure History where
  bank : ℕ → B.Bank M
  frame : ℕ → Assignment B.openPresentation M
  first : bank 0 = P.start
  tick : ∀ i, B.readBank M (frame i) false = bank i ∧
    B.readBank M (frame i) true = bank (i+1) ∧
    P.read.input (frame i) = P.input i ∧ P.read.output (frame i) = P.output i

variable {P} {l m n : ℕ}

/-- Restrict by the original diagram inclusion, keeping the seam. -/
def cut (h : m ≤ n) (x : P.Window n) : P.Window m :=
  ⟨x.val.restrict (B.prefix h), x.first, by intro i; rw [Slice.prefix_frame]; exact x.sees (i.castLE h)⟩

/-- The first component of temporal splitting is this restriction. -/
theorem earlier (x : P.Window (m+n)) :
    (cut (Nat.le_add_right m n) x).val = (B.split (m := m) (n := n) x.val).val.1 := rfl

/-- No change at equal horizons. -/
theorem same (x : P.Window n) : cut le_rfl x = x := by
  apply Window.ext
  apply Hom.ext_components
  · funext s v; cases v <;> rfl
  · rfl

/-- Composition includes the restriction to zero ticks. -/
theorem nested (a : l ≤ m) (b : m ≤ n) (x : P.Window n) :
    cut a (cut b x) = cut (a.trans b) x := by
  apply Window.ext
  apply Hom.ext_components
  · funext s v; cases v <;> rfl
  · rfl

/-- Reassemble a finite expanded assignment from actual tick witnesses. -/
def window (x : P.History) (n : ℕ) : P.Window n := by
  let s : B.Schedule n M :=
    { state := fun a i => x.bank i.val a
      frame := fun i => x.frame i.val
      previous := fun i a w => congrFun (congrFun (x.tick i.val).1 a) w
      next := fun i a w => congrFun (congrFun (x.tick i.val).2.1 a) w }
  refine ⟨B.fromSchedule s,x.first,?_⟩
  have e : B.toSchedule (B.fromSchedule s) = s := (B.assignmentEquiv n M).apply_symm_apply s
  rw [e]
  exact fun i => (x.tick i.val).2.2

/-- Recover all ports and occurrence tags of a retained frame. -/
theorem frame_eq (x : P.History) (i : Fin n) :
    (B.toSchedule (window x n).val).frame i = x.frame i.val := by
  change (B.toSchedule (B.fromSchedule _)).frame i = _
  rw [show ∀ s : B.Schedule n M, B.toSchedule (B.fromSchedule s) = s from
    (B.assignmentEquiv n M).apply_symm_apply]

/-- Coherence of finite observations. -/
theorem compatible (x : P.History) (h : m ≤ n) : cut h (window x n) = window x m := by
  apply Window.ext
  apply Hom.ext_components
  · funext s v; cases v <;> rfl
  · rfl

variable (P) in
/-- Every pair of levels agrees under restriction. -/
def Coherent (f : ∀ n, P.Window n) := ∀ ⦃m n⦄ (h : m ≤ n), cut h (f n) = f m

variable {f : ∀ n, P.Window n}

/-- Read a retained bank at its earliest available level. -/
theorem bank_at (h : P.Coherent f) (i : Fin (n+1)) :
    B.atBank (f n).val i = B.atBank (f i.val).val (Fin.last _) := by
  rw [← h (Nat.le_of_lt_succ i.isLt)]
  rfl

/-- Read a retained frame at its earliest available level. -/
theorem frame_at (h : P.Coherent f) (i : Fin n) :
    (B.toSchedule (f n).val).frame i =
      (B.toSchedule (f (i.val+1)).val).frame (Fin.last _) := by
  rw [← h (show i.val+1 ≤ n from i.isLt)]
  simp only [cut, Slice.prefix_frame]; rfl

/-- Take each bank and each frame at its first appearance. -/
def recover (h : P.Coherent f) : P.History where
  bank i := B.atBank (f i).val (Fin.last _)
  frame i := (B.toSchedule (f (i+1)).val).frame (Fin.last _)
  first := (f 0).first
  tick i := by
    refine ⟨?_,?_,(f (i+1)).sees (Fin.last _)⟩
    · exact bank_at h (Fin.last i).castSucc
    · rfl

/-- The tower is recovered as assignments, including the initial bank. -/
theorem recover_cut (h : P.Coherent f) (n : ℕ) : window (recover h) n = f n := by
  apply Window.ext
  apply (B.assignmentEquiv n M).injective
  apply Schedule.ext
  · funext s i w
    exact congrFun (congrFun (bank_at h i).symm s) w
  · funext i
    exact (frame_eq (recover h) i).trans (frame_at h i).symm

/-- Reading back the tower of a history preserves every field. -/
theorem recover_prefix (x : P.History) :
    recover (f := window x) (fun _ _ h => compatible x h) = x := by
  apply History.ext
  · rfl
  · funext i; exact frame_eq x (Fin.last i)

variable {J : ℕ → Type*} (C : ∀ n, SiteCover (B.expand n) (J n))
  (R : ∀ {m n}, (h : m ≤ n) → (C n).Refinement (C m) (B.prefix h))

/-- Descent makes the choice of parent immaterial on matching data. -/
theorem pull_iff (a : (C n).Matching M) (b : (C m).Matching M)
    (h : m ≤ n) :
    (C n).pull (C m) (R h) a = b ↔
      ((C n).join a).restrict (B.prefix h) = (C m).join b := by
  rw [← (C n).naturality (C m) (R h)]
  exact (Equiv.apply_eq_iff_eq (C m |>.descent M).symm).symm

/-- Recover a history from matching charts. The level witnesses certify
the prescribed observations after descent, including at zero ticks. -/
theorem realization (f : ∀ n, P.Window n) (a : ∀ n, (C n).Matching M)
    (e : ∀ n, (C n).join (a n) = (f n).val) :
    (∀ ⦃m n⦄ (h : m ≤ n), (C n).pull (C m) (R h) (a n) = a m) ↔
      ∃ x : P.History, ∀ n, (C n).split (window x n).val = a n := by
  constructor
  · intro g
    have u : P.Coherent f := by
      intro m n h
      apply Window.ext
      exact (show (f n).val.restrict (B.prefix h) = (f m).val by
        rw [← e, ← e]; exact (pull_iff C R _ _ h).mp (g h))
    refine ⟨recover u, fun n => ?_⟩
    rw [recover_cut, ← e]
    exact (C n |>.descent M).apply_symm_apply _
  · rintro ⟨x,rfl'⟩ m n h
    apply (pull_iff C R _ _ h).mpr
    have j (i) : (C i).join (a i) = (window x i).val := by
      rw [← rfl']
      exact (C i |>.descent M).symm_apply_apply _
    rw [j,j]
    exact congrArg Window.val (compatible x h)

end Request
end Incidence.TimeExpansion.Slice
