module

public import CRT.Algebraic.Observation.AllocationGain
public import CRT.Algebraic.Observation.MixedStopping

/-!
# A predictable last query with a real bit bill

After an observed history choose a finite coin tree. Every branch
ends in a code or a final query followed by a two-entry table.
`path` verifies the mixed execution. `frequency` conditions on a
physical state without exposing the unbought bit to the controller.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Fair
open Finset
open scoped Classical

variable {A I T S : Type} {d : ℕ}

/-- Any finite adaptive binary draw tree before the last lookup. -/
inductive Choice (A : Type) : ℕ → Type
  /-- Emit without a query. -/
  | quit {d : ℕ} (a : A) : Choice A d
  /-- Use one query with an arbitrary permitted decoder. -/
  | buy {d : ℕ} (dec : Bool → A) : Choice A d
  /-- Only the visited subtree spends any more bits. -/
  | toss {d : ℕ} (l r : Choice A d) : Choice A (d+1)

namespace Choice

/-- Compile to the mixed reader, addressing a specified final bit. -/
def play (i : I) : {d : ℕ} → Choice A d → Plan I A d
  | _, .quit a => .stop a
  | _, .buy f => .ask i (.stop (f true)) (.stop (f false))
  | _, .toss l r => .draw (play i l) (play i r)

/-- Query indicator, computed without the query reply. -/
def use : {d : ℕ} → Choice A d → Tape d → ℝ
  | _, .quit _, _ => 0
  | _, .buy _, _ => 1
  | _, .toss l r, u => if u 0 then l.use (Fin.tail u) else r.use (Fin.tail u)

/-- Actual draw count, also independent of the final reply. -/
def bits : {d : ℕ} → Choice A d → Tape d → ℕ
  | _, .quit _, _ => 0
  | _, .buy _, _ => 0
  | _, .toss l r, u => 1 + if u 0 then l.bits (Fin.tail u) else r.bits (Fin.tail u)

/-- Terminal lookup on the selected branch. -/
def out : {d : ℕ} → Choice A d → Tape d → Bool → A
  | _, .quit a, _, _ => a
  | _, .buy f, _, b => f b
  | _, .toss l r, u, b => if u 0 then l.out (Fin.tail u) b else r.out (Fin.tail u) b

/-- The actual trace charges every visited draw, and only a purchased
query can make the output depend on its reply. -/
theorem path (P : Choice A d) (u : Tape d) (i : I) (x : I → Bool) (c : Option I → ℝ) :
    charge c ((P.play i).log u x) = P.bits u * c none + P.use u * c (some i) ∧
    (P.play i).answer u x = P.out u (x i) := by
  induction P with
  | quit => simp [play,charge,Plan.log,bits,use,Plan.answer,out]
  | buy => cases h : x i <;> simp [play,charge,Plan.log,bits,use,Plan.answer,out,h]
  | toss l r hl hr =>
    have step (z : Record I) (b : Bool) : charge c ((none,b)::z) = c none + charge c z := rfl
    cases h : u 0 <;>
      simp [play,Plan.log,bits,use,Plan.answer,out,h,step,hl,hr] <;> ring

/-- Pathwise independence on unqueried branches. -/
theorem before (P : Choice A d) (u : Tape d) (b : Bool) :
    (P.use u = 0 ∧ P.out u b = P.out u false) ∨ P.use u = 1 := by
  induction P with
  | quit => exact .inl ⟨rfl,rfl⟩
  | buy => exact .inr rfl
  | toss l r hl hr =>
    cases h : u 0
    · simpa [use,out,h] using hr (Fin.tail u)
    · simpa [use,out,h] using hl (Fin.tail u)

/-- Mean over the independent tapes, keeping the physical state fixed. -/
def frequency (P : Choice A d) := mean P.use

/-- A real controller gives a legal fractional selector on any histories.
The same rate applies to every hidden state with that observation. -/
theorem predictable (P : T → Choice A d) (o : S → T) :
    Law.Rate (fun s => (P (o s)).frequency) ∧
    Determines o (fun s => (P (o s)).frequency) := by
  refine ⟨fun s => ?_,fun x y h => congrArg (fun t => (P t).frequency) h⟩
  have bounds (u : Tape d) : 0 ≤ (P (o s)).use u ∧ (P (o s)).use u ≤ 1 := by
    rcases (P (o s)).before u false with ⟨h,_⟩|h <;> simp [h]
  refine ⟨div_nonneg (sum_nonneg fun u _ => (bounds u).1) (by positivity),?_⟩
  exact (div_le_div_of_nonneg_right (sum_le_sum (s := univ)
    (fun u _ => (bounds u).2)) (by positivity : (0:ℝ) ≤ 2^d)).trans (flat 1).le

/-- The conditional event probability is a dyadic fraction. -/
theorem grid (P : Choice A d) :
    P.frequency = ((univ.filter fun u => P.use u = 1).card : ℝ) / 2^d := by
  unfold frequency mean
  congr 1
  calc
    _ = ∑ u : Tape d, if P.use u = 1 then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro u _
      rcases P.before u false with ⟨h,_⟩|h <;> simp [h]
    _ = _ := by simp

end Choice

end Incidence.Transcript.Fair
