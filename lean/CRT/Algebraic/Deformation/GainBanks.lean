module

public import CRT.Algebraic.Deformation.Lifting.WeakPrice
public import CRT.Algebraic.Deformation.PortJet

/-! # Cancellation between three gain banks under an outer label tie

Three slots feed two readings. The front sums the first two and the back sums the last two.
Tying the outer slots makes both readings identical, so preserving the front image alone
cannot guarantee access to independent corrections.
-/

@[expose] public section
noncomputable section
namespace Incidence.GainBanks
open LinearMap Budget
open scoped RealInnerProductSpace
variable {U Z : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]


/-- Three banks with the product Euclidean norm. -/
abbrev Slots (V : Type) [NormedAddCommGroup V] := Pair V (Pair V V)

/-- Pack three slot vectors in their fixed order. -/
def triple (a b c : U) : Slots U := WithLp.toLp 2 (a,WithLp.toLp 2 (b,c))

/-- The strong observation of a triple. Keeping it fixed forces the first two changes to cancel. -/
def front : Slots U →ₗ[ℝ] U where
  toFun x := x.fst + x.snd.fst
  map_add' _ _ := by simp; abel
  map_smul' _ _ := by simp [smul_add]

/-- The second reading shares the middle bank. On the kernel of the front it measures the
available weak response. -/
def back : Slots U →ₗ[ℝ] U where
  toFun x := x.snd.fst + x.snd.snd
  map_add' _ _ := by simp; abel
  map_smul' _ _ := by simp [smul_add]

/-- Banks one and three use the same parameter vector. -/
def labels : Fin 3 → Bool := fun i => decide (i = 1)

/-- Copy the outer label into the first and last banks. -/
def assign : (Bool → U) →ₗ[ℝ] Slots U where
  toFun u := let v := PortJet.copy ℝ U labels u
             triple (v 0) (v 1) (v 2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Subspace of slot assignments respecting the outer tie. -/
abbrev shared (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U] :=
  range (assign (U := U))

/-- The outer tie imposes precisely equality of the outer vectors. -/
theorem equality (x : Slots U) : x ∈ shared U ↔ x.fst = x.snd.snd := by
  constructor
  · rintro ⟨u,rfl⟩
    rfl
  intro h
  refine ⟨fun i => if i then x.snd.fst else x.fst,?_⟩
  change triple x.fst x.snd.fst x.fst = x
  calc
    _ = triple x.fst x.snd.fst x.snd.snd := congrArg (triple x.fst x.snd.fst) h
    _ = x := rfl

/-- Tying the outer slots still permits every front reading. This is an image comparison before
imposing zero front response. -/
theorem unchanged : (shared U).map front = range front := by
  refine le_antisymm (Relative.image_le _ _) ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨triple (front x) 0 (front x),(equality _).mpr rfl,add_zero _⟩

/-- Under the outer tie, a change invisible at the front is invisible at the back too. Compare
the adjacent tie, which retains the third slot. -/
theorem cancel (x : shared U) : back x.val = front x.val := by
  change x.val.snd.fst + x.val.snd.snd = x.val.fst + x.val.snd.fst
  rw [(equality x.val).mp x.property,add_comm]

/-- Complete the square on the front kernel. The excess term vanishes when twice the middle slot
equals the last, exposing the cheapest lift of a back response. -/
theorem kernel_price (x : ker (front (U := U))) :
    3 * ‖x.val‖ ^ 2 = 2 * ‖back x.val‖ ^ 2 + ‖(2 : ℝ) • x.val.snd.fst - x.val.snd.snd‖ ^ 2 := by
  have h : x.val.fst + x.val.snd.fst = 0 := mem_ker.mp x.property
  change 3 * ‖x.val‖ ^ 2 = 2 * ‖x.val.snd.fst + x.val.snd.snd‖ ^ 2 + _
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2,
    eq_neg_of_add_eq_zero_left h,norm_neg,norm_add_sq_real,norm_sub_sq_real,
    real_inner_smul_left,norm_smul,Real.norm_ofNat]
  ring

/-- Least-cost slot choice keeping the front fixed and realising the requested back reading. -/
def optimal (y : U) : ker (front (U := U)) :=
  ⟨triple (-((1 / 3 : ℝ) • y)) ((1 / 3 : ℝ) • y) ((2 / 3 : ℝ) • y),
    mem_ker.mpr (neg_add_cancel _)⟩

/-- The chosen kernel vector supplies the desired back response. -/
theorem realizes (y : U) : back (optimal y).val = y := by
  change (1 / 3 : ℝ) • y + (2 / 3 : ℝ) • y = y
  rw [← add_smul]
  norm_num

/-- For a free triple the displayed lift spends two thirds of the squared response norm. This
accounts for the square root factor in the limiting radius. -/
theorem optimal_price (y : U) : 3 * ‖(optimal y).val‖ ^ 2 = 2 * ‖y‖ ^ 2 := by
  rw [kernel_price,realizes]
  change _ + ‖(2 : ℝ) • ((1 / 3 : ℝ) • y) - (2 / 3 : ℝ) • y‖ ^ 2 = _
  rw [smul_smul,show (2 : ℝ) * (1 / 3) = 2 / 3 by norm_num,sub_self,norm_zero]
  ring

end Incidence.GainBanks
