module

public import CRT.Algebraic.Deformation.GainBudget

/-! # A different equality policy keeps directions but charges a premium

Tying slots one and two has a different effect from tying one and three. Keeping the front
sum zero forces both adjacent slots to vanish. Slot three can still produce any back reading,
but now carries its full norm.
-/

@[expose] public section
noncomputable section
namespace Incidence.GainBanks
open LinearMap Budget
open scoped RealInnerProductSpace
variable {U Z : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]


def adjacentLabels : Fin 3 → Bool := fun i => decide (i = 2)

def adjacentAssign : (Bool → U) →ₗ[ℝ] Slots U where
  toFun u := let v := PortJet.copy ℝ U adjacentLabels u
             triple (v 0) (v 1) (v 2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev adjacent (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U] :=
  range (adjacentAssign (U := U))

theorem adjacent_iff (x : Slots U) : x ∈ adjacent U ↔ x.fst = x.snd.fst := by
  constructor
  · rintro ⟨u,rfl⟩
    rfl
  intro h
  refine ⟨fun i => if i then x.snd.snd else x.fst,?_⟩
  change triple x.fst x.fst x.snd.snd = x
  exact congrArg (fun a => triple x.fst a x.snd.snd) h

/-- The adjacent tie preserves the front image. A requested sum can be split equally between the
two tied slots. -/
theorem adjacent_base : (adjacent U).map front = range front := by
  refine le_antisymm (Relative.image_le _ _) ?_
  rintro _ ⟨x,rfl⟩
  let u := (1 / 2 : ℝ) • front x
  refine ⟨triple u u 0,(adjacent_iff _).mpr rfl,?_⟩
  change u + u = front x
  unfold u
  rw [← add_smul,show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,one_smul]

/-- Tied gains can preserve directions yet change prices. With the first two slots equal and
their sum zero, a unit back reading costs norm one. Free slots need only squared norm 2/3.
The tariff measures the triple, not the number of distinct labels. -/
theorem adjacent_price (x : Slots U) (hx : x ∈ adjacent U) (he : front x = 0) :
    ‖back x‖ = ‖x‖ := by
  have e := (adjacent_iff x).mp hx
  change x.fst + x.snd.fst = 0 at he
  rw [e,← two_smul ℝ] at he
  have z := (smul_eq_zero.mp he).resolve_left (by norm_num)
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖x.snd.fst + x.snd.snd‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2,e,z]
  simp

open Filter
open scoped Topology

theorem quotient_limit {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ U]
    (D E : X →ₗ[ℝ] U) (S : Submodule ℝ X) (C : U →ₗ[ℝ] Z)
    (down : ∀ x ∈ S, D x = 0 → ‖E x‖ = ‖x‖)
    (up : ∀ u, ∃ x ∈ S, D x = 0 ∧ E x = u)
    (y : Z) {R : ℝ} (hr : 0 < R) :
    Tendsto (fun t => tiedPrice (stack D (C.comp E) t) S
      (WithLp.toLp 2 ((0 : U),y)) (R / |t|)) (𝓝[≠] 0) (𝓝 (value C y R)) := by
  let A := cut D S
  let B := cut (C.comp E) S
  have h := stack_limit A B (WithLp.toLp 2 ((0 : U),y)) hr
  have eq : value (cut B (ker A)) y R = value C y R := by
    apply le_antisymm
    · apply Budget.compare _ _ _ _ hr.le
      intro u
      obtain ⟨x,hx,he,hu⟩ := up u
      exact ⟨⟨⟨x,hx⟩,LinearMap.mem_ker.mpr he⟩,((down x hx he).symm.trans (congrArg norm hu)).le,
        congrArg C hu⟩
    apply Budget.compare _ _ _ _ hr.le
    intro x
    exact ⟨_,(down x.val.val x.val.property (LinearMap.mem_ker.mp x.property)).le,rfl⟩
  rw [stack_zero _ _ _ hr.le,eq] at h
  exact h

/-- In the punctured limit at input radius `R / |t|`, the adjacent policy offers the downstream
map radius R. The free limit offers a larger radius. The hypothesis R positive keeps this
scaling regime separate from zero budget. -/
theorem adjacent_limit [FiniteDimensional ℝ U] (C : U →ₗ[ℝ] Z)
    (y : Z) {R : ℝ} (hr : 0 < R) :
    Tendsto (fun t => tiedPrice (stack front (C.comp back) t) (adjacent U)
      (WithLp.toLp 2 ((0 : U),y)) (R / |t|)) (𝓝[≠] 0) (𝓝 (value C y R)) :=
  by
    have up (u : U) : ∃ x ∈ adjacent U, front x = 0 ∧ back x = u :=
      ⟨triple 0 0 u,(adjacent_iff _).mpr rfl,zero_add _,zero_add _⟩
    exact quotient_limit (X := Slots U) (U := U) (front (U := U)) (back (U := U))
      (adjacent U) C (adjacent_price (U := U)) up y hr

end Incidence.GainBanks
