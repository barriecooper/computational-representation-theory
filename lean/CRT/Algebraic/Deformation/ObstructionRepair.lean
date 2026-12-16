module

public import CRT.Algebraic.Deformation.SemanticEnergy

/-! # When does an optimal tied repair stay optimal after splitting? -/

@[expose] public section

namespace Incidence.SemanticEnergy
open AffineGraph AffineGraph.Graph
noncomputable section

variable {V W E F A B : Type} [Fintype E] [Fintype F] [DecidableEq F]
  {G : Graph E A} {H : Graph F B} (q : G.Map H)
  (J : (V → ℝ) →ₗ[ℝ] (E → ℝ)) (L : (W → ℝ) →ₗ[ℝ] (F → ℝ))
  (w : E → ℝ) (hw : ∀ e, 0 < w e) (onto : Function.Surjective q.vertex)

include hw onto in
/-- Averaging every fine response into the coarse image is exactly
preservation of orthogonal obstructions by duplication. -/
theorem average_range_iff :
    (∀ u, q.average w (J u) ∈ L.range) ↔
    ∀ r, (∀ x, pairing (pushMass q.vertex w) (L x) r = 0) →
      ∀ u, pairing w (J u) (r ∘ q.vertex) = 0 := by
  constructor
  · intro h r hr u
    obtain ⟨x,e⟩ := h u
    rw [pairing_symm,← q.adjoint w hw,← e,pairing_symm,hr]
  intro h u
  let M := pushMass q.vertex w
  let y := q.average w (J u)
  have pos := pushMass_positive _ onto w hw
  obtain ⟨x,hx⟩ := repair L M pos y
  have hy : pairing M y (y-L x) = 0 := by
    rw [pairing_symm]
    exact (q.adjoint w hw _ _).trans ((pairing_symm _ _ _).trans (h _ hx u))
  have eq : y - L x = 0 := by
    rw [← pairing_self_zero _ _ pos,pairing_sub_right,pairing_symm,hy,
      pairing_symm _ _ (L x),hx,sub_self]
  exact ⟨x,(sub_eq_zero.mp eq).symm⟩

include hw onto in
omit [Fintype F] in
theorem reflects (h : ∀ u, q.average w (J u) ∈ L.range) (r : F → ℝ)
    (solve : r ∘ q.vertex ∈ J.range) : r ∈ L.range := by
  obtain ⟨u,hu⟩ := solve
  have e : q.average w (J u) = r := by
    rw [hu]
    funext a
    obtain ⟨i,rfl⟩ := onto a
    exact q.average_pull w hw r i
  exact e ▸ h u

include hw onto in
theorem split_repair (p : V → W) (comm : ∀ x, J (x ∘ p) = L x ∘ q.vertex)
    (h : ∀ u, q.average w (J u) ∈ L.range)
    (r : F → ℝ) (x : W → ℝ)
    (hx : ∀ y, pairing (pushMass q.vertex w) (L y) (r - L x) = 0)
    (u : V → ℝ) :
    pairing w (r ∘ q.vertex - J u) (r ∘ q.vertex - J u) =
      pairing (pushMass q.vertex w) (r - L x) (r - L x) +
        pairing w (J (x ∘ p - u)) (J (x ∘ p - u)) := by
  have orth := (average_range_iff q J L w hw onto).mp h _ hx
  rw [pushMass_pairing]
  have e : (r-L x) ∘ q.vertex = r ∘ q.vertex - J (x ∘ p) := by rw [comm]; rfl
  rw [e] at orth ⊢
  exact cost J w _ _ orth u

/-- Tying the two inputs kills the difference row entirely. -/
def difference : (Bool → ℝ) →ₗ[ℝ] (Unit → ℝ) where
  toFun x _ := x true - x false
  map_add' x y := by funext; exact add_sub_add_comm _ _ _ _
  map_smul' c x := by funext; exact (smul_sub c _ _).symm

theorem lost_obstruction :
    (∀ x : Unit → ℝ, difference (x ∘ fun _ => ()) = 0) ∧
    (fun _ => 1) ∈ difference.range ∧
    ¬ ∃ x : Unit → ℝ, difference (x ∘ fun _ => ()) = fun _ => 1 := by
  refine ⟨fun x => funext fun _ => sub_self _,⟨fun i => if i then 1 else 0,?_⟩,?_⟩
  · funext; exact sub_zero _
  rintro ⟨x,h⟩
  have e : x () - x () = 1 := congrFun h ()
  simp at e

end
end Incidence.SemanticEnergy
