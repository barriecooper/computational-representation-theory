module

public import CRT.Algebraic.Deformation.SectionCocycle
public import CRT.Algebraic.Deformation.SectionPencil
public import CRT.Algebraic.Deformation.InterfaceMetric

/-! # Projection price for one common section, with a sharp weighted pencil -/

@[expose] public section
noncomputable section
namespace Incidence.Extension.Sequence
open LinearMap
variable {K I N E Q H : Type} [RCLike K] [AddCommGroup N] [Module K N]
  [AddCommGroup E] [Module K E] [AddCommGroup Q] [Module K Q]
  [NormedAddCommGroup H] [InnerProductSpace K H] [FiniteDimensional K H]
  (S : Sequence K I N E Q) (C : (I → Q →ₗ[K] N) →ₗ[K] H)

/-- A metric chart can incorporate row weights or changes of basis. -/
def residual := C (S.error S.lift) -
  (range (C.comp S.boundary)).starProjection (C (S.error S.lift))

/-- Projection is attained by an actual linear section, without requiring
uniqueness of the correction or injectivity of the metric chart. -/
theorem attained : ∃ s : Q →ₗ[K] E, (∀ q, S.π (s q) = q) ∧
    C (S.error s) = S.residual C := by
  let L := range (C.comp S.boundary)
  obtain ⟨h,e⟩ := L.starProjection_apply_mem (C (S.error S.lift))
  let s := S.lift - S.inc.comp h
  have hs : ∀ q, S.π (s q) = q := by simp [s,S.lift_eq,S.zero_inc]
  refine ⟨s,hs,?_⟩
  have eq : S.error s = S.error S.lift - S.boundary h := by
    ext i q
    apply S.mono
    change S.inc (S.error s i q) = S.inc (S.error S.lift i q -
      (S.lower i (h q) - h ((S.act i).2 q)))
    rw [S.factor hs,map_sub,S.factor S.lift_eq,map_sub,← S.left]
    change (S.act i).1 (S.lift q - S.inc (h q)) -
      (S.lift ((S.act i).2 q) - S.inc (h ((S.act i).2 q))) = _
    rw [map_sub]
    abel
  rw [eq,map_sub]
  exact congrArg (C (S.error S.lift) - ·) e

theorem pythagoras {s : Q →ₗ[K] E} (hs : ∀ q, S.π (s q) = q) :
    ‖C (S.error s)‖^2 = ‖S.residual C‖^2 + ‖C (S.error s) - S.residual C‖^2 := by
  let L := range (C.comp S.boundary)
  have orth : S.residual C ∈ Lᗮ := L.sub_starProjection_mem_orthogonal _
  obtain ⟨t,ht,e⟩ := S.attained C
  obtain ⟨h,m⟩ := S.difference hs ht
  have mem : C (S.error s) - S.residual C ∈ L := ⟨h,by rw [comp_apply,m,map_sub,e]⟩
  have a := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    ((Submodule.mem_orthogonal _ _).mp orth _ mem)
  rw [sub_add_cancel,add_comm] at a
  simpa only [pow_two] using a

theorem price_zero (faithful : Function.Injective C) :
    ‖S.residual C‖^2 = 0 ↔ Common S.π S.act := by
  constructor
  · intro e
    have z : S.residual C = 0 := norm_eq_zero.mp (by nlinarith)
    obtain ⟨s,h,r⟩ := S.attained C
    apply S.vanishes.mp
    rw [← S.independent h,faithful (r.trans (z.trans (map_zero C).symm)),map_zero]
  · intro h
    have m := S.vanishes.mpr h
    rw [obstruction,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at m
    obtain ⟨u,e⟩ := m
    have mem : C (S.error S.lift) ∈ range (C.comp S.boundary) := ⟨u,congrArg C e⟩
    simp [residual,Submodule.starProjection_eq_self_iff.mpr mem]

end Incidence.Extension.Sequence

namespace Incidence.Extension.Pencil

/-- Row weights a,b price the two coordinates of each generator at the
unit quotient vector. On a section these are the entire discrepancies. -/
def price (a b : ℝ) (x : Space) :=
  a * (‖P x 3‖^2 + ‖P x 4‖^2) + b * (‖Q x 3‖^2 + ‖Q x 4‖^2)

theorem complete_square (a b : ℝ) (pos : 0 < a+b) (x : Space) (e : π x = 1) :
    price a b x = a*b/(a+b) + a*‖x 0‖^2 + b*‖x 2‖^2 +
      (a+b)*‖x 1 + ((a/(a+b) : ℝ) : ℂ)‖^2 := by
  change x 5 = 1 at e
  change a * (‖x 0‖^2 + ‖x 1 + x 5‖^2) + b * (‖x 1‖^2 + ‖x 2‖^2) = _
  rw [e]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im]
  field_simp
  ring

theorem sharp (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∃ x, π x = 1 ∧ price a b x = a*b/(a+b)) ∧
    ∀ x, π x = 1 → a*b/(a+b) ≤ price a b x := by
  have pos := add_pos ha hb
  constructor
  · let x : Space := ![0,-((a/(a+b) : ℝ) : ℂ),0,0,0,1]
    have e : π x = 1 := rfl
    exact ⟨x,e,by rw [complete_square a b pos x e]; simp [x]⟩
  · intro x e
    rw [complete_square a b pos x e]
    exact ((le_add_of_nonneg_right (by positivity : 0 ≤ a*‖x 0‖^2)).trans
      (le_add_of_nonneg_right (by positivity : 0 ≤ b*‖x 2‖^2))).trans
      (le_add_of_nonneg_right (by positivity))

end Incidence.Extension.Pencil
