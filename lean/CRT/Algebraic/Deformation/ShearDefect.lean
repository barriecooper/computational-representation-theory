module

public import CRT.Algebraic.Deformation.StagedAction

/-! # A one-step shear prevents an equivariant section -/

@[expose] public section
noncomputable section
namespace Incidence.Gluing.Shear
open LinearMap BilinearTensor

abbrev Pair := ℂ × ℂ
abbrev left : Pair →ₗ[ℂ] ℂ := fst _ _ _
abbrev right : Pair →ₗ[ℂ] ℂ := snd _ _ _
def shift : Pair →ₗ[ℂ] Pair := (0 : Pair →ₗ[ℂ] ℂ).prod left

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
  (A : Pair →ₗ[ℂ] Y) (t : Module.End ℂ Y) (comm : ∀ x, A (shift x) = t (A x))

def filtration (comm : ∀ x, A (shift x) = t (A x)) : Filtered A left right where
  allRows := ⟨shift,t,shift,comm,fun _ => rfl⟩
  initial := ⟨shift,t,0,comm,fun _ => rfl⟩
  same := rfl

theorem detect (inj : Function.Injective A) (x z : Pair) :
    obstruction A left x = obstruction A left z ↔ x.1 = z.1 := by
  rw [← sub_eq_zero,← map_sub,vanish]
  constructor
  · rintro ⟨w,e,m⟩
    rw [inj e] at m
    exact sub_eq_zero.mp m
  exact fun h => ⟨_,rfl,sub_eq_zero.mpr h⟩

/-- Even an invertible local response can have an indecomposable
two-stage defect. The first class has no fixed preimage. -/
theorem nonsplit (inj : Function.Injective A) :
    ¬ ∃ s : Defect A left →ₗ[ℂ] Defect A (left.prod right),
      Intertwines (filtration A t comm).initial.transport
        (filtration A t comm).allRows.transport s ∧
      ∀ q, (first A left right).transport (s q) = q := by
  rintro ⟨s,h,e⟩
  let q := obstruction A left (1,0)
  have z : (filtration A t comm).initial.transport q = 0 := by
    unfold q
    rw [Comparison.natural,vanish]
    exact ⟨_,rfl,rfl⟩
  have a := h q
  have b := e q
  obtain ⟨x,hx⟩ := represented _ _ (s q)
  rw [← hx,Comparison.natural] at b
  have u : x.1 = 1 := (detect A inj x (1,0)).mp b
  rw [z,map_zero,← hx,Comparison.natural] at a
  obtain ⟨v,hv,m⟩ := (vanish _ _ _).mp a.symm
  have r : x.1 = 0 := by
    rw [inj hv] at m
    exact congrArg Prod.snd m
  exact one_ne_zero (u.symm.trans r)

end Incidence.Gluing.Shear
