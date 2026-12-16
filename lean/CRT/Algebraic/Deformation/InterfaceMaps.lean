module

public import CRT.Algebraic.Deformation.Gluing

/-! # Interface comparison and staged matching -/

@[expose] public section
noncomputable section
namespace Incidence.Gluing
open LinearMap
variable {R X Y H U V W : Type} [CommRing R] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup H] [Module R H]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]
  {A : X →ₗ[R] Y} {D : X →ₗ[R] H} {B : U →ₗ[R] V} {E : U →ₗ[R] W}

/-- Simultaneously transport local equations and interface signals. -/
structure Comparison (A : X →ₗ[R] Y) (D : X →ₗ[R] H)
    (B : U →ₗ[R] V) (E : U →ₗ[R] W) where
  state : X →ₗ[R] U
  output : Y →ₗ[R] V
  signal : H →ₗ[R] W
  local_eq : ∀ x, B (state x) = output (A x)
  match_eq : ∀ x, E (state x) = signal (D x)

namespace Comparison
variable (f : Comparison A D B E)

def cochain : (overlap A D).Hom (overlap B E) where
  f₀ := (f.state.comp (ker A).subtype).codRestrict _ fun x =>
    mem_ker.mpr ((f.local_eq x).trans (by rw [mem_ker.mp x.property,map_zero]))
  f₁ := (f.signal.comp (range D).subtype).codRestrict _ fun x => by
    obtain ⟨u,h⟩ := x.property
    exact ⟨f.state u,(f.match_eq u).trans (congrArg f.signal h)⟩
  f₂ := 0
  map₀ := LinearMap.ext fun x => Subtype.ext (f.match_eq x)
  map₁ := by ext; simp [overlap]

def transport : (range D ⧸ range (adjust A D)) →ₗ[R] range E ⧸ range (adjust B E) :=
  (range (adjust A D)).liftQ ((range (adjust B E)).mkQ.comp f.cochain.f₁) (by
    rintro _ ⟨k,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ⟨f.cochain.f₀ k,LinearMap.congr_fun f.cochain.map₀ k⟩)

theorem natural (x : X) :
    f.transport (obstruction A D x) = obstruction B E (f.state x) :=
  congrArg (range (adjust B E)).mkQ
    (show f.cochain.f₁ (D.rangeRestrict x) = E.rangeRestrict (f.state x) from
      Subtype.ext (f.match_eq x).symm)

def globalMap : (Y ⧸ range (joint A D)) →ₗ[R] V ⧸ range (joint B E) :=
  (range (joint A D)).liftQ ((range (joint B E)).mkQ.comp f.output) (by
    rintro _ ⟨k,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ⟨⟨f.state k,mem_ker.mpr ((f.match_eq k).trans
        (by rw [mem_ker.mp k.property,map_zero]))⟩,f.local_eq k⟩)

theorem connecting (u : range D) :
    f.globalMap (descend A D u) = descend B E (f.cochain.f₁ u) := by
  obtain ⟨x,rfl⟩ := (show ∃ x, D.rangeRestrict x = u from u.property.imp fun _ h => Subtype.ext h)
  have h : f.cochain.f₁ (D.rangeRestrict x) = E.rangeRestrict (f.state x) :=
    Subtype.ext (f.match_eq x).symm
  rw [h,descend_apply,descend_apply,f.local_eq]
  rfl
end Comparison

/-- Match a second group of interfaces inside the first matched space.
Keep the entire first fibre, since choosing one representative may lose lifts. -/
theorem stages (A : X →ₗ[R] Y) (D : X →ₗ[R] H) (F : X →ₗ[R] W) :
    range (joint (joint A D) (F.comp (ker D).subtype)) =
      range (joint A (D.prod F)) := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨⟨x.val.val,mem_ker.mpr (Prod.ext (mem_ker.mp x.val.property)
      (mem_ker.mp x.property))⟩,rfl⟩
  · rintro ⟨x,rfl⟩
    have h := mem_ker.mp x.property
    exact ⟨⟨⟨x.val,mem_ker.mpr (congrArg Prod.fst h)⟩,mem_ker.mpr
      (congrArg Prod.snd h)⟩,rfl⟩

variable {ι κ : Type} {S T : ι → Type} [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)]
  [∀ i, AddCommGroup (T i)] [∀ i, Module R (T i)]

/-- Each row may read several nodes, including repeated incident signals. -/
theorem network (a : ∀ i, S i →ₗ[R] T i) (d : κ → ((i : ι) → S i) →ₗ[R] H)
    (x : ∀ i, S i) :
    obstruction (LinearMap.pi fun i => (a i).comp (proj i)) (LinearMap.pi d) x = 0 ↔
    ∃ z, (∀ i, a i (z i) = a i (x i)) ∧ ∀ j, d j z = 0 := by
  rw [vanish]
  simp only [funext_iff,pi_apply,comp_apply,proj_apply,Pi.zero_apply]

/-- Even all two-row tests can miss a single global obstruction. -/
theorem triple [Nontrivial R] :
    (∀ i : Fin 3, ∃ x : Fin 3 → R, ∑ j, x j = 1 ∧ ∀ j ≠ i, x j = 0) ∧
    ¬ ∃ x : Fin 3 → R, ∑ j, x j = 1 ∧ ∀ j, x j = 0 := by
  constructor
  · intro i
    exact ⟨fun j => if j = i then 1 else 0,by simp,fun j h => ite_eq_right h⟩
  · rintro ⟨x,h,e⟩
    simp [e] at h

end Incidence.Gluing
