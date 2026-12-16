module

public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Linear representations of one arrow

For a fixed residual arrow a morphism is a commuting square. Its two
component maps give a kernel arrow and a quotient arrow. The transpose
square instead transports tangent and obstruction classes.
-/

@[expose] public section

namespace Incidence.LinearRepresentation

variable {K X Y U V : Type*} [CommRing K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- The additive space of commuting squares from J to L. -/
def squares (J : X →ₗ[K] Y) (L : U →ₗ[K] V) :
    Submodule K ((X →ₗ[K] U) × (Y →ₗ[K] V)) where
  carrier := {p | ∀ x, L (p.1 x) = p.2 (J x)}
  zero_mem' := by intro x; simp
  add_mem' := by
    intro p q hp hq x
    simp only [Prod.fst_add,Prod.snd_add,LinearMap.add_apply,map_add,hp x,hq x]
  smul_mem' := by
    intro c p hp x
    simp only [Prod.smul_fst,Prod.smul_snd,LinearMap.smul_apply,map_smul,hp x]

variable {J : X →ₗ[K] Y} {L : U →ₗ[K] V} {i : X →ₗ[K] U} {j : Y →ₗ[K] V}

theorem transpose (h : (i,j) ∈ squares J L) : (J,L) ∈ squares i j :=
  fun x => (h x).symm

/-- Componentwise kernel, commuting with the submodule inclusions. -/
def kernel (h : (i,j) ∈ squares J L) : i.ker →ₗ[K] j.ker :=
  J.restrict fun x hx => by
    change j (J x) = 0
    rw [← show L (i x) = j (J x) from h x, LinearMap.mem_ker.mp hx,map_zero]

/-- Componentwise cokernel, commuting with quotient projections. -/
def cokernel (h : (i,j) ∈ squares J L) : (U ⧸ i.range) →ₗ[K] (V ⧸ j.range) :=
  i.range.mapQ j.range L (by
    rintro _ ⟨x,rfl⟩
    exact ⟨J x,(h x).symm⟩)

theorem kernel_square (h : (i,j) ∈ squares J L) :
    (i.ker.subtype,j.ker.subtype) ∈ squares (kernel h) J := fun _ => rfl

theorem cokernel_square (h : (i,j) ∈ squares J L) :
    (i.range.mkQ,j.range.mkQ) ∈ squares L (cokernel h) := fun _ => rfl

/-- A reduced tangent represented by u lifts to a genuine fine tangent
precisely when its residual admits a tied correction. -/
theorem lifts_iff (h : (i,j) ∈ squares J L) (u : U) :
    (∃ v ∈ L.ker, i.range.mkQ v = i.range.mkQ u) ↔ L u ∈ (j.comp J).range := by
  constructor
  · rintro ⟨v,m,e⟩
    obtain ⟨x,hx⟩ := (Submodule.Quotient.eq i.range).mp e.symm
    refine ⟨x,?_⟩
    change j (J x) = L u
    rw [← show L (i x) = j (J x) from h x, hx,map_sub,LinearMap.mem_ker.mp m,sub_zero]
  rintro ⟨x,hx⟩
  refine ⟨u-i x,LinearMap.mem_ker.mpr ?_,?_⟩
  · rw [map_sub,show L (i x) = j (J x) from h x]
    exact sub_eq_zero.mpr hx.symm
  rw [map_sub,show i.range.mkQ (i x) = 0 from
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩,sub_zero]

/-- For injective row transport, a reduced tangent with residual j y
lifts exactly when the coarse obstruction class of y vanishes. -/
theorem obstruction (h : (i,j) ∈ squares J L) (inj : Function.Injective j)
    {u : U} {y : Y} (e : L u = j y) :
    (∃ v ∈ L.ker, i.range.mkQ v = i.range.mkQ u) ↔ J.range.mkQ y = 0 := by
  rw [lifts_iff h,e]
  change _ ↔ Submodule.Quotient.mk y = (0 : Y ⧸ J.range)
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨x,hx⟩ => ⟨x,inj hx⟩,fun ⟨x,hx⟩ => ⟨x,congrArg j hx⟩⟩

/-- If the fine system solves a tied forcing, every such forcing comes
from a coarse solution exactly when the induced obstruction map is injective. -/
theorem reflects_solvability (h : (i,j) ∈ squares J L) :
    Function.Injective (cokernel (transpose h)) ↔
      ∀ y, j y ∈ L.range → y ∈ J.range := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro k y hy
    exact (Submodule.Quotient.mk_eq_zero _).mp
      (k (J.range.mkQ y) ((Submodule.Quotient.mk_eq_zero L.range).mpr hy))
  intro k z
  obtain ⟨y,rfl⟩ := J.range.mkQ_surjective z
  intro hy
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (k y ((Submodule.Quotient.mk_eq_zero L.range).mp hy))

end Incidence.LinearRepresentation
