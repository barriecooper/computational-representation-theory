module

public import CRT.Algebraic.Deformation.SharedCorrection

/-!
# Changing from generators to the whole represented algebra

`restriction` compares joint cokernels. On section errors it reflects
vanishing. The shear example distinguishes solving the generators
separately from solving every algebra element separately.
-/

@[expose] public section
noncomputable section
namespace Incidence.Extension
open LinearMap
namespace Sequence
variable {K I N E Q : Type} [Field K] [AddCommGroup N] [Module K N]
  [AddCommGroup E] [Module K E] [AddCommGroup Q] [Module K Q]
  (S : Sequence K I N E Q)

/-- Reindex by actual algebra elements. Exactness determines their
actions on the included kernel. -/
def enlarged : Sequence K S.algebra N E Q where
  inc := S.inc
  π := S.π
  mono := S.mono
  onto := S.onto
  exactness := S.exactness
  lower x := S.restrict x.val
  act x := x.val
  left x n := (S.restrict_eq _ x.property n).symm
  right x := S.projects _ x.property

/-- The local hypothesis after enlargement is precisely Separate. -/
theorem enlarged_local : S.enlarged.Local ↔ Separate S.π S.act :=
  ⟨fun h b hb => h ⟨b,hb⟩,fun h b => h _ b.property⟩

/-- Evaluate a family at the original generators, including any repetitions. -/
def sample : (S.algebra → Q →ₗ[K] N) →ₗ[K] (I → Q →ₗ[K] N) :=
  LinearMap.pi fun i => LinearMap.proj ⟨S.act i,Algebra.subset_adjoin ⟨i,rfl⟩⟩

/-- Sampling preserves the single shared correction. -/
theorem sample_boundary (x : Q →ₗ[K] N) :
    S.sample (S.enlarged.boundary x) = S.boundary x := by
  ext i q
  let a : S.algebra := ⟨S.act i,Algebra.subset_adjoin ⟨i,rfl⟩⟩
  have e : S.restrict a.val (x q) = S.lower i (x q) := by
    apply S.mono
    rw [S.restrict_eq _ a.property,← S.left]
  change S.restrict a.val (x q) - x ((S.act i).2 q) = S.lower i (x q) - _
  rw [e]; rfl

/-- Restriction on ambient cokernels need not be injective on arbitrary data. -/
def restriction :
    ((S.algebra → Q →ₗ[K] N) ⧸ S.enlarged.boundary.range) →ₗ[K]
      ((I → Q →ₗ[K] N) ⧸ S.boundary.range) :=
  S.enlarged.boundary.range.mapQ S.boundary.range S.sample (by
    rintro _ ⟨x,rfl⟩
    exact ⟨x,(S.sample_boundary x).symm⟩)

/-- Restriction sends the realised class to the original obstruction. -/
theorem restriction_error : S.restriction S.enlarged.obstruction = S.obstruction := by
  rw [← S.enlarged.independent (s := S.lift) S.lift_eq]
  apply S.independent S.lift_eq

/-- Generation reflects vanishing for actual extension classes. -/
theorem reflected : S.restriction S.enlarged.obstruction = 0 ↔ S.enlarged.obstruction = 0 := by
  rw [restriction_error,S.vanishes,S.enlarged.vanishes,S.all_common]
  constructor
  · rintro ⟨s,r,h⟩
    exact ⟨s,r,fun x => h _ x.property⟩
  · rintro ⟨s,r,h⟩
    exact ⟨s,r,fun x hx => h ⟨x,hx⟩⟩

end Sequence

namespace Shear
variable (K : Type) [Field K]

/-- The first generator sends (x,t) to (x,0), the second to (t−x,0).
Both quotient actions are zero. -/
def action : Bool → Pair K (K × K) K
  | false => ((fst K K K).prod 0,0)
  | true => (((snd K K K) - fst K K K).prod 0,0)

/-- The exact sequence projects onto the second coordinate. -/
def model : Sequence K Bool K (K × K) K where
  inc := inl K K K
  π := snd K K K
  mono := fun _ _ h => congrArg Prod.fst h
  onto t := ⟨(0,t),rfl⟩
  exactness := by
    ext ⟨x,y⟩
    constructor
    · intro h
      change y = 0 at h
      exact ⟨x,by subst y; rfl⟩
    · rintro ⟨a,h⟩
      exact (congrArg Prod.snd h).symm
  lower i := if i then -LinearMap.id else LinearMap.id
  act := action K
  left i n := by cases i <;> simp [action]
  right i x := by cases i <;> rfl

/-- A shear conjugates the second generator to diag(−1,0). -/
def chart : (K × K) ≃ₗ[K] (K × K) where
  toFun p := (p.1+p.2,p.2)
  invFun p := (p.1-p.2,p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by ext <;> simp; abel
  map_smul' c p := by simp [mul_add]

/-- The first generator is already diagonal. This gives the second eigenbasis. -/
theorem diagonal (x t : K) :
    (action K false).1 (x,t) = (x,0) ∧
    (action K true).1 (chart K (x,t)) = chart K (-x,0) := by
  simp [chart,action]

/-- Each generator has an invariant right inverse. -/
theorem individually : (model K).Local := by
  rintro (_|_)
  · exact ⟨inr K K K,fun _ => rfl,fun _ => rfl⟩
  · refine ⟨LinearMap.id.prod LinearMap.id,fun _ => rfl,fun q => ?_⟩
    change (q-q,(0 : K)) = (0,0)
    rw [sub_self]

/-- The sum is a nonzero square-zero shear. -/
theorem sum_action (x t : K) :
    (action K false + action K true).1 (x,t) = (t,0) := by
  change (x + (t-x),(0 : K)+0) = _
  simp

/-- The algebra contains the sum, for which no right inverse intertwines. -/
theorem fails : ¬ Separate (model K).π (model K).act := by
  intro h
  have m (i : Bool) : action K i ∈ (model K).algebra := Algebra.subset_adjoin ⟨i,rfl⟩
  obtain ⟨s,r,c⟩ := h _ ((model K).algebra.add_mem (m false) (m true))
  have e := c 1
  change (action K false + action K true).1 ((s 1).1,(s 1).2) = s (0+0) at e
  rw [sum_action,zero_add,map_zero] at e
  exact one_ne_zero ((r 1).symm.trans (congrArg Prod.fst e))

/-- On arbitrary families restriction forgets the value at the identity.
Every actual coboundary has zero there. -/
theorem loses_data : ¬ Function.Injective (model K).restriction := by
  classical
  let S := model K
  let d : S.algebra → K →ₗ[K] K := fun b => if b.val.2 = 0 then 0 else LinearMap.id
  have hz : S.sample d = 0 := by
    funext i
    change (if (action K i).2 = 0 then (0 : K →ₗ[K] K) else LinearMap.id) = 0
    cases i <;> simp [action]
  intro inj
  have e : S.enlarged.boundary.range.mkQ d = 0 := by
    apply inj
    rw [map_zero]
    change S.boundary.range.mkQ (S.sample d) = 0
    rw [hz,map_zero]
  obtain ⟨x,hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp e
  have h := congrFun hx 1
  have one : S.restrict 1 = LinearMap.id := by
    apply LinearMap.ext
    intro t
    apply S.mono
    rw [S.restrict_eq _ S.algebra.one_mem]
    rfl
  have idne : (1 : Module.End K K) ≠ 0 := fun eq => one_ne_zero (congrArg (fun f : Module.End K K => f 1) eq)
  change (S.restrict 1).comp x - x.comp (1 : Module.End K K) =
    (if (1 : Module.End K K) = 0 then 0 else LinearMap.id) at h
  rw [one,ite_eq_right idne] at h
  have k := LinearMap.congr_fun h 1
  change x 1 - x 1 = 1 at k
  exact zero_ne_one ((sub_self _).symm.trans k)

end Shear
end Incidence.Extension
