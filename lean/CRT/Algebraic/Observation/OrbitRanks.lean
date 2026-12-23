module

public import CRT.Algebraic.Observation.OrbitSelection

/-!
# Attained ranks at equal scalar cost

Use the kernel equations to compute image dimensions. The two free
targets agree even as labelled representations.
-/

@[expose] public section
noncomputable section
namespace Incidence.Three
open Module Representation Spectrum

private theorem loses_one {V W : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] (T : V →ₗ[ℂ] W)
    (v : V) (hv : v ≠ 0) (h : ∀ x, T x = 0 ↔ ∃ z : ℂ, z • v = x) :
    finrank ℂ T.range + 1 = finrank ℂ V := by
  have e : T.ker = Submodule.span ℂ {v} := by
    ext x
    rw [LinearMap.mem_ker,Submodule.mem_span_singleton,h]
  have r := T.finrank_range_add_finrank_ker
  rw [e,finrank_span_singleton hv] at r
  exact r

/-- Two triples, good orbit, control orbit, each with six scalar probes. -/
theorem ranks :
    finrank ℂ triples.toLinearMap.range = 1 ∧
    finrank ℂ (orbit good).toLinearMap.range = 2 ∧
    finrank ℂ (orbit control).toLinearMap.range = 1 := by
  have x := loses_one triples.toLinearMap (1,0) (by simp) (by
    rintro ⟨a,b⟩
    rw [triples_zero]
    simp [Prod.ext_iff,eq_comm])
  have y := LinearMap.finrank_range_of_inj ((detects good).mpr (by norm_num [values.1,values.2.1]))
  have z := loses_one (orbit control).toLinearMap (0,1) (by simp) (by
    rintro ⟨a,b⟩
    rw [orbit_zero]
    norm_num [values.2.2.1,values.2.2.2,Prod.ext_iff,eq_comm])
  simp only [finrank_prod,finrank_self] at x y z
  omega

/-- One free orbit can measure exactly two enlarged directions. -/
theorem batch_rank {v : Plane} (h : D v ≠ 0) : finrank ℂ (batch v).range = 2 := by
  have r := loses_one (batch v) (-P v,0,1) (by simp) (by
    rintro ⟨a,b,c⟩
    simp [batch_zero,h,Prod.ext_iff]
    constructor
    · rintro ⟨rfl,e⟩
      exact ⟨(eq_neg_of_add_eq_zero_left e).symm,rfl⟩
    · rintro ⟨e,f⟩
      exact ⟨f.symm,by rw [← e]; ring⟩)
  simp only [finrank_prod,finrank_self] at r
  omega

/-- Two triples also attain two on the enlarged slice. -/
theorem six_rank : finrank ℂ six.range = 2 := by
  have r := loses_one six (0,1,0) (by simp) (by
    rintro ⟨a,b,c⟩
    rw [six_zero]
    simp [Prod.ext_iff,eq_comm])
  simp only [finrank_prod,finrank_self] at r
  omega

/-- The constant slot adds a second copy of the trivial character. -/
def enlarged := constant.prod source

private theorem action (g : G) (u : ℂ × ℂ × ℂ) :
    enlarged g u = (u.1,eps g * u.2.1,u.2.2) := rfl

/-- Enlarged observations still respect relabelling. -/
def enlargedOrbit (v : Plane) : IntertwiningMap enlarged regular where
  toLinearMap := batch v
  isIntertwining' g := by
    apply LinearMap.ext
    intro u
    funext j
    have e (f : G → ℂ) : regular g f j = f (g⁻¹*j) := rfl
    rw [LinearMap.comp_apply,LinearMap.comp_apply,action,e,batch_apply,batch_apply,eps_mul,inverse]
    ring

/-- With two triples the second trivial restriction survives. -/
def enlargedTriples : IntertwiningMap enlarged double where
  toLinearMap := six
  isIntertwining' g := by
    apply LinearMap.ext
    intro u
    have e (f : (Fin 3 → ℂ) × (Fin 3 → ℂ)) :
        double g f = ((fun j => f.1 (g⁻¹ j)),fun j => f.2 (g⁻¹ j)) := rfl
    rw [LinearMap.comp_apply,LinearMap.comp_apply,action,e]
    apply Prod.ext <;> funext j <;>
      simp only [six,LinearMap.prod_apply,Function.prod,LinearMap.pi_apply,flat]

/-- Read the larger source directly from its character. -/
theorem enlarged_counts : counts enlarged = (2,1,0) := by
  apply read_counts (trivial_table.add source_table) <;> norm_num

private theorem enlarged_loss {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (θ : Representation ℂ G W) (u v w : ℕ) (e : counts θ = (u,v,w)) :
    deficit (U := fun _ => ℂ) lines enlarged θ = (1-v)+(2-u) := by
  unfold deficit
  rw [Fintype.sum_bool]
  simp only [Copies,lines,finrank_self,one_mul]
  change (counts enlarged).2.1 - (counts θ).2.1 + ((counts enlarged).1 - (counts θ).1) = _
  rw [enlarged_counts,e]

/-- Both six-slot targets force one loss, in different types. -/
theorem enlarged_limits :
    (∀ T : IntertwiningMap enlarged double, 1 ≤ finrank ℂ T.toLinearMap.ker) ∧
    (∀ T : IntertwiningMap enlarged regular, 1 ≤ finrank ℂ T.toLinearMap.ker) := by
  constructor
  · intro T
    have h := bound (U := fun _ => ℂ) lines enlarged double T separate
    rw [enlarged_loss double _ _ _ capacities.1] at h
    exact h
  · intro T
    have h := bound (U := fun _ => ℂ) lines enlarged regular T separate
    rw [enlarged_loss regular _ _ _ capacities.2.1] at h
    exact h

end Incidence.Three
