module

public import CRT.Algebraic.Observation.BatchGreedy
public import CRT.Algebraic.Observation.OrbitCertificate

/-!
# Purchasing repeated-coordinate orbits

A triple is one scalar row on the multiplicity space, measured on both
simple coordinates. Thus unit-rank selection applies to complete
triples without selling the individual point readings.
-/

@[expose] public section
noncomputable section
namespace Incidence.Three.Design
open Module Batches

/-- One orbit as a batch in the general subset rank API. -/
def offer {I : Type} (v : I → Plane) := orbitMap action (fun i => probe (v i))

/-- No change of observations in passing to labelled subsets. -/
theorem read_offer {I : Type} (v : I → Plane) (s : Finset I) :
    read (offer v) s = observe (fun i : s => v i.val) := rfl

/-- Multiplicity coordinates in feature order. -/
abbrev RowInput := ℂ × ℂ × ℂ

/-- A scalar row including the scale factor, so the origin is a loop. -/
def scalar (x : ℂ) : RowInput →ₗ[ℂ] ℂ where
  toFun u := x*(u.1-x*u.2.1+6*x^2*u.2.2)
  map_add' u w := by simp; ring
  map_smul' a u := by simp; ring

variable {I : Type} (x : I → ℂ)

/-- The triple subfamily satisfies the unit-rank hypothesis. -/
theorem unit : UnitGain (fun i => scalar (x i)) := by
  intro i
  have a := (read (fun j => scalar (x j)) {i}).range.finrank_le
  simpa [rank,finrank_pi_fintype] using a

/-- The same scalar test acts independently on each simple coordinate. -/
theorem scalar_test (s : Finset I) (u : Coeff) :
    observe (fun i : s => ![x i.val,x i.val]) u = 0 ↔
    ∀ m, (u.1 m,u.2.1 m,u.2.2 m) ∈ (read (fun i => scalar (x i)) s).ker := by
  rw [vanish]
  simp only [triple,silent]
  exact ⟨fun h m i a => h ⟨i,a⟩ m,fun h i m => h m _ i.property⟩

/-- Actual scalar rank is twice the rank used for price comparisons. -/
theorem triple_units (s : Finset I) :
    rank (offer (fun i => ![x i,x i])) s = 2 * rank (fun i => scalar (x i)) s := by
  let T := observe (fun i : s => ![x i.val,x i.val])
  let L := read (fun i => scalar (x i)) s
  let p : T.ker →ₗ[ℂ] (Fin 2 → L.ker) :=
    { toFun := fun u m => ⟨(u.val.1 m,u.val.2.1 m,u.val.2.2 m),
        (scalar_test x s u.val).mp u.property m⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h : Function.Bijective p := by
    constructor
    · intro u w e
      have a (m : Fin 2) : (u.val.1 m,u.val.2.1 m,u.val.2.2 m) =
          (w.val.1 m,w.val.2.1 m,w.val.2.2 m) :=
        congrArg (fun z : L.ker => z.val) (congrFun e m)
      simp only [Prod.mk.injEq] at a
      exact Subtype.ext (Prod.ext (funext fun m => (a m).1)
        (Prod.ext (funext fun m => (a m).2.1) (funext fun m => (a m).2.2)))
    intro y
    let u : Coeff := (fun m => (y m).val.1,fun m => (y m).val.2.1,fun m => (y m).val.2.2)
    exact ⟨⟨u,(scalar_test x s u).mpr fun m => (y m).property⟩,rfl⟩
  have a := T.finrank_range_add_finrank_ker
  rw [(LinearEquiv.ofBijective p h).finrank_eq,dims.2] at a
  simp [finrank_pi_fintype] at a
  have b := L.finrank_range_add_finrank_ker
  have d : finrank ℂ RowInput = 3 := by simp [RowInput,finrank_prod]
  rw [d] at b
  unfold rank
  rw [read_offer]
  change finrank ℂ T.range = 2 * finrank ℂ L.range
  omega

end Incidence.Three.Design
