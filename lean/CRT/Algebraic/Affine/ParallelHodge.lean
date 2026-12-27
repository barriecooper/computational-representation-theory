module

public import CRT.Algebraic.Affine.RestrictedMatching

public import CRT.Algebraic.Affine.WeightedEuclidean
public import CRT.Algebraic.Deformation.Lifting.OverlapHodge

/-!
# Two parallel edges in unit metric
Compare harmonic projection with the shared restricted matching class.
-/

@[expose] public section

namespace Incidence.AffineGraph.ParallelHodge

open Linearized

noncomputable section

/-- Two distinct overlap occurrences with the same oriented endpoints. -/
def parallelGraph : Graph Bool Bool := Incidence.AffineGraph.parallelGraph

/-- Euclidean coordinates indexed by the two edges. -/
abbrev Coordinates := EuclideanSpace ℝ Bool

/-- Identify unit weighted coordinates with Euclidean coordinates. -/
def unitCoordinates : (Bool → ℝ) ≃ₗ[ℝ] Coordinates :=
  weightedCoordinates (fun _ => 1) (fun _ => zero_lt_one)

/-- Evaluate the unit coordinate change. -/
theorem unitCoordinates_apply (e : Bool → ℝ) (i : Bool) : unitCoordinates e i = e i := by
  change Real.sqrt 1 * e i = e i
  simp

/-- Incidence complex in the unit metric. -/
def metricComplex : OverlapComplex ℝ Coordinates Coordinates Coordinates :=
  ⟨parallelGraph.euclideanDelta (fun _ => 1) (fun _ => zero_lt_one)
    (fun _ => 1) (fun _ => zero_lt_one), 0, LinearMap.zero_comp _⟩

/-- Transport the incidence complex to metric coordinates. -/
def coordinatesHom : OverlapComplex.Hom (parallelGraph.incidence (R := ℝ)) metricComplex where
  f₀ := unitCoordinates.toLinearMap
  f₁ := unitCoordinates.toLinearMap
  f₂ := unitCoordinates.toLinearMap
  map₀ := by
    apply LinearMap.ext
    intro x
    change unitCoordinates (parallelGraph.deltaOver (unitCoordinates.symm (unitCoordinates x))) =
      unitCoordinates (parallelGraph.deltaOver x)
    rw [LinearEquiv.symm_apply_apply]
  map₁ := by
    apply LinearMap.ext
    intro x
    change (0 : Coordinates) = unitCoordinates 0
    exact (map_zero _).symm

/-- The antisymmetric component of two marks. -/
def anti (e : Bool → ℝ) : Bool → ℝ :=
  fun b => if b then (e true-e false)/2 else (e false-e true)/2

/-- Regard a mark vector as a cocycle. -/
def cocycle (e : Bool → ℝ) : metricComplex.Z1 :=
  ⟨unitCoordinates e, LinearMap.mem_ker.mpr rfl⟩

/-- The antisymmetric part is harmonic. -/
theorem anti_harmonic (e : Bool → ℝ) : cocycle (anti e) ∈ metricComplex.Harmonic := by
  rw [OverlapComplex.mem_harmonic]
  change LinearMap.adjoint
    (parallelGraph.euclideanDelta (fun _ => 1) (fun _ => zero_lt_one) (fun _ => 1)
      (fun _ => zero_lt_one)) (unitCoordinates (anti e)) = 0
  unfold unitCoordinates
  rw [show _ = weightedCoordinates (fun _ => 1) (fun _ => zero_lt_one) (parallelGraph.incidenceAdjoint (fun _ => 1) (fun _ => 1)
      (anti e)) from parallelGraph.euclidean_adjoint (fun _ => 1) (fun _ => zero_lt_one)
      (fun _ => 1) (fun _ => zero_lt_one) (anti e), LinearEquiv.map_eq_zero_iff]
  funext b
  cases b <;>
    simp [Graph.incidenceAdjoint, parallelGraph, Incidence.AffineGraph.parallelGraph, anti] <;> ring

/-- Read the parallel connecting class by harmonic projection. -/
theorem parallel_hodge_class (e : Bool → ℝ) :
    (metricComplex.harmonicEquiv ((LinearMap.range metricComplex.boundary).mkQ (cocycle e))).val =
      cocycle (anti e) := by
  let h : metricComplex.Harmonic := ⟨cocycle (anti e),anti_harmonic e⟩
  suffices he : metricComplex.harmonicEquiv ((LinearMap.range metricComplex.boundary).mkQ (cocycle e)) = h by
    exact congrArg Subtype.val he
  apply metricComplex.harmonicEquiv.symm.injective
  rw [LinearEquiv.symm_apply_apply, metricComplex.harmonicEquiv_symm]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  let p : Bool → ℝ := fun b => if b then (e false+e true)/2 else 0
  refine ⟨unitCoordinates p, Subtype.ext ?_⟩
  change unitCoordinates (parallelGraph.deltaOver (unitCoordinates.symm (unitCoordinates p))) =
    unitCoordinates e - unitCoordinates (anti e)
  rw [LinearEquiv.symm_apply_apply, ← map_sub]
  apply congrArg unitCoordinates
  funext b
  cases b <;> simp [parallelGraph, Incidence.AffineGraph.parallelGraph, p, Graph.deltaOver, anti] <;> ring

/-- The same antisymmetric cochain represents the actual marked connecting class. -/
theorem connecting_parallel_harmonic (e : Bool → ℝ) (u : Bool → ℝ) :
    (metricComplex.harmonicEquiv (coordinatesHom.h1 (parallelGraph.classEquiv
      (parallelGraph.restricted.connecting
        (parallelGraph.restricted.localTargets.rangeRestrict (parallelGraph.lift (u,e))))))).val =
      cocycle (anti e) := by
  rw [parallelGraph.connecting_mark, OverlapComplex.Hom.h1_mk]
  exact parallel_hodge_class e

/-- Copying the first mark into both distinct occurrences fixes all
boundaries and removes the contrast class. -/
def copyMark : OverlapComplex.Hom (parallelGraph.incidence (R := ℝ)) (parallelGraph.incidence (R := ℝ)) where
  f₀ := LinearMap.id
  f₁ := LinearMap.pi (fun _ : Bool => LinearMap.proj false)
  f₂ := LinearMap.id
  map₀ := by
    apply LinearMap.ext
    intro x
    rfl
  map₁ := by simp [Graph.incidence]

/-- Copying one mark to both edges annihilates the class. -/
theorem copyMark_kills_class (z : (parallelGraph.incidence (R := ℝ)).H1) :
    copyMark.h1 z = 0 := by
  induction z using Submodule.Quotient.induction_on with
  | _ z =>
    change copyMark.h1 ((LinearMap.range (parallelGraph.incidence (R := ℝ)).boundary).mkQ z) = 0
    rw [OverlapComplex.Hom.h1_mk]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    let u : Bool → ℝ := fun b => if b then z.val false else 0
    refine ⟨u,Subtype.ext ?_⟩
    funext b
    exact sub_zero _

/-- Unequal marks produce a nonzero obstruction. -/
theorem distinct_marks_nonzero (e : Bool → ℝ) (he : e false ≠ e true) :
    coordinatesHom.h1 ((LinearMap.range (parallelGraph.incidence (R := ℝ)).boundary).mkQ
      ⟨e,LinearMap.mem_ker.mpr rfl⟩) ≠ 0 := by
  intro h
  rw [OverlapComplex.Hom.h1_mk] at h
  change (LinearMap.range metricComplex.boundary).mkQ (cocycle e) = 0 at h
  have hh := parallel_hodge_class e
  rw [h, map_zero] at hh
  have hv := congrArg (fun z : metricComplex.Z1 => z.val false) hh
  have hz : (0 : ℝ) = (e false-e true)/2 := by
    change (0 : ℝ) = unitCoordinates (anti e) false at hv
    rw [unitCoordinates_apply] at hv
    exact hv
  exact he (by linarith)


end

end Incidence.AffineGraph.ParallelHodge
