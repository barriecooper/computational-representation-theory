module

public import CRT.Algebraic.Observation.ObserverPath
public import CRT.Algebraic.Observation.ObserverChange

/-!
# Filtered changes of observer

`normalPrice` fixes the derivative of a pointed observer and requests
only quotient coordinates of its second output. It reduces this jet
problem to exact simultaneous computation on straight lines.
-/

@[expose] public section
noncomputable section
namespace Incidence.Radial
open MvPolynomial MELMultivariateArithmetic MELMultivariateFiltration
  ProjectiveProductPrograms ProductWitnessTangent Transcript
variable {I : Type} {m n l k : ℕ}

private def coord (A : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) (i : Fin m) :=
  (LinearMap.proj i).comp A

/-- A change of readout coordinates is free even for exact computation. -/
theorem post {v : I → Fin n → ℂ} {f : Fin m → I → ℂ} (h : Buys v f k)
    (P : (Fin m → ℂ) →ₗ[ℂ] (Fin l → ℂ)) :
    Buys v (fun i j => P (fun a => f a j) i) k := by
  have z : Computes (fun x : Fin m → ℂ => x) P 0 := by
    refine ⟨Program.empty,fun i => polynomialOfLinear (coord P i),?_,?_⟩
    · intro i
      unfold polynomialOfLinear
      apply Submodule.sum_mem
      intro a _
      rw [← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (Program.input_mem _ a)
    · intro x i
      rw [eval_polynomialOfLinear]
      rfl
  have free : Computes (fun p : I × ℂ => fun a => p.2^2 * f a p.1)
      (fun p i => p.2^2 * P (fun a => f a p.1) i) 0 := by
    obtain ⟨p,F,hF,e⟩ := z
    refine ⟨p,F,hF,fun x i => ?_⟩
    have a := e (x.2^2 • (fun j => f j x.1)) i
    rw [map_smul] at a
    exact a
  exact transport h free

/-- A pointed polynomial program with prescribed first derivative, tested
through degree two on the given paths after a linear output quotient. -/
def Changes (v w : I → Fin n → ℂ) (A : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (P : (Fin m → ℂ) →ₗ[ℂ] (Fin l → ℂ)) (target : I → Fin m → ℂ) (k : ℕ) :=
  ∃ p : TupleProgram n k (Fin m), (∀ i, eval 0 (p.output i) = 0) ∧
    (∀ x i, (along x 0 (p.output i)).coeff 1 = A x i) ∧
    ∀ j, P (fun i => (along (v j) (w j) (p.output i)).coeff 2) = P (target j)

private theorem combine {v : I → Fin n → ℂ} {f : Fin m → I → ℂ}
    (h : Buys v f k) (A : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) :
    ∃ p : TupleProgram n k (Fin m), (∀ i, eval 0 (p.output i) = 0) ∧
      (∀ x i, (along x 0 (p.output i)).coeff 1 = A x i) ∧
      ∀ j y i, (along (v j) y (p.output i)).coeff 2 = f i j + A y i := by
  obtain ⟨F,hF,e,b⟩ := (realize v f).mp h
  let L := fun i => polynomialOfLinear (coord A i)
  have hl (i) : (L i).IsHomogeneous 1 := polynomialOfLinear_homogeneous _
  let G := fun i => L i + F i
  have a (i) : homogeneousComponent 1 (G i) = L i := by
    unfold G
    rw [map_add,homogeneousComponent_eq_self (hl i),
      homogeneousComponent_of_mem (show F i ∈ homogeneousSubmodule _ ℂ 2 from hF i)]
    simp
  have q (i) : homogeneousComponent 2 (G i) = F i := by
    unfold G
    rw [map_add,homogeneousComponent_eq_self (hF i),
      homogeneousComponent_of_mem (show L i ∈ homogeneousSubmodule _ ℂ 1 from hl i)]
    simp
  have d (i) : (G i).totalDegree ≤ 2 :=
    (totalDegree_add _ _).trans (max_le ((hl i).totalDegree_le.trans (by decide))
      (hF i).totalDegree_le)
  obtain ⟨p,hp⟩ := (quadratic_tuple_iff_shared_budget G (t := k) d).mpr (by
    simp only [q]; exact b)
  refine ⟨p,?_,?_,?_⟩
  · intro i
    have z := (hF i).eval_smul (0:ℂ) (0 : Fin n → ℂ)
    simp only [zero_smul,zero_pow (by decide : 2 ≠ 0),zero_mul] at z
    rw [hp]
    exact (map_add _ _ _).trans (by rw [eval_linear_zero (hl i),z,add_zero])
  · intro x i
    rw [hp,first,a]
    exact eval_polynomialOfLinear (coord A i) x
  · intro j y i
    rw [hp,second,a,q,e,eval_polynomialOfLinear]
    rfl

/-- Exact transfer across the filtration. Neither injectivity of the
incoming velocities nor an inverse for the quotient is assumed.
Unobserved normal coordinates can be lifted by one free linear map. -/
theorem normalPrice (v w : I → Fin n → ℂ)
    (A : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (P : (Fin m → ℂ) →ₗ[ℂ] (Fin l → ℂ)) (target : I → Fin m → ℂ) :
    Changes v w A P target k ↔ Buys v (fun i j => P (target j - A (w j)) i) k := by
  constructor
  · rintro ⟨p,_,a,b⟩
    let F := fun i => homogeneousComponent 2 (p.output i)
    let f := fun i j => eval (v j) (F i)
    have h : Buys v f k := by
      obtain ⟨u,hu⟩ := quadratic_projection_attainable p
      have hf (i) : (F i).IsHomogeneous 2 := homogeneousComponent_isHomogeneous _ _
      have t := (quadratic_tuple_iff_shared_budget F (t := k)
        (fun i => (hf i).totalDegree_le)).mp ⟨u,hu⟩
      exact (realize v f).mpr ⟨F,hf,fun _ _ => rfl,by
        simpa only [homogeneousComponent_eq_self (hf _)] using t⟩
    have e (j) : P (fun i => f i j) = P (target j - A (w j)) := by
      have r := b j
      simp only [first] at a
      simp only [second,a] at r
      change P ((fun i => f i j) + A (w j)) = _ at r
      rw [map_add] at r
      rw [map_sub,← r,add_sub_cancel_right]
    simpa only [e] using post h P
  · intro h
    obtain ⟨R,sec⟩ := Jet.sectionOnImage P
    obtain ⟨p,z,a,b⟩ := combine (post h R) A
    refine ⟨p,z,a,fun j => ?_⟩
    simp only [b]
    change P (R (P (target j - A (w j))) + A (w j)) = _
    rw [map_add,sec,map_sub,sub_add_cancel]

end Incidence.Radial
