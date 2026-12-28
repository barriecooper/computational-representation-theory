module

public import CRT.Algebraic.Observation.FilteredChange
public import CRT.Algebraic.Observation.TraceSpace

/-!
# Composition with a shared budget

Two observers can be chained when the first supplies everything the
second requires. A discarded intermediate coordinate cannot silently
be treated as available to the decoder.
-/

@[expose] public section
noncomputable section
namespace Incidence.Radial
open MvPolynomial MELMultivariateArithmetic MELMultivariateFiltration
  ProjectiveProductPrograms ProductWitnessTangent Transcript Jet
variable {I J : Type} {m n l k b r : ℕ}

/-- Restrict or repeat any directions without buying new products. -/
theorem restrict {v : I → Fin n → ℂ} {f : Fin m → I → ℂ}
    (h : Buys v f k) (g : J → I) :
    Buys (v ∘ g) (fun a => f a ∘ g) k := by
  obtain ⟨p,F,hF,e⟩ := h
  exact ⟨p,F,hF,fun x i => e (g x.1,x.2) i⟩

/-- Replay the second bank on linear combinations of the original
inputs. Every product in both banks remains available for the sum. -/
theorem accumulate {v : I → Fin n → ℂ} {f g : Fin l → I → ℂ}
    (L : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (h : Buys v f k) (d : Buys (L ∘ v) g b) :
    Buys v (fun i j => f i j + g i j) (k+b) := by
  obtain ⟨p,F,hF,e⟩ := h
  obtain ⟨q,G,hG,a⟩ := d
  let T : Fin m → Polynomials n := fun i => polynomialOfLinear ((LinearMap.proj i).comp L)
  have slots (i) : aeval T (X i : Polynomials m) ∈ p.span := by
    rw [aeval_X]
    unfold T polynomialOfLinear
    apply Submodule.sum_mem
    intro j _
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (p.input_mem j)
  obtain ⟨u,s,t⟩ := replay_substitution p (aeval T) slots q
  refine ⟨u,fun i => F i + aeval T (G i),fun i =>
    u.span.add_mem (s (hF i)) (t _ (hG i)),?_⟩
  rintro ⟨j,x⟩ i
  have eq : (fun i => eval (x • v j) (T i)) = x • L (v j) := by
    funext i
    unfold T
    rw [eval_polynomialOfLinear,LinearMap.comp_apply,map_smul]
    rfl
  simp only [map_add,eval_substitution,eq,mul_add]
  exact congrArg₂ (· + ·) (e (j,x) i) (a (j,x) i)

/-- Filtered form of the jet chain rule for exact quadratic corrections. -/
theorem chain (v : I → Fin n → ℂ)
    (L : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (Q : Coeff (Fin n → ℂ) (Fin m → ℂ))
    (A : (Fin m → ℂ) →ₗ[ℂ] (Fin l → ℂ))
    (B : Coeff (Fin m → ℂ) (Fin l → ℂ))
    (h : Buys v (fun i j => Q (v j) (v j) i) k)
    (d : Buys (L ∘ v) (fun i j => B (L (v j)) (L (v j)) i) b) :
    Buys v (fun i j => change L Q A B (v j) (v j) i) (k+b) :=
  accumulate L (post h A) d

/-- A complete intermediate jet is sufficient for composing changes,
even if only quotient coordinates of the final output are measured. -/
theorem compose {v w : I → Fin n → ℂ} {y : I → Fin m → ℂ} {z : I → Fin l → ℂ}
    {L : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)}
    {A : (Fin m → ℂ) →ₗ[ℂ] (Fin l → ℂ)}
    {P : (Fin l → ℂ) →ₗ[ℂ] (Fin r → ℂ)}
    (h : Changes v w L LinearMap.id y k) (d : Changes (L ∘ v) y A P z b) :
    Changes v w (A.comp L) P z (k+b) := by
  rw [normalPrice] at h d ⊢
  have t := accumulate L (post h (P.comp A)) d
  have e (j) : P (z j - A (L (w j))) =
      P (A (y j - L (w j))) + P (z j - A (y j)) := by
    simp only [map_sub]
    abel
  simp only [LinearMap.comp_apply,e]
  exact t

/-- In an interpolating coordinate frame, incoming second coefficients
and any normal quotient enter a single residual matrix. -/
theorem axisChange (w : Fin n → Fin n → ℂ)
    (A : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (P : (Fin m → ℂ) →ₗ[ℂ] (Fin l → ℂ)) (target : Fin n → Fin m → ℂ) :
    Changes (fun i => Pi.single i 1) w A P target k ↔
      (Matrix.of (fun i j => P (target j - A (w j)) i)).rank ≤ k := by
  rw [normalPrice]
  exact axes _

end Incidence.Radial
