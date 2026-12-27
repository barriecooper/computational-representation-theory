module

public import CRT.Algebraic.Deformation.Lifting.CircleEquality

/-!
# Reading the results on actual factors
Use productRisk for semantics and optimalList for the complete equality test
on common circles from dimension three, including the doubly exact case.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Noisy
open Matrix Polynomial
open scoped ComplexConjugate
variable {n : ℕ} {z : Fin n → ℂ} {H L δ : ℝ} {E : (Fin n → ℂ) → Prop}

/-- Testing all permitted products is equivalent to testing the polynomial
class for the same decoder. There are no size restrictions on either factor. -/
theorem productRisk (hn : 2 ≤ n) {F} :
    Risk z H E F L ↔
      ∀ f g : ℂ[X], f.natDegree < n → g.natDegree < n →
        (∀ j, n ≤ j → ‖(f*g).coeff j‖ ≤ H) → ∀ e, E e → ∀ k : Fin n,
        ‖F (fun j => f.eval (z j)*g.eval (z j)+e j) k - (f*g).coeff k.val‖ ≤ L := by
  constructor
  · intro t f g hf hg b e m k
    simpa only [eval_mul] using t (f*g)
      ⟨(factors hn _).mpr ⟨f,g,hf,hg,rfl⟩,b⟩ e m k
  intro t p a e b k
  obtain ⟨f,g,hf,hg,w⟩ := (factors hn p).mp a.1
  subst p
  simpa only [eval_mul] using t f g hf hg a.2 e b k

/-- Every distinct list works when both caps vanish. -/
theorem exactList (hn : 2 ≤ n) (inj : Function.Injective z) (noise : Noise E 0) :
    Possible z 0 E 0 := by
  have p : Possible z 0 (Caps (fun _ => 0)) 0 := by
    apply (nodeBox hn le_rfl (fun _ => le_rfl) inj).mpr
    simp [price,boxCost]
  obtain ⟨F,t⟩ := p
  refine ⟨F,fun p a e b => t p a e ?_⟩
  intro i
  have w := noise.outside e b
  rw [mul_zero] at w
  exact (Finset.single_le_sum (f := fun j => ‖e j‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)).trans w

/-- Complete fixed-radius classification. Repetitions always fail.
For positive noise or tail, equal nth powers are necessary and sufficient. -/
theorem optimalList (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) (hu : r ≤ 1)
    (hp : 0 ≤ H) (hd : 0 ≤ δ) (circle : ∀ j, ‖z j‖ = r) (noise : Noise E δ) :
    Possible z H E (envelope n H δ r) ↔
      Function.Injective z ∧ (Regular z ∨ (H = 0 ∧ δ = 0)) := by
  have h : 2 ≤ n := by omega
  constructor
  · intro f
    refine ⟨distinct h hp (noise.inside 0 (fun _ => by simpa using hd)) f,?_⟩
    by_cases e : 0 < H ∨ 0 < δ
    · exact Or.inl (circleRigid hn hr hu hp hd e circle noise f)
    push Not at e
    exact Or.inr ⟨e.1.antisymm hp,e.2.antisymm hd⟩
  rintro ⟨i,t | ⟨rfl,rfl⟩⟩
  · exact (regularDecision h i t hr hu circle hp hd noise).mpr le_rfl
  simpa [envelope] using exactList h i noise

end Incidence.BilinearTensor.Noisy
