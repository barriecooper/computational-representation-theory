module

public import CRT.Algebraic.Observation.Transcript
public import CRT.Algebraic.Geometry.WeightedChartLiftCost
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Price of a supplied power wire

`separation` compares the least shared product counts on two promised
images. `shearPrice` charges the global recoding itself. The restriction
argument works for every affine readout of every program on the promise.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms MvPolynomial

/-- Two scalar wires, the second padded with zero. -/
def flat (x : ℂ) : Fin 2 → ℂ := ![x,0]

/-- The target has one output and exponent two to the m. -/
def power (m : ℕ) (x : ℂ) : Fin 1 → ℂ := fun _ => x^(2^m)

/-- Supplying the target as the second wire. -/
def graph (m : ℕ) (x : ℂ) : Fin 2 → ℂ := ![x,x^(2^m)]

/-- Triangular addition or subtraction, with a free scalar coefficient. -/
def shear (m : ℕ) (c : ℂ) (z : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![z 0,z 1 + c*z 0^(2^m)]

/-- Inversion is global, including away from both promises. -/
theorem undo (m : ℕ) (c : ℂ) (z : Fin 2 → ℂ) :
    shear m (-c) (shear m c z) = z := by
  funext i
  fin_cases i <;> simp [shear]

/-- Restricting the states preserves the same shared program. -/
theorem restrictStates {S T : Type} {n r k : ℕ} {o : S → Fin n → ℂ} {f : S → Fin r → ℂ}
    (h : Computes o f k) (g : T → S) : Computes (o ∘ g) (f ∘ g) k := by
  obtain ⟨p,F,hF,e⟩ := h
  exact ⟨p,F,hF,fun x => e (g x)⟩

/-- A free padding step converts correctness on the promised line to
a polynomial identity on the full plane, without charging for fan-out. -/
theorem flatLower {m k : ℕ} (h : Computes flat (power m) k) : m ≤ k := by
  let x (z : Fin 2 → ℂ) := z 0
  have pad : Computes (fun z : Fin 2 → ℂ => z) (flat ∘ x) 0 := by
    refine ⟨Program.empty,![X 0,0],?_,?_⟩
    · intro i
      fin_cases i
      · exact Program.empty.input_mem 0
      · exact Submodule.zero_mem _
    · intro z i
      fin_cases i <;> simp [flat,x]
  obtain ⟨p,F,hF,e⟩ := transport pad (restrictStates h x)
  obtain ⟨f,hf⟩ := (p.mem_span_iff _).mp (hF 0)
  have poly : p.output f = X 0 ^ (2^m) := by
    rw [hf]
    apply MvPolynomial.funext
    intro z
    simpa [power,x] using e z 0
  have d := p.output_degree_le f
  rw [poly,totalDegree_X_pow,zero_add] at d
  exact (pow_le_pow_iff_right₀ (show (1 : ℕ) < 2 by decide)).mp d

/-- The promised-image product gap is unbounded. The charged side
includes all shared affine-product programs, not just monomial chains. -/
theorem separation (m : ℕ) :
    IsLeast {k | Computes flat (power m) k} m ∧
    IsLeast {k | Computes (graph m) (power m) k} 0 := by
  obtain ⟨p,h⟩ := WeightedChart.repeated_square_coordinate m
  refine ⟨⟨⟨p,fun _ => X 0 ^ (2^m),fun _ => h,?_⟩,fun _ h => flatLower h⟩,
    ⟨⟨Program.empty,fun _ => X 1,fun _ => Program.empty.input_mem 1,?_⟩,
      fun _ _ => Nat.zero_le _⟩⟩
  · intro x i
    simp [flat,power]
  · intro x i
    simp [graph,power]

/-- Both shear directions cost exactly m products when the coefficient
is nonzero. The second output alone on the line already forces the bill. -/
theorem shearPrice (m : ℕ) (c : ℂ) (hc : c ≠ 0) :
    IsLeast {k | Computes (fun z => z) (shear m c) k} m := by
  constructor
  · obtain ⟨p,h⟩ := WeightedChart.repeated_square_coordinate m
    refine ⟨p,![X 0,X 1 + c • X 0 ^ (2^m)],?_,?_⟩
    · intro i
      fin_cases i
      · exact p.input_mem 0
      · exact p.span.add_mem (p.input_mem 1) (p.span.smul_mem c h)
    · intro z i
      fin_cases i <;> simp [shear,smul_eq_C_mul]
  · intro k h
    obtain ⟨p,F,hF,e⟩ := restrictStates h flat
    apply flatLower
    refine ⟨p,fun _ => c⁻¹ • F 1,fun _ => p.span.smul_mem _ (hF 1),?_⟩
    intro x i
    rw [smul_eq_C_mul,map_mul,eval_C]
    have a : eval (flat x) (F 1) = c*x^(2^m) := by simpa [shear,flat] using e x 1
    rw [a,inv_mul_cancel_left₀ hc]
    rfl

/-- When the graph must be produced, projection does not save any
products. Conversely erasing the graph wire on the promise is free. -/
theorem supplyPrice (m : ℕ) :
    IsLeast {k | Computes flat (graph m) k} m ∧ Computes (graph m) flat 0 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · have h := restrictStates (shearPrice m 1 one_ne_zero).1 flat
    have eq : shear m 1 ∘ flat = graph m := by
      funext x i
      fin_cases i <;> simp [flat,graph,shear]
    rw [eq] at h
    exact h
  · intro k h
    have lower := flatLower (transport h (separation m).2.1)
    simpa using lower
  · refine ⟨Program.empty,![X 0,0],?_,?_⟩
    · intro i
      fin_cases i
      · exact Program.empty.input_mem 0
      · exact Submodule.zero_mem _
    · intro x i
      fin_cases i <;> simp [flat,graph]

end Incidence.Transcript
