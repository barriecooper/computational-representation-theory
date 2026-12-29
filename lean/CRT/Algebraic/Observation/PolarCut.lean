module

public import CRT.Algebraic.Observation.MonitorPairs
public import CRT.Algebraic.Observation.QuietTransfer

/-!
# Three tests at a polar cutoff

`Plane` only asks for a selected family. `Contract` also tests every
small response. Use `Near.shift` to pass from observed to physical gains.
The metrics are Euclidean even though the matrices act on plain functions.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure.Monitor
open Matrix Module
variable {n l k : ℕ} {τ ε δ : ℝ}

/-- Euclidean gain on raw wire vectors, distinct from the function sup norm. -/
def amp {ι : Type} [Fintype ι] (x : ι → ℂ) := ‖WithLp.toLp 2 x‖

/-- Entrywise sum of squares for a column. -/
theorem amp_sq {ι : Type} [Fintype ι] (x : ι → ℂ) :
    amp x ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  exact EuclideanSpace.norm_sq_eq (WithLp.toLp 2 x)

/-- Euclidean length on both ports together. -/
def size (x y : Fin n → ℂ) := amp (Sum.elim x y)

/-- Pythagoras on two ports. -/
theorem size_sq (x y : Fin n → ℂ) : size x y ^ 2 = energy x + energy y := by
  simp [size,amp_sq,Fintype.sum_sum_type,energy]

/-- Table indexed by physical port labels. -/
abbrev Table (n : ℕ) := Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ

/-- The whole polar response, including both residual rows. -/
def response (M : Table n) (x y : Fin n → ℂ) := amp (M *ᵥ Sum.elim x y)

variable {M W Z : Table n} {J : Sq n} {a b r : ℝ}

/-- Operator error with a radius in gain units. -/
def Near (M W : Table n) (ε : ℝ) :=
  ∀ x y, amp (M *ᵥ Sum.elim x y - W *ᵥ Sum.elim x y) ≤ ε * size x y

/-- Triangle inequality on a raw column. -/
theorem amp_triangle {ι : Type} [Fintype ι] (x y : ι → ℂ) :
    amp x ≤ amp (x-y) + amp y :=
  norm_le_norm_sub_add (WithLp.toLp 2 x) (WithLp.toLp 2 y)

/-- Error radii compose, for instance fabrication followed by measurement. -/
theorem Near.chain (h : Near M W ε) (e : Near W Z δ) : Near M Z (ε+δ) := by
  intro x y
  have z := amp_triangle (M *ᵥ Sum.elim x y - Z *ᵥ Sum.elim x y)
    (W *ᵥ Sum.elim x y - Z *ᵥ Sum.elim x y)
  rw [sub_sub_sub_cancel_right] at z
  rw [add_mul]
  exact z.trans (add_le_add (h x y) (e x y))

/-- Reverse the direction of comparison without changing the radius. -/
theorem Near.symm (h : Near M W ε) : Near W M ε := by
  intro x y
  simp only [amp, WithLp.toLp_sub, norm_sub_rev (WithLp.toLp 2 (W *ᵥ Sum.elim x y))]
  simpa [amp] using h x y

/-- Convert a directional response certificate at the observed threshold. -/
theorem Near.shift (e : Near M W ε) {x y : Fin n → ℂ}
    (h : response W x y ≤ τ * size x y) :
    response M x y ≤ (τ+ε) * size x y := by
  rw [add_mul,add_comm]
  exact (amp_triangle _ (W *ᵥ Sum.elim x y)).trans (add_le_add (e x y) h)

/-- One injected complex plane with simultaneous caps on every direction. -/
def Plane (M : Table n) (J : Sq n) (l : ℕ) (a b τ r : ℝ) :=
  ∃ X Y : (Fin l → ℂ) →ₗ[ℂ] (Fin n → ℂ),
    Function.Injective (fun v => (X v,Y v)) ∧
    (∀ v, response M (X v) (Y v) ≤ τ * size (X v) (Y v)) ∧
    ∀ v, loss J a b (X v) (Y v) ≤ r * (energy (X v) + energy (Y v))

/-- Retain l directions and guard the entire residual cone. -/
def Contract (M : Table n) (J : Sq n) (l : ℕ) (a b τ r : ℝ) :=
  Plane M J l a b τ r ∧ ∀ x y, response M x y ≤ τ * size x y →
    loss J a b x y ≤ r * (energy x + energy y)

/-- Transport only the selected-plane requirement. Enlarging a cutoff
does not preserve safety of every direction. -/
theorem Plane.shift (p : Plane W J l a b τ r) (e : Near M W ε) :
    Plane M J l a b (τ+ε) r := by
  obtain ⟨X,Y,i,h,d⟩ := p
  exact ⟨X,Y,i,fun v => e.shift (h v),d⟩

end Incidence.Pure.Monitor
