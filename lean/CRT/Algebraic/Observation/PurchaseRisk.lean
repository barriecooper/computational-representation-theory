module

public import CRT.Algebraic.Observation.ConditionalRisk

/-! # When should we buy less information?

Use `Law.compare` with the two sets of state functions attainable after
acquisition. It requires actual minimizers. `Law.simulation` explains
why an affordable conversion defeats a strict reversal and
`productSimulation` uses the shared product compiler to supply one.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript
variable {S T U : Type}

namespace Law
variable [Fintype S] {μ : Law S} {f m r : S → ℝ} {o : S → T} {p : S → U}
  {A B : Set (S → ℝ)} {a b : ℝ}

/-- A minimum over realized state functions. The witness prevents an
empty decoder class or an unattained infimum from masquerading as a price. -/
structure Best (μ : Law S) (f : S → ℝ) (A : Set (S → ℝ)) (a : ℝ) : Prop where
  /-- An attainable prediction realizes the claimed risk. -/
  attain : ∃ g ∈ A, μ.risk f g = a
  /-- Adaptive and noncanonical alternatives must also pay. -/
  bound : ∀ g ∈ A, a ≤ μ.risk f g

/-- Free decoding attains the irreducible conditional variance. -/
theorem Projection.free (h : μ.Projection o f m) :
    μ.Best f (visible o : Set (S → ℝ)) (μ.risk f m) := by
  refine ⟨⟨m,h.seen,rfl⟩,?_⟩
  intro g e
  rw [h.split e]
  exact le_add_of_nonneg_right (μ.nonneg _ _)

/-- Free risk vanishes exactly at the earlier CRT determination threshold. -/
theorem determined (μ : Law S) (o : S → T) (f : S → ℝ) :
    μ.risk f (μ.mean o f) = 0 ↔ Determines o f := by
  constructor
  · intro e
    exact (show μ.mean o f = f from ((μ.zero_iff _ _).mp e).symm) ▸
      (show Determines o (μ.mean o f) from (μ.project o f).seen)
  intro e
  exact le_antisymm (((μ.project o f).free.bound f e).trans
    ((μ.zero_iff _ _).mpr rfl).le) (μ.nonneg _ _)

/-- An attained best approximation to the conditional mean also minimizes
the original loss over these same legal decoders. -/
theorem Projection.optimum (h : μ.Projection o f m) (ok : A ⊆ visible o)
    (opt : μ.Best m A a) : μ.Best f A (μ.risk f m + a) := by
  obtain ⟨g,hg,e⟩ := opt.attain
  refine ⟨⟨g,hg,(h.split (ok hg)).trans (by rw [e])⟩,?_⟩
  intro v hv
  rw [h.split (ok hv)]
  exact add_le_add le_rfl (opt.bound v hv)

/-- The exact difference is approximation penalty minus information gain.
The finer transcript wins strictly precisely when the gain is larger. -/
theorem compare (refines : Determines p o) (old : μ.Projection o f m)
    (new : μ.Projection p f r) (legal : A ⊆ visible o) (more : B ⊆ visible p)
    (coarse : μ.Best m A a) (fine : μ.Best r B b) :
    μ.Best f A (μ.risk f m + a) ∧ μ.Best f B (μ.risk f r + b) ∧
    (μ.risk f r + b) - (μ.risk f m + a) = (b-a) - μ.risk r m ∧
    (μ.risk f r + b < μ.risk f m + a ↔ b-a < μ.risk r m) := by
  have e := (innovation refines old new).2.2
  exact ⟨old.optimum legal coarse,new.optimum more fine,by linarith,by constructor <;> intro <;> linarith⟩

/-- Inclusion at the same total price rules out a strict loss from
switching purchases, even when the presentations differ. -/
theorem simulation (sub : A ⊆ B) (old : μ.Best f A a) (new : μ.Best f B b) : b ≤ a := by
  obtain ⟨g,h,e⟩ := old.attain
  exact (new.bound g (sub h)).trans e.le

end Law

/-- Real scalar outputs of actual CRT product programs on supplied
complex wires. A code must return the real number embedded in ℂ. -/
def productMenu {n : ℕ} (o : S → Fin n → ℂ) (price total : ℕ) : Set (S → ℝ) :=
  {g | ∃ k, price+k ≤ total ∧ Computes o (fun x (_ : Fin 1) => (g x : ℂ)) k}

/-- A joint conversion paid once out of the purchase discount makes
every old prediction affordable. Apply `Law.simulation` to compare risks. -/
theorem productSimulation {n m : ℕ} {o : S → Fin n → ℂ} {p : S → Fin m → ℂ}
    {old new cost : ℕ} (convert : Computes p o cost) (paid : new+cost ≤ old) (total : ℕ) :
    productMenu o old total ⊆ productMenu p new total := by
  rintro g ⟨k,h,t⟩
  exact ⟨cost+k,by omega,transport convert t⟩

end Incidence.Transcript
