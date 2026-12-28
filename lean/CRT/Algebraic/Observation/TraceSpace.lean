module

public import CRT.Algebraic.Observation.RadialObserver

/-!
# Simultaneous traces and the cost of a separating set of directions

`dictionary` tests the row space without unknown output polynomials.
`interpolating` identifies the entire filtration when linear forms can
prescribe arbitrary values on the directions.
-/

@[expose] public section
noncomputable section
namespace Incidence.Radial
open MvPolynomial MELMultivariateFiltration ProductWitnessTangent Module
variable {I : Type} {m n k : ℕ}

/-- One product as seen on the sampled directions. -/
def Atom (v : I → Fin n → ℂ) (u : I → ℂ) :=
  ∃ a b : Polynomials n, a.IsHomogeneous 1 ∧ b.IsHomogeneous 1 ∧
    ∀ j, eval (v j) a * eval (v j) b = u j

/-- The subspace of all desired scalar traces. -/
def rows (f : Fin m → I → ℂ) := Submodule.span ℂ (Set.range f)

/-- Every readout shares one dictionary of product traces, even on
dependent directions. The converse uses a single layer of products. -/
theorem dictionary (v : I → Fin n → ℂ) (f : Fin m → I → ℂ) :
    Buys v f k ↔ ∃ u : Fin k → I → ℂ, (∀ l, Atom v (u l)) ∧ rows f ≤ rows u := by
  rw [realize]
  constructor
  · rintro ⟨F,_,e,g,hg,h⟩
    let u := fun l j => eval (v j) (g l)
    refine ⟨u,?_,Submodule.span_le.mpr ?_⟩
    · intro l
      obtain ⟨a,b,ha,hb,ab⟩ :=
        (homogeneous_quadratic_factor_iff_rank (hg l).1).mpr (hg l).2
      exact ⟨a,b,ha,hb,fun j => by simp [u,ab]⟩
    · rintro _ ⟨i,rfl⟩
      obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
        (h (Submodule.subset_span (Set.mem_range_self i)))
      apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
      refine ⟨c,?_⟩
      funext j
      rw [← e,← hc]
      simp [u,smul_eq_C_mul]
  · rintro ⟨u,hu,h⟩
    choose a b ha hb he using hu
    let g := fun l => a l * b l
    have hg (l) : (g l).IsHomogeneous 2 := (ha l).mul (hb l)
    have coeff (i) : ∃ c : Fin k → ℂ, ∑ l, c l • u l = f i :=
      (Submodule.mem_span_range_iff_exists_fun ℂ).mp
        (h (Submodule.subset_span (Set.mem_range_self i)))
    choose c hc using coeff
    refine ⟨fun i => ∑ l, c i l • g l,?_,?_,g,?_,Submodule.span_le.mpr ?_⟩
    · intro i
      exact IsHomogeneous.sum _ _ _ fun l _ => by
        rw [smul_eq_C_mul]; exact (hg l).C_mul _
    · intro i j
      rw [← hc i]
      simp [g,smul_eq_C_mul,he]
    · intro l
      exact ⟨hg l,(homogeneous_quadratic_factor_iff_rank (hg l)).mp
        ⟨a l,b l,ha l,hb l,rfl⟩⟩
    · rintro _ ⟨i,rfl⟩
      exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨c i,rfl⟩

/-- The number of independent readings is a lower bound, including on
an infinite index set. -/
theorem rankBound {v : I → Fin n → ℂ} {f : Fin m → I → ℂ} (h : Buys v f k) :
    finrank ℂ (rows f) ≤ k := by
  obtain ⟨u,_,le⟩ := (dictionary v f).mp h
  let _ : Module.Finite ℂ (rows u) := Module.Finite.span_of_finite ℂ (Set.finite_range u)
  exact (Submodule.finrank_mono le).trans (by
    have b := finrank_range_le_card (R := ℂ) u
    rw [Fintype.card_fin] at b
    exact b)

/-- If every scalar trace interpolates linearly, rank is the exact
joint price. All products can even use the same second factor. -/
theorem interpolating (v : I → Fin n → ℂ)
    (linear : ∀ u : I → ℂ, ∃ a : Polynomials n, a.IsHomogeneous 1 ∧ ∀ j, eval (v j) a = u j)
    (f : Fin m → I → ℂ) : Buys v f k ↔ finrank ℂ (rows f) ≤ k := by
  refine ⟨rankBound,fun h => (dictionary v f).mpr ?_⟩
  let _ : Module.Finite ℂ (rows f) := Module.Finite.span_of_finite ℂ (Set.finite_range f)
  let B := finBasis ℂ (rows f)
  let u : Fin k → I → ℂ := fun i =>
    if a : i.val < finrank ℂ (rows f) then B ⟨i.val,a⟩ else 0
  refine ⟨u,?_,?_⟩
  · obtain ⟨b,hb,eb⟩ := linear (fun _ => 1)
    intro i
    obtain ⟨a,ha,ea⟩ := linear (u i)
    exact ⟨a,b,ha,hb,fun j => by rw [ea,eb,mul_one]⟩
  · intro x hx
    let y : rows f := ⟨x,hx⟩
    have e := congrArg (rows f).subtype (B.sum_repr y)
    rw [map_sum] at e
    change (∑ i, (rows f).subtype ((B.repr y) i • B i)) = x at e
    rw [← e]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨Fin.castLE h i,by simp [u,i.isLt]⟩

/-- For coordinate axes any table of local coefficients costs its
ordinary matrix rank, with arbitrary fan-out of the joint readout. -/
theorem axes (A : Matrix (Fin m) (Fin n) ℂ) :
    Buys (fun i => Pi.single i 1) A.row k ↔ A.rank ≤ k := by
  rw [Matrix.rank_eq_finrank_span_row]
  apply interpolating
  intro u
  refine ⟨∑ i, C (u i) * X i,IsHomogeneous.sum _ _ _ fun i _ =>
    (isHomogeneous_X ℂ i).C_mul _,?_⟩
  intro j
  simp [Pi.single_apply]

end Incidence.Radial
