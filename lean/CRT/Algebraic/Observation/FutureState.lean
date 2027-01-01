module

public import CRT.Algebraic.Observation.DirichletTrace

/-!
# Which observations support another step?

A finite output word is a sufficient statistic for its own horizon.
Only a stable kernel gives the quotient an autonomous update. All ranks
here count independent real coordinates on attainable data.
-/

@[expose] public section
noncomputable section
namespace Incidence.FutureState

open LinearMap Module
variable {V W U : Type} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup U] [Module ℝ U]

/-- A linear decoder on attainable summaries exists precisely when
invisible inputs do not affect the target. Surjectivity gives uniqueness. -/
theorem decode (S : V →ₗ[ℝ] W) (T : V →ₗ[ℝ] U) (hs : Function.Surjective S) :
    (∃! D : W →ₗ[ℝ] U, ∀ x, D (S x) = T x) ↔ ker S ≤ ker T := by
  constructor
  · rintro ⟨D, h, -⟩ x hx
    rw [mem_ker] at hx ⊢
    rw [← h, hx, map_zero]
  · intro h
    obtain ⟨L, hl⟩ := S.exists_rightInverse_of_surjective (range_eq_top.mpr hs)
    have correct (x : V) : T (L (S x)) = T x := by
      have e : S (L (S x)) = S x := LinearMap.congr_fun hl (S x)
      have z := h (show L (S x) - x ∈ ker S by rw [mem_ker, map_sub, e, sub_self])
      rwa [mem_ker, map_sub, sub_eq_zero] at z
    refine ⟨T.comp L, correct, ?_⟩
    intro D hd
    ext y
    obtain ⟨x, rfl⟩ := hs y
    exact (hd x).trans (correct x).symm

variable (A : V →ₗ[ℝ] V) (R : V →ₗ[ℝ] W)

/-- Full-state closure, with no particular lift prescribed. -/
theorem descent (hr : Function.Surjective R) :
    (∃! B : W →ₗ[ℝ] W, ∀ x, B (R x) = R (A x)) ↔
      ∀ x, R x = 0 → R (A x) = 0 := decode R (R.comp A) hr

/-- Closure on all states allows arbitrarily many updates. -/
theorem repeated (B : W →ₗ[ℝ] W) (h : ∀ x, B (R x) = R (A x)) (x : V) (n : ℕ) :
    B^[n] (R x) = R (A^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, h, Function.iterate_succ_apply']

/-- Initial differences invisible at times zero through n inclusive. -/
def blind : ℕ → Submodule ℝ V
  | 0 => ker R
  | n+1 => ker R ⊓ (blind n).comap A

/-- The recursion is exactly the intersection of the observation kernels. -/
theorem invisible (x : V) (n : ℕ) :
    x ∈ blind A R n ↔ ∀ j ≤ n, R (A^[j] x) = 0 := by
  induction n generalizing x with
  | zero => simp [blind]
  | succ n ih =>
    rw [blind, Submodule.mem_inf, Submodule.mem_comap, ih, mem_ker]
    constructor
    · rintro ⟨h, e⟩ (_ | j) hj
      · exact h
      · exact e j (Nat.le_of_succ_le_succ hj)
    · intro h
      exact ⟨h 0 (by omega), fun j hj => h (j+1) (by omega)⟩

/-- A summary supports all the requested times iff it maps uniquely
onto the history quotient. One may always use its range as codomain. -/
theorem sufficient (n : ℕ) (S : V →ₗ[ℝ] U) (hs : Function.Surjective S) :
    (∃! D : U →ₗ[ℝ] (V ⧸ blind A R n), ∀ x, D (S x) = (blind A R n).mkQ x) ↔
      ∀ x, S x = 0 → ∀ j ≤ n, R (A^[j] x) = 0 := by
  rw [decode S _ hs, Submodule.ker_mkQ]
  exact ⟨fun h x hx => (invisible A R x n).mp (h hx),
    fun h x hx => (invisible A R x n).mpr (h x hx)⟩

/-- Each requested future output can be read directly from the quotient,
even when the quotient cannot be advanced. -/
theorem readout (n j : ℕ) (hj : j ≤ n) :
    ∃! D : (V ⧸ blind A R n) →ₗ[ℝ] W,
      ∀ x, D ((blind A R n).mkQ x) = R (A^[j] x) := by
  have e := decode (blind A R n).mkQ (R.comp (A ^ j)) (Submodule.mkQ_surjective _)
  rw [Submodule.ker_mkQ] at e
  have h : blind A R n ≤ ker (R.comp (A ^ j)) := by
    intro x hx
    rw [mem_ker, comp_apply, pow_apply_eq_iterate]
    exact (invisible A R x n).mp hx j hj
  simpa only [comp_apply, pow_apply_eq_iterate] using e.mpr h

/-- The exact number of extra independent coordinates is the drop in
invisible dimension. Every sufficient linear measurement pays at least this
much in rank. The quotient map attains the bound. -/
theorem extra [FiniteDimensional ℝ V] (n : ℕ) (S : V →ₗ[ℝ] U)
    (hs : ∀ x, S x = 0 → ∀ j ≤ n, R (A^[j] x) = 0) :
    finrank ℝ (V ⧸ blind A R n) =
        finrank ℝ (range R) + (finrank ℝ (ker R) - finrank ℝ (blind A R n)) ∧
    finrank ℝ (V ⧸ blind A R n) ≤ finrank ℝ (range S) := by
  have h₁ := Submodule.finrank_mono (show ker S ≤ blind A R n from
    fun x hx => (invisible A R x n).mpr (hs x hx))
  have h₂ := Submodule.finrank_mono (show blind A R n ≤ ker R from
    fun x hx => (invisible A R x n).mp hx 0 (Nat.zero_le n))
  have := (blind A R n).finrank_quotient_add_finrank
  have := R.finrank_range_add_finrank_ker
  have := S.finrank_range_add_finrank_ker
  omega

/-- The first equality of successive kernels is precisely when the
finite summary can itself be advanced without a new measurement. -/
theorem online (n : ℕ) :
    (∃! B : (V ⧸ blind A R n) →ₗ[ℝ] (V ⧸ blind A R n),
      ∀ x, B ((blind A R n).mkQ x) = (blind A R n).mkQ (A x)) ↔
      blind A R (n+1) = blind A R n := by
  rw [descent _ _ (Submodule.mkQ_surjective _)]
  simp only [← LinearMap.mem_ker, Submodule.ker_mkQ]
  constructor
  · intro h
    apply le_antisymm
    · exact fun x hx => (invisible A R x n).mpr fun j hj =>
        (invisible A R x (n+1)).mp hx j (by omega)
    · rw [blind]
      exact fun x hx => ⟨(invisible A R x n).mp hx 0 (Nat.zero_le n), h x hx⟩
  · intro h x hx
    have e : x ∈ blind A R (n+1) := h.symm ▸ hx
    rw [blind] at e
    exact e.2

/-- In finite dimension there is a plateau by the initial hidden dimension. -/
theorem plateau [FiniteDimensional ℝ V] :
    ∃ n ≤ finrank ℝ (ker R), blind A R (n+1) = blind A R n := by
  by_contra! h
  have drop (n : ℕ) (hn : n ≤ finrank ℝ (ker R)) :
      finrank ℝ (blind A R (n+1)) < finrank ℝ (blind A R n) := by
    apply lt_of_not_ge
    exact fun he => h n hn (Submodule.eq_of_le_of_finrank_le
      (fun x hx => (invisible A R x n).mpr fun j hj =>
        (invisible A R x (n+1)).mp hx j (by omega)) he)
  have bound (n : ℕ) (hn : n ≤ finrank ℝ (ker R)+1) :
      finrank ℝ (blind A R n) + n ≤ finrank ℝ (ker R) := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have := ih (by omega)
      have := drop n (by omega)
      omega
  have := bound _ le_rfl
  omega

/-- Even nonlinear decoders must cover half the separation on a fibre.
The two supplied inputs need only belong to the requested class. -/
theorem collision {X Y Z : Type} [PseudoMetricSpace Z] (S : X → Y) (T : X → Z)
    {x y : X} (h : S x = S y) (D : Y → Z) :
    dist (T x) (T y) / 2 ≤ max (dist (T x) (D (S x))) (dist (T y) (D (S y))) := by
  rw [h]
  have ht := dist_triangle (T x) (D (S y)) (T y)
  rw [dist_comm (D _) (T y)] at ht
  linarith [le_max_left (dist (T x) (D (S y))) (dist (T y) (D (S y))),
    le_max_right (dist (T x) (D (S y))) (dist (T y) (D (S y)))]

end Incidence.FutureState
