module

public import CRT.Algebraic.Affine.GraphEnergy
public import CRT.Algebraic.Deformation.Lifting.OrthogonalReconstruction

/-!
# What energy is visible at the pins?

Apply `split` to a linear measurement P and a finite dimensional gradient D.
Only D needs a Euclidean target. The field can have zero energy without
vanishing. `trace_comp` eliminates in stages and `incidence` gives the
normalisation for the graph energy with each edge counted once.
-/

@[expose] public section
noncomputable section

namespace Incidence.Dirichlet

variable {X Y Z H : Type} [AddCommGroup X] [Module ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- A lift receives just the observations. On attainable data it is feasible
and the energy of every competitor splits exactly. -/
def Split (E : X → ℝ) (P : X →ₗ[ℝ] Y) (u : Y → X) : Prop :=
  ∀ x, P (u (P x)) = P x ∧ E x = E (u (P x)) + E (x - u (P x))

/-- Project away precisely the gradients available at zero data. Any
preimage of that projection in the invisible subspace works. -/
theorem split (D : X →ₗ[ℝ] H) (P : X →ₗ[ℝ] Y) :
    ∃ u, Split (fun x => ‖D x‖ ^ 2) P u := by
  let K := P.ker.map D
  have pick (y : Y) : ∃ w, ∀ x, P x = y →
      P w = y ∧ ‖D x‖ ^ 2 = ‖D w‖ ^ 2 + ‖D (x - w)‖ ^ 2 := by
    by_cases hy : ∃ v, P v = y
    · obtain ⟨v, hv⟩ := hy
      obtain ⟨a, ha, he⟩ := Submodule.mem_map.mp (K.starProjection_apply_mem (D v))
      have hw : P (v - a) = y := by rw [map_sub, LinearMap.mem_ker.mp ha, sub_zero, hv]
      refine ⟨v - a, fun x hx => ⟨hw, ?_⟩⟩
      have hd : D (x - (v - a)) ∈ K :=
        Submodule.mem_map.mpr ⟨_, LinearMap.mem_ker.mpr (by rw [map_sub, hx, hw, sub_self]), rfl⟩
      have ho := (K.mem_orthogonal _).mp (K.sub_starProjection_mem_orthogonal (D v)) _ hd
      rw [← he, ← map_sub] at ho
      have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
      rw [← map_add, sub_add_cancel] at hp
      simpa only [pow_two, add_comm] using hp
    · exact ⟨0, fun x hx => (hy ⟨x, hx⟩).elim⟩
  choose u hu using pick
  exact ⟨u, fun x => hu _ x rfl⟩

variable {E : X → ℝ} {P : X →ₗ[ℝ] Y} {u : Y → X}

/-- The fibre minimum, used only on the attainable space `P.range`. -/
def trace (E : X → ℝ) (P : X →ₗ[ℝ] Y) (y : Y) : ℝ :=
  sInf {c | ∃ x, P x = y ∧ E x = c}

/-- The common trace is unique even if the lifted field is not. -/
theorem Split.value (h : Split E P u) (hn : ∀ x, 0 ≤ E x) (x : X) :
    trace E P (P x) = E (u (P x)) := by
  have hmin : IsLeast {c | ∃ z, P z = P x ∧ E z = c} (E (u (P x))) := by
    refine ⟨⟨_, (h x).1, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [← hz]
    exact (le_add_of_nonneg_right (hn _)).trans_eq (h z).2.symm
  exact hmin.csInf_eq

/-- Largest pullback minorant on attainable observations. -/
theorem Split.universal (h : Split E P u) (hn : ∀ x, 0 ≤ E x) (q : Y → ℝ) :
    (∀ x, q (P x) ≤ E x) ↔ ∀ y ∈ P.range, q y ≤ trace E P y := by
  constructor
  · rintro hq _ ⟨x, rfl⟩
    rw [h.value hn]
    simpa only [(h x).1] using hq (u (P x))
  · intro hq x
    have a := hq (P x) (LinearMap.mem_range_self _ _)
    rw [h.value hn] at a
    exact a.trans ((le_add_of_nonneg_right (hn _)).trans_eq (h x).2.symm)

/-- Further restriction minimizes over the first *attainable* space.
This also gives the energy increment between nested measurements. -/
theorem trace_comp (Q : Y →ₗ[ℝ] Z) (h : Split E P u) (hn : ∀ x, 0 ≤ E x)
    {v : Z → X} (g : Split E (Q.comp P) v) (x : X) :
    IsLeast {c | ∃ y ∈ P.range, Q y = Q (P x) ∧ trace E P y = c}
      (trace E (Q.comp P) (Q (P x))) := by
  let w := v (Q (P x))
  have hw : Q (P w) = Q (P x) := (g x).1
  have lo (z : X) (hz : Q (P z) = Q (P x)) : E w ≤ E z := by
    have a := (g z).2
    simp only [LinearMap.comp_apply, hz] at a
    exact (le_add_of_nonneg_right (hn _)).trans_eq a.symm
  rw [← LinearMap.comp_apply Q P x, g.value hn]
  refine ⟨⟨P w, LinearMap.mem_range_self _ _, hw, ?_⟩, ?_⟩
  · rw [h.value hn]
    exact le_antisymm ((le_add_of_nonneg_right (hn _)).trans_eq (h w).2.symm)
      (lo _ (by rw [(h w).1, hw]))
  · rintro _ ⟨_, ⟨z, rfl⟩, hz, rfl⟩
    rw [h.value hn]
    exact lo _ (by rw [(h z).1, hz]; rfl)

open AffineGraph

/-- Weighted signed differences in ordinary Euclidean coordinates. -/
def gradient {V I : Type} [Fintype I] (G : Graph V I) (c : I → ℝ) :
    (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ I where
  toFun x := WithLp.toLp 2 (fun i => Real.sqrt (c i) * G.deltaOver x i)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' a x := by ext i; simp [mul_left_comm]

/-- Conductance is reciprocal resistance. There is no factor of a half,
vertex mass or extra copy of an edge in this identity. -/
theorem incidence {V I : Type} [Fintype I] (G : Graph V I) (c : I → ℝ)
    (hc : ∀ i, 0 ≤ c i) (x : V → ℝ) :
    G.energy c x = ‖gradient G c x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  unfold Graph.energy pairing
  apply Finset.sum_congr rfl
  intro i _
  change _ = ‖Real.sqrt (c i) * G.deltaOver x i‖ ^ 2
  rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hc i)]
  ring

end Incidence.Dirichlet
