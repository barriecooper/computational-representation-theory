module

public import CRT.Execution.Atlases.ErrorPropagation

@[expose] public section

namespace Incidence.AtlasDispatch.ErrorPropagation

open Set

def affineStep (scale bias : ℚ) : Chart ℚ ℚ :=
  ⟨fun _ => true, fun x => scale * x + bias, 1, 2, 1, 3⟩

noncomputable def affineStage (scale bias : ℚ) : Stage ℚ :=
  ⟨[affineStep scale bias], fun x => scale * x,
    ⟨⟨|(scale : ℝ)|, abs_nonneg _⟩, ⟨|(bias : ℝ)|, abs_nonneg _⟩⟩⟩

theorem affineStage_valid (scale bias : ℚ) : (affineStage scale bias).Valid univ := by
  refine ⟨fun _ _ => trivial, LipschitzWith.of_dist_le_mul (fun x y => ?_),
    fun _ _ => ⟨affineStep scale bias, List.mem_cons_self .., rfl⟩, ?_⟩
  · change dist (scale * x) (scale * y) ≤ |(scale : ℝ)| * dist x y
    simp only [Rat.dist_eq, Rat.cast_mul]
    rw [← mul_sub, abs_mul]
  · intro x _ c hc _
    have he : c = affineStep scale bias := List.mem_singleton.mp hc
    subst c
    refine ⟨trivial, ?_⟩
    change dist (scale * x + bias) (scale * x) ≤ |(bias : ℝ)|
    rw [Rat.dist_eq, Rat.cast_add, add_sub_cancel_left]

/-- The executable recurrence uses the same evaluator at every iteration. -/
def iterateAffine (scale bias : ℚ) (x : ℚ) : ℕ → ℚ
  | 0 => x
  | n + 1 => iterateAffine scale bias (scale * x + bias) n

theorem iterate_trace (scale bias x : ℚ) (n : ℕ) :
    run x (List.replicate n (affineStage scale bias)) =
      (some (iterateAffine scale bias x n),
        (List.replicate n [.tested true 1, .evaluated 2]).flatten) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simpa only [List.replicate_succ, List.flatten_cons, run, affineStage, dispatch, affineStep,
      iterateAffine] using congrArg
      (fun rest : Option ℚ × List Event => (rest.1, [.tested true 1, .evaluated 2] ++ rest.2))
      (ih (scale * x + bias))

theorem iterate_cost (scale bias x : ℚ) (n : ℕ) :
    cost (run x (List.replicate n (affineStage scale bias))) = 3 * n := by
  rw [iterate_trace]
  have h (m : ℕ) :
      ((List.replicate m [Event.tested true 1, Event.evaluated 2]).flatten.map Event.charge).sum =
        3 * m := by
    induction m with
    | zero => rfl
    | succ m hm =>
      simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append,
        List.map_cons, List.sum_cons, Event.charge, hm]
      omega
  exact h n

theorem iterate_formula (s b x : ℚ) (n : ℕ) (h : s ≠ 1) :
    iterateAffine s b x n = s ^ n * (x - b / (1 - s)) + b / (1 - s) := by
  induction n generalizing x with
  | zero => simp [iterateAffine]
  | succ n ih =>
    rw [iterateAffine, ih, pow_succ]
    have hd : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    field_simp
    ring

theorem expanding_run (n : ℕ) :
    (run (0 : ℚ) (List.replicate n (affineStage 2 1))).1 = some ((2 : ℚ) ^ n - 1) := by
  rw [iterate_trace, iterate_formula _ _ _ _ (by decide)]
  norm_num [sub_eq_add_neg]

theorem contracting_run (n : ℕ) :
    ∃ y, (run (0 : ℚ) (List.replicate n (affineStage (1 / 2) 1))).1 = some y ∧
      dist y 0 ≤ 2 ∧ cost (run (0 : ℚ) (List.replicate n (affineStage (1 / 2) 1))) = 3 * n := by
  let a := affineStage (1 / 2) 1
  let ss := List.replicate n a
  have hv : ∀ s ∈ ss, s.Valid univ := by
    intro s hs
    rw [List.eq_of_mem_replicate hs]
    exact affineStage_valid _ _
  obtain ⟨y, _, hy, herr, _⟩ := run_error ss hv (x := 0) (ideal := 0)
    (mem_univ _) (mem_univ _) 0 (dist_self _).le
  have hcap : (accumulate (ss.map Stage.envelope)).apply 0 ≤ 2 := by
    apply cap_invariant _ 2 0 (by norm_num)
    intro e he
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
    rw [List.eq_of_mem_replicate hs]
    change |((1 / 2 : ℚ) : ℝ)| * 2 + |((1 : ℚ) : ℝ)| ≤ 2
    rw [show ((1 / 2 : ℚ) : ℝ) = 1 / 2 by norm_num, Rat.cast_one,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_one]
    norm_num
  have hz (k : ℕ) : exactRun (0 : ℚ) (List.replicate k a) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, exactRun, show a.exactMap 0 = 0 by simp [a, affineStage]]
      exact ih

  exact ⟨y, hy, hz n ▸ herr.trans hcap, iterate_cost _ _ _ _⟩

end Incidence.AtlasDispatch.ErrorPropagation
