module

public import CRT.Algebraic.Observation.GapPlacement

/-!
# Refining measurements and refining edges

`increment` measures how much lift energy a finer observation buys.
`improves` answers a different question about the worst target error.
`Path.subdivision` computes the full old trace by concatenating optimal
one-gap interpolants, with no new observations granted to the reader.
-/

@[expose] public section
noncomputable section
namespace Incidence.Dirichlet

variable {X Y Z H : Type} [AddCommGroup X] [Module ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A coarse datum is obtained from the finer one by Q. Its minimizing
extension can differ from the fine extension by a null field at zero cost. -/
theorem increment (D : X →ₗ[ℝ] H) (P : X →ₗ[ℝ] Y) (Q : Y →ₗ[ℝ] Z)
    {u : Y → X} {w : Z → X} (fine : Split (fun z => ‖D z‖^2) P u)
    (coarse : Split (fun z => ‖D z‖^2) (Q.comp P) w) (x : X) :
    trace (fun z => ‖D z‖^2) P (P x) =
      trace (fun z => ‖D z‖^2) (Q.comp P) (Q (P x)) + ‖D (u (P x) - w (Q (P x)))‖^2 := by
  have e := excess D _ coarse (u (P x))
  simp only [LinearMap.comp_apply, (fine x).1] at e
  rw [fine.value (fun _ => sq_nonneg _)]
  exact e

/-- Strict improvement requires removal of every old maximizing direction,
even in the presence of a nontrivial nullspace. A finer maximum exists by
`radius` whenever the coarser observations exclude moving null directions. -/
theorem improves (D : X →ₗ[ℝ] H) (P : X →ₗ[ℝ] Y) (Q : Y →ₗ[ℝ] Z)
    (f : X →ₗ[ℝ] ℝ) {s r : ℝ} (fine : IsGreatest (errors D P f) s)
    (coarse : IsGreatest (errors D (Q.comp P) f) r) :
    s < r ↔ ∀ z, Q (P z) = 0 → ‖D z‖^2 ≤ 1 → (f z)^2 = r → P z ≠ 0 := by
  constructor
  · intro h z _ hz e p
    exact h.not_ge (fine.2 ⟨z, p, hz, e⟩)
  · intro h
    obtain ⟨z, p, hz, rfl⟩ := fine.1
    have q : Q (P z) = 0 := by rw [p, map_zero]
    exact lt_of_le_of_ne (coarse.2 ⟨z, q, hz, rfl⟩) (fun e => h z q hz e p)

namespace Path

variable {p q : ℕ → ℝ} {e : ℕ → ℕ}

private theorem prefix_eq {x y : ℕ → ℝ} (q : ℕ → ℝ) (n : ℕ)
    (h : ∀ k, k ≤ n → x k = y k) : energy q n x = energy q n y := by
  unfold energy segment
  apply Finset.sum_congr rfl
  intro k hk
  have := (Finset.mem_Ico.mp hk).2
  rw [h k (by omega), h (k+1) this]

private theorem trace_lower (hq : StrictMono q) (he : StrictMono e) (h0 : e 0 = 0)
    (n : ℕ) (c : ℝ) (h : ∀ i, i ≤ n → q (e i) = p i + c) (x y : ℕ → ℝ)
    (same : ∀ i, i ≤ n → y (e i) = x i) : energy p n x ≤ energy q (e n) y := by
  induction n with
  | zero => simp [energy, h0, segment]
  | succ n ih =>
    have lt := he (Nat.lt_succ_self n)
    have a := lower hq y lt
    rw [same n (by omega), same _ le_rfl, h n (by omega), h _ le_rfl,
      add_sub_add_right_eq_sub] at a
    have prev := ih (fun i hi => h i (by omega)) (fun i hi => same i (by omega))
    unfold energy
    rw [← cut q y (Nat.zero_le _) lt.le, ← cut p x (Nat.zero_le n) (Nat.le_succ n)]
    apply add_le_add prev
    simpa only [segment, Nat.Ico_succ_singleton, Finset.sum_singleton] using a

private theorem trace_attain (hq : StrictMono q) (he : StrictMono e) (h0 : e 0 = 0)
    (n : ℕ) (c : ℝ) (h : ∀ i, i ≤ n → q (e i) = p i + c) (x : ℕ → ℝ) :
    ∃ y, (∀ i, i ≤ n → y (e i) = x i) ∧ energy q (e n) y = energy p n x := by
  induction n with
  | zero => exact ⟨fun _ => x 0, by simp, by simp [energy, h0, segment]⟩
  | succ n ih =>
    obtain ⟨y, hy, ey⟩ := ih (fun i hi => h i (by omega))
    have lt := he (Nat.lt_succ_self n)
    have pos := sub_pos.mpr (hq lt)
    let m := (x (n+1)-x n)/(q (e (n+1))-q (e n))
    let z := fun k => if k ≤ e n then y k else x n + m*(q k-q (e n))
    have old : ∀ k, k ≤ e n → z k = y k := by intro k hk; simp [z,hk]
    refine ⟨z, ?_, ?_⟩
    · intro i hi
      rcases hi.eq_or_lt with rfl | a
      · simp only [z, ite_eq_right lt.not_ge, m]
        field_simp
        ring
      · exact (old _ (he.monotone (Nat.le_of_lt_succ a))).trans (hy _ (Nat.le_of_lt_succ a))
    · have line := straight hq z lt.le (x n - m*q (e n)) m (by
        intro k hk _
        rcases hk.eq_or_lt with rfl | a
        · rw [old _ le_rfl, hy n le_rfl]; ring
        · simp only [z, ite_eq_right a.not_ge]; ring)
      have prev := (prefix_eq q _ old).trans ey
      unfold energy at prev ⊢
      rw [← cut q z (Nat.zero_le _) lt.le, ← cut p x (Nat.zero_le n) (Nat.le_succ n),
        prev, line]
      congr 1
      have len : p (n+1) - p n = q (e (n+1)) - q (e n) := by
        rw [h _ le_rfl, h n (by omega), add_sub_add_right_eq_sub]
      simp only [segment, Nat.Ico_succ_singleton, Finset.sum_singleton, len, m]
      field_simp

/-- Restriction of a refined field is evaluation at the old embedded
vertices. Preserving series sums gives exact energy after elimination for
every coarse field, including nonzero offsets. -/
theorem subdivision (hq : StrictMono q) (he : StrictMono e) (h0 : e 0 = 0)
    (n : ℕ) (c : ℝ) (h : ∀ i, i ≤ n → q (e i) = p i + c) (x : ℕ → ℝ) :
    IsLeast {b | ∃ y, (∀ i, i ≤ n → y (e i) = x i) ∧ energy q (e n) y = b}
      (energy p n x) := by
  refine ⟨trace_attain hq he h0 n c h x, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact trace_lower hq he h0 n c h x y hy

end Path
end Incidence.Dirichlet
