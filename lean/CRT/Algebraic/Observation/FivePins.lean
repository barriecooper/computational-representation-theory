module

public import CRT.Algebraic.Observation.GapPlacement

/-!
# A change of optimum on five sites

`forecast` gives twelve attained worst squared errors. It varies the
resistance of the first edge and the maximum number of reads. In particular,
holding all readers to one acquisition destroys both strict preferences.
-/

@[expose] public section
noncomputable section
namespace Incidence.Dirichlet.Path

/-- Increase only the first edge resistance by d. -/
def stretch (d : ℝ) (i : ℕ) : ℝ := if i = 0 then 0 else i + d

private theorem increasing {d : ℝ} (hd : 0 ≤ d) : StrictMono (stretch d) := by
  intro a b h
  have c : (a : ℝ) < b := by exact_mod_cast h
  by_cases ha : a = 0
  · subst a; simp [stretch, h.ne']; linarith
  · simp [stretch, ha, show b ≠ 0 by omega, c]

/-- A row states actual least guarantees, one for each legal interior
installation in the order 1, 2, 3. -/
def Row (d : ℝ) (k : ℕ) (a b c : ℝ) :=
  let test := fun (i : ℕ) (r : ℝ) =>
    IsLeast {t | serves (stretch d) 4 k t 0 {0,i,4}} r
  test 1 a ∧ test 2 b ∧ test 3 c

private theorem checks {p : ℕ → ℝ} {k i l v r s w t : ℕ}
    (hp : StrictMono p) (hk : 1 ≤ k)
    (a : Gap {0,i,4} 4 l v r) (b : Gap {0,i,4} 4 s w t)
    (all : ∀ q : ℕ, q ≤ 4 → q = 0 ∨ q = i ∨ q = 4 ∨ q = v ∨ q = w) :
    IsLeast {c | serves p 4 k c 0 {0,i,4}}
      (max (price k (p v-p l) (p r-p v)) (price k (p w-p s) (p t-p w))) := by
  constructor
  · intro q _ hq
    have pin (e : q ∈ ({0,i,4} : Set ℕ)) :
        ∀ c, 0 ≤ c → c ∈ caps p 4 {0,i,4} k q := by
      obtain ⟨u, hu, g⟩ := (observed (p := p) (n := 4) e hk).1
      exact fun _ he => ⟨u, hu, fun x hx => (g x hx).trans he⟩
    have pos : 0 ≤ price k (p v-p l) (p r-p v) := by
      have := sub_pos.mpr (hp a.before)
      have := sub_pos.mpr (hp a.after)
      unfold price parallel
      split <;> positivity
    rcases all q hq with e | e | e | e | e
    · exact pin (by simp [e]) _ (pos.trans (le_max_left _ _))
    · exact pin (by simp [e]) _ (pos.trans (le_max_left _ _))
    · exact pin (by simp [e]) _ (pos.trans (le_max_left _ _))
    · subst q; exact (threshold hp hk a).mpr (le_max_left _ _)
    · subst q; exact (threshold hp hk b).mpr (le_max_right _ _)
  · intro c h
    exact max_le ((threshold hp hk a).mp (h v (Nat.zero_le _) (a.after.le.trans a.end_le)))
      ((threshold hp hk b).mp (h w (Nat.zero_le _) (b.after.le.trans b.end_le)))

private theorem rows (d : ℝ) (k : ℕ) (hd : 0 ≤ d) (hk : 1 ≤ k) :
    Row d k (max (price k 1 2) (price k 2 1))
      (max (price k (1+d) 1) (price k 1 1))
      (max (price k (1+d) 2) (price k (2+d) 1)) := by
  have a : Gap {0,1,4} 4 1 2 4 := by constructor <;> norm_num
  have b : Gap {0,1,4} 4 1 3 4 := by constructor <;> norm_num
  have c : Gap {0,2,4} 4 0 1 2 := by constructor <;> norm_num
  have e : Gap {0,2,4} 4 2 3 4 := by constructor <;> norm_num
  have f : Gap {0,3,4} 4 0 1 3 := by constructor <;> norm_num
  have g : Gap {0,3,4} 4 0 2 3 := by constructor <;> norm_num
  have x := checks (increasing hd) hk a b (by intros; omega)
  have y := checks (increasing hd) hk c e (by intros; omega)
  have z := checks (increasing hd) hk f g (by intros; omega)
  unfold Row
  norm_num [stretch] at x y z ⊢
  exact ⟨x, y, z⟩

/-- The unique two-read optimum moves from site 2 to site 1. Under the
one-read tariff those two sites are tied in both networks. -/
theorem forecast :
    Row 0 2 (2/3) (1/2) (2/3) ∧ Row 5 2 (2/3) (6/7) (3/2) ∧
    Row 0 1 1 1 1 ∧ Row 5 1 1 1 2 := by
  have a := rows 0 2 (by norm_num) (by decide)
  have b := rows 5 2 (by norm_num) (by decide)
  have c := rows 0 1 (by norm_num) (by decide)
  have d := rows 5 1 (by norm_num) (by decide)
  norm_num [price, parallel, max_def, min_def] at a b c d ⊢
  exact ⟨a,b,c,d⟩

end Incidence.Dirichlet.Path
