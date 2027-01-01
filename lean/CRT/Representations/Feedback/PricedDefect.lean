module

public import CRT.Representations.Feedback.LinearRepair

/-!
# Priced evidence and independent correction

A tariff buys one experiment. It never pools alternatives. The word
is common, but both executions and both endpoint probes are charged.
The projection is used only for terminal observation at finite budgets.
-/

@[expose] public section

noncomputable section
namespace Incidence.Connection

open LinearMap Module LinearMessage

variable {F V Y : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup Y] [Module F Y]

variable {α J : Type} (T : α → Module.End F V) (R : J → V →ₗ[F] Y)
  (c : α → ℕ) (p : J → ℕ) (compareFee : ℕ)

/-- Execution cost on two branches followed by two reads and a comparison. -/
def fee (w : List α) (j : J) := 2 * (w.map c).sum + 2 * p j + compareFee

/-- Simultaneous kernel of individually affordable experiments. -/
def dark (b : ℕ) : Submodule F V :=
  ⨅ w, ⨅ j, ⨅ (_ : fee c p compareFee w j ≤ b), ker ((R j).comp (run T w))

/-- Exactly the legal joint continuation/probe tests. -/
theorem dark_iff (b : ℕ) (x : V) : x ∈ dark T R c p compareFee b ↔
    ∀ w j, fee c p compareFee w j ≤ b → R j (run T w x) = 0 := by
  simp only [dark,Submodule.mem_iInf,mem_ker,comp_apply]

/-- Increasing the budget removes invisible directions. -/
theorem antitone : Antitone (dark T R c p compareFee) :=
  fun _ _ h _ k => (dark_iff _ _ _ _ _ _ _).mpr fun w a hw =>
    (dark_iff _ _ _ _ _ _ _).mp k w a (hw.trans h)

/-- First-instruction recurrence. Positive prices make each recursive call smaller. -/
theorem recurrence (pos : ∀ a, 0 < c a) (b : ℕ) :
    dark T R c p compareFee b =
    (⨅ j, ⨅ (_ : 2 * p j + compareFee ≤ b), ker (R j)) ⊓
      ⨅ a, ⨅ (_ : 2 * c a ≤ b), ⨅ (_ : b - 2 * c a < b),
        (dark T R c p compareFee (b - 2 * c a)).comap (T a) := by
  apply Submodule.ext
  intro x
  simp only [Submodule.mem_inf,Submodule.mem_iInf,Submodule.mem_comap,mem_ker,dark_iff]
  constructor
  · intro h
    refine ⟨fun j hj => h [] j (by simpa [fee] using hj),?_⟩
    intro a ha _ w j hw
    apply h (a::w) j
    simp [fee] at hw ⊢
    omega
  · rintro ⟨h,k⟩ (_|⟨a,w⟩) j hw
    · exact h j (by simpa [fee] using hw)
    · simp [fee] at hw
      have small : b - 2 * c a < b := by have := pos a; omega
      exact k a (by omega) small w j (by unfold fee; omega)

/-- The full observation limit is the persistent kernel of the stacked menu. -/
theorem limit : (⨅ b, dark T R c p compareFee b) = ker (future T (LinearMap.pi R)) := by
  apply Submodule.ext
  intro x
  rw [Submodule.mem_iInf,invisible]
  constructor
  · intro h w
    funext j
    exact (dark_iff _ _ _ _ _ _ _).mp (h _) w j le_rfl
  · intro h b
    exact (dark_iff _ _ _ _ _ _ _).mpr fun w j _ => congrFun (h w) j

/-- Overhead includes one preparation and both route charges. Guard before subtracting. -/
def residual (o b : ℕ) : Submodule F V :=
  if o ≤ b then dark T R c p compareFee (b-o) else ⊤

/-- An actual common input, continuation and probe, charged in one experiment. -/
def detects (P Q : Module.End F V) (o b : ℕ) : Prop :=
  ∃ x w j, o + fee c p compareFee w j ≤ b ∧ R j (run T w (P x)) ≠ R j (run T w (Q x))

variable [FiniteDimensional F V]

/-- A positive rank gives an affordable witness. A zero rank rules out every one. -/
theorem evidence (P Q : Module.End F V) (o b : ℕ) :
    detects T R c p compareFee P Q o b ↔
    0 < visible (residual T R c p compareFee o b) (P-Q) := by
  rw [Nat.pos_iff_ne_zero,ne_eq,hidden]
  by_cases h : o ≤ b
  · rw [residual,ite_eq_left h]
    constructor
    · rintro ⟨x,w,j,l,d⟩ k
      have m := (dark_iff _ _ _ _ _ _ _).mp (k ⟨x,rfl⟩) w j (by omega)
      exact d (by simpa [sub_eq_zero] using m)
    · intro k
      by_contra bad
      unfold detects at bad
      push Not at bad
      apply k
      rintro _ ⟨x,rfl⟩
      apply (dark_iff _ _ _ _ _ _ _).mpr
      intro w j l
      change R j (run T w (P x - Q x)) = 0
      rw [map_sub,map_sub,sub_eq_zero]
      exact bad x w j (by omega)
  · rw [residual,ite_eq_right h]
    exact ⟨fun ⟨_,_,_,l,_⟩ => False.elim (h ((Nat.le_add_right _ _).trans l)),
      fun k => False.elim (k le_top)⟩

/-- One tariff per named pair. The sum prices separate chord repairs when the
second maps are identities and the first are invertible. -/
def bill {E : Type} [Fintype E] (P Q : E → Module.End F V) (o : E → ℕ) (b : ℕ) :=
  ∑ e, visible (residual T R c p compareFee (o e) b) (P e - Q e)

variable {E : Type} [Fintype E] (P Q : E → Module.End F V) (o : E → ℕ)

/-- More affordable observations never lower the required bill. -/
theorem grows : Monotone (bill T R c p compareFee P Q o) := by
  intro i j h
  apply Finset.sum_le_sum
  intro e _
  apply dimmer
  by_cases a : o e ≤ i
  · rw [residual,ite_eq_left (a.trans h),residual,ite_eq_left a]
    exact antitone _ _ _ _ _ (Nat.sub_le_sub_right h _)
  · rw [residual,residual,ite_eq_right a]
    exact le_top

/-- Detecting any discrepancy is equivalent to a strictly positive total. -/
theorem positive (b : ℕ) :
    (∃ e, detects T R c p compareFee (P e) (Q e) (o e) b) ↔
    0 < bill T R c p compareFee P Q o b := by
  simp only [evidence,Nat.pos_iff_ne_zero,bill]
  simp only [ne_eq]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp

/-- Exact first purchase, with a witness at this cap and no cheaper experiment.
The right side only needs the current and predecessor rank calculations. -/
theorem first (b : ℕ) :
    IsLeast {n | ∃ e, detects T R c p compareFee (P e) (Q e) (o e) n} b ↔
    0 < bill T R c p compareFee P Q o b ∧
      (b = 0 ∨ bill T R c p compareFee P Q o (b-1) = 0) := by
  constructor
  · rintro ⟨h,k⟩
    refine ⟨(positive _ _ _ _ _ _ _ _ _).mp h,or_iff_not_imp_left.mpr fun hb => ?_⟩
    by_contra! pos
    have := k ((positive T R c p compareFee P Q o (b-1)).mpr (Nat.pos_of_ne_zero pos))
    omega
  · rintro ⟨h,k⟩
    refine ⟨(positive _ _ _ _ _ _ _ _ _).mpr h,?_⟩
    intro n hn
    by_contra! lt
    have := (positive T R c p compareFee P Q o n).mp hn
    have := grows T R c p compareFee P Q o (show n ≤ b-1 by omega)
    omega

/-- The very same bill is the least invertible repair cost for the named
generator/reference menu. Equal overheads buy one common observation space. -/
theorem coupled (M : E → V ≃ₗ[F] V) (b : ℕ) :
    IsLeast {n | ∃ G : E → V ≃ₗ[F] V,
      (∀ e, fixes (residual T R c p compareFee (o e) b) (G e)) ∧
      ∑ e, price ((M e).toLinearMap - (G e).toLinearMap) = n}
    (bill T R c p compareFee (fun e => (M e).toLinearMap) (fun _ => LinearMap.id) o b) :=
  independent (fun e => residual T R c p compareFee (o e) b) M

/-- Once the finite observability horizon fits even at worst prices the entire
persistent kernel is available. This cap can exceed the first hit. -/
theorem saturate (u v b : ℕ) (hc : ∀ a, c a ≤ u) (hp : ∀ j, p j ≤ v)
    (large : 2 * (finrank F (ker (LinearMap.pi R)) * u) + 2 * v + compareFee ≤ b) :
    dark T R c p compareFee b = ker (future T (LinearMap.pi R)) := by
  apply le_antisymm
  · rw [← finite_test]
    intro x hx
    apply (horizon _ _ _ _).mpr
    intro w hw
    funext j
    have bound (l : List α) : (l.map c).sum ≤ l.length * u := by
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
        have := hc a
        omega
    have := (bound w).trans (Nat.mul_le_mul_right u hw)
    exact (dark_iff _ _ _ _ _ _ _).mp hx w j (by unfold fee; have := hp j; omega)
  · rw [← limit T R c p compareFee]
    exact iInf_le _ b

/-- A delayed rank-one family. Every current probe misses the discrepancy.
One cheapest step followed by a cheapest probe sees it. Overheads may vary by edge. -/
theorem delayed (U : Module.End F V) (a : α) (j : J) (o b : ℕ)
    (ca : ∀ d, c a ≤ c d) (pj : ∀ i, p j ≤ p i)
    (rank : price (U - LinearMap.id) ≤ 1)
    (today : ∀ i x, R i (U x) = R i x)
    (later : ∃ x, R j (T a (U x)) ≠ R j (T a x)) :
    visible (residual T R c p compareFee o b) (U - LinearMap.id) =
      if o + (2 * c a + 2 * p j + compareFee) ≤ b then 1 else 0 := by
  split
  · rename_i ok
    obtain ⟨x,h⟩ := later
    have lb := (evidence T R c p compareFee U LinearMap.id o b).mp
      ⟨x,[a],j,by simpa [fee] using ok,h⟩
    let N := residual T R c p compareFee o b
    exact le_antisymm ((lower (U - LinearMap.id) (N.mkQ.comp (U - LinearMap.id))
      ⟨N.mkQ.comp (range (U - LinearMap.id)).subtype,fun _ => rfl⟩).trans rank) lb
  · rename_i bad
    apply Nat.eq_zero_of_not_pos
    rw [← evidence]
    rintro ⟨x,(_|⟨d,w⟩),i,h,k⟩
    · exact k (today i x)
    · simp [fee] at h
      have := ca d
      have := pj i
      omega

end Incidence.Connection
