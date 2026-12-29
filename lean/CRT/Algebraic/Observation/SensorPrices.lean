module

public import CRT.Algebraic.Observation.AdaptiveParity

/-! # Exact risks at a given read allowance

`finePrice`, `coarsePrice` and `jointPrice` optimize over all legal
decision trees. Acquisition and the one-code emission charge are taken
out separately in the purchase comparison.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Parity
variable {I : Type} {n : ℕ}

/-- State functions implementable with at most k reads from one transcript. -/
def reads (o : State n → I → Bool) (k : ℕ) : Set (State n → ℝ) :=
  {g | ∃ t : Tree I, t.depth ≤ k ∧ t.run ∘ o = g}

/-- The one-bit package, with a single available address. -/
def sensor (s : State n) (_ : Unit) := coarse s

/-- The joint package. Address none reads the supplied signal, while
some i reads address i of the fine package, including noise. -/
def joint (s : State n) : Option (Option (Fin n)) → Bool
  | none => coarse s
  | some i => fine s i

/-- The fine presentation refines the coarse one. -/
theorem refines : Determines (@fine n) sensor :=
  fun _ _ e => congrArg sensor (fine_injective e)

/-- A coarse read is a fine function but the target is not a coarse
function, so refinement is strict. -/
theorem strictRefinement (hn : 0 < n) : ¬ Determines (@sensor n) fine := by
  intro h
  apply strict hn
  intro x y e
  exact congrArg target (fine_injective (h x y (funext fun _ => e)))

/-- Reading cannot distinguish two states with the same purchased transcript. -/
theorem reads_visible (o : State n → I → Bool) (k : ℕ) : reads o k ⊆ visible o := by
  rintro _ ⟨t,_,rfl⟩ x y e
  exact congrArg t.run e

private theorem zeroRead (hn : 0 < n) (o : State n → I → Bool) :
    (law n).Best target (reads o 0) 1 := by
  refine ⟨⟨0,⟨.leaf .zero,le_rfl,rfl⟩,blindRisk n⟩,?_⟩
  rintro _ ⟨t,d,rfl⟩
  cases t with
  | leaf q => exact constantBound hn q
  | ask => simp [Tree.depth] at d

private theorem perfect {A : Set (State n → ℝ)} (h : target ∈ A) :
    (law n).Best target A 0 :=
  ⟨⟨target,h,((law n).zero_iff _ _).mpr rfl⟩,fun g _ => (law n).nonneg _ g⟩

/-- Fine data have an all-or-nothing read threshold. -/
theorem finePrice (n k : ℕ) :
    (law n).Best target (reads fine k) (if n ≤ k then 0 else 1) := by
  split
  next h =>
    obtain ⟨t,d,e⟩ := scan n
    exact perfect ⟨t,d.le.trans h,e⟩
  next h =>
    refine ⟨⟨0,⟨.leaf .zero,Nat.zero_le _,rfl⟩,blindRisk n⟩,?_⟩
    rintro _ ⟨t,d,rfl⟩
    exact fineBound t (by omega)

private def estimate (i : I) : Tree I := .ask i (.leaf (.half true)) (.leaf (.half false))

private theorem estimate_run (o : State n → I → Bool) (i : I) (e : ∀ s, o s i = coarse s) :
    (estimate i).run ∘ o = shrink := by
  funext s
  simp only [Function.comp_apply,estimate,Tree.run,Quote.value,e,shrink]
  cases coarse s <;> rfl

private theorem noisyLower (hn : 0 < n) {g : State n → ℝ} (h : Determines coarse g) :
    3/4 ≤ (law n).risk target g := by
  rw [← coarseRisk hn]
  exact (posterior hn).free.bound g h

/-- One coarse query buys the projection and further queries cannot improve it. -/
theorem coarsePrice (hn : 0 < n) (k : ℕ) :
    (law n).Best target (reads sensor k) (if k = 0 then 1 else 3/4) := by
  split
  next h => subst k; exact zeroRead hn _
  next h =>
    refine ⟨⟨shrink,⟨estimate (),by simp [estimate,Tree.depth]; omega,
      estimate_run _ _ (fun _ => rfl)⟩,coarseRisk hn⟩,?_⟩
    intro g hg
    have m : Determines sensor g := reads_visible _ _ hg
    exact noisyLower hn (fun _ _ e => m _ _ (funext fun _ => e))

private def correct (n : ℕ) : Tree (Option (Option (Fin n))) :=
  .ask none (.ask (some none) (.leaf (.full false)) (.leaf (.full true)))
    (.ask (some none) (.leaf (.full true)) (.leaf (.full false)))

private theorem correct_run (n : ℕ) : (correct n).run ∘ joint = target := by
  funext s
  have e := signal s
  simp only [correct,Function.comp_apply,Tree.run,joint,fine,Quote.value]
  rcases Bool.eq_false_or_eq_true (coarse s) with h|h <;> rcases Bool.eq_false_or_eq_true s.2 with k|k <;> simp [h,k,sign] at e ⊢ <;> linarith

-- A one-query joint tree either stops or commits to one of the two packages.
private theorem oneRead (hn : 1 < n) :
    (law n).Best target (reads joint 1) (3/4) := by
  refine ⟨⟨shrink,⟨estimate none,le_rfl,estimate_run _ _ (fun _ => rfl)⟩,
    coarseRisk (by omega)⟩,?_⟩
  rintro _ ⟨t,d,rfl⟩
  cases t with
  | leaf q => exact le_trans (by norm_num : (3:ℝ)/4 ≤ 1) (constantBound (by omega) q)
  | ask i l r =>
    cases l <;> cases r <;> simp only [Tree.depth] at d <;> try omega
    case leaf.leaf a b =>
      cases i with
      | none =>
        apply noisyLower (by omega)
        intro x y h
        rcases Bool.eq_false_or_eq_true (coarse y) with k|k <;> simp [Tree.run,joint,h,k]
      | some j =>
        exact le_trans (by norm_num : (3:ℝ)/4 ≤ 1)
          (fineBound (.ask j (.leaf a) (.leaf b)) hn)

/-- Joint queries can read the supplied signal and its error bit.
At width one, a single target read is already perfect. -/
theorem jointPrice (hn : 0 < n) (k : ℕ) :
    (law n).Best target (reads joint k)
      (if k = 0 then 1 else if n = 1 ∨ 2 ≤ k then 0 else 3/4) := by
  split
  next h => subst k; exact zeroRead hn _
  next h =>
    split
    next e =>
      apply perfect
      rcases e with rfl|e
      · refine ⟨.ask (some (some 0)) (.leaf (.full true)) (.leaf (.full false)),
          by simp [Tree.depth]; omega,?_⟩
        funext s
        simp only [Function.comp_apply,Tree.run,Quote.value,joint,fine,target,
          Fin.prod_univ_one]
        rcases Bool.eq_false_or_eq_true (s.1 0) with e|e <;> simp [e]
      exact ⟨correct n,e,correct_run n⟩
    next e =>
      rw [show k = 1 by omega]
      exact oneRead (by omega)

end Incidence.Transcript.Parity
