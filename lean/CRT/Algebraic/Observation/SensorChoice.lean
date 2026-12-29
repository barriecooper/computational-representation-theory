module

public import CRT.Algebraic.Observation.SensorPrices

/-! # Optimal purchases with and without charged decoding

Each sensor package costs three. Ordinary decoding pays one per
read and one to emit a leaf code. `decision` compares the entire
menu, including abstention. `reversal` proves strict opposite choices
at the same budget. `wins_iff` also resolves ties at every threshold.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Parity
variable {n : ℕ}

/-- All subsets of the two packages. Abstention returns zero for free. -/
inductive Purchase
  | abstain
  | noisy
  | raw
  | both
  deriving DecidableEq

/-- Free readout permits arbitrary functions on the acquired image.
Metered readout uses a coordinate tree and a paid code. -/
inductive Mode
  | free
  | metered

/-- Upfront cost including output where required. The caller must
check affordability before subtracting this from a natural budget. -/
def start (m : Mode) : Purchase → ℕ
  | .abstain => 0
  | .both => 6 + (match m with | .free => 0 | .metered => 1)
  | _ => 3 + (match m with | .free => 0 | .metered => 1)

/-- Decoder menu at the remaining read allowance. Free decoding ignores
that allowance. This function alone does not test acquisition. -/
def options (n : ℕ) : Mode → Purchase → ℕ → Set (State n → ℝ)
  | _, .abstain, _ => {0}
  | .free, .noisy, _ => (visible (@coarse n) : Set (State n → ℝ))
  | .free, .raw, _ => (visible (@fine n) : Set (State n → ℝ))
  | .free, .both, _ => (visible (@joint n) : Set (State n → ℝ))
  | .metered, .noisy, k => reads sensor k
  | .metered, .raw, k => reads fine k
  | .metered, .both, k => reads joint k

/-- Conditional on purchasing and reserving emission, the best risk
as a function of remaining reads. -/
def score (n : ℕ) : Mode → Purchase → ℕ → ℝ
  | _, .abstain, _ => 1
  | .free, .noisy, _ => 3/4
  | .free, .raw, _ => 0
  | .free, .both, _ => 0
  | .metered, .noisy, k => if k = 0 then 1 else 3/4
  | .metered, .raw, k => if n ≤ k then 0 else 1
  | .metered, .both, k => if k = 0 then 1 else if n = 1 ∨ 2 ≤ k then 0 else 3/4

/-- Each entry in the price table is attained and applies to every
decoder of the specified presentation. -/
theorem packagePrice (hn : 0 < n) (m : Mode) (p : Purchase) (k : ℕ) :
    (law n).Best target (options n m p k) (score n m p k) := by
  have z : (law n).Best target {0} 1 := by
    refine ⟨⟨0,rfl,blindRisk _⟩,?_⟩
    rintro g (rfl : g = 0)
    exact (blindRisk _).ge
  cases m <;> cases p
  · exact z
  · have e := (posterior hn).free
    rw [coarseRisk hn] at e
    exact e
  · exact ⟨⟨target,fun _ _ e => congrArg target (fine_injective e),
        ((law n).zero_iff _ _).mpr rfl⟩,fun g _ => (law n).nonneg _ g⟩
  · exact ⟨⟨target,fun _ _ e => congrArg target
        (fine_injective (funext fun i => congrFun e (some i))),
        ((law n).zero_iff _ _).mpr rfl⟩,fun g _ => (law n).nonneg _ g⟩
  · exact z
  · exact coarsePrice hn k
  · exact finePrice n k
  · exact jointPrice hn k

/-- Aggregate legal predictions, excluding packages that cannot be paid for. -/
def menu (n : ℕ) (m : Mode) (b : ℕ) : Set (State n → ℝ) :=
  {g | ∃ p, start m p ≤ b ∧ g ∈ options n m p (b - start m p)}

/-- The minimum over purchases. The joint correction and full scan
compete to reach zero first. -/
def frontier (n : ℕ) : Mode → ℕ → ℝ
  | .free, b => if 3 ≤ b then 0 else 1
  | .metered, b => if n+4 ≤ b ∨ 9 ≤ b then 0 else if 5 ≤ b then 3/4 else 1

private theorem floorPrice (m : Mode) (p : Purchase) (b : ℕ)
    (h : start m p ≤ b) :
    frontier n m b ≤ score n m p (b - start m p) := by
  cases m <;> cases p <;> norm_num [frontier,start,score] at * <;>
    split_ifs <;> norm_num <;> omega

private theorem achieve (n : ℕ) (m : Mode) (b : ℕ) :
    ∃ p, start m p ≤ b ∧ score n m p (b - start m p) = frontier n m b := by
  cases m with
  | free =>
    by_cases h : 3 ≤ b
    · exact ⟨.raw,h,by simp [score,frontier,h]⟩
    exact ⟨.abstain,Nat.zero_le _,by simp [score,frontier,h]⟩
  | metered =>
    by_cases h : n+4 ≤ b
    · exact ⟨.raw,show 4 ≤ b by omega,by simp [score,frontier,start,h,show n ≤ b-4 by omega]⟩
    by_cases k : 9 ≤ b
    · exact ⟨.both,show 7 ≤ b by omega,by
        simp [score,frontier,start,k,show b-7 ≠ 0 by omega,show 2 ≤ b-7 by omega]⟩
    by_cases e : 5 ≤ b
    · exact ⟨.noisy,show 4 ≤ b by omega,by
        simp [score,frontier,start,k,h,e,show b-4 ≠ 0 by omega]⟩
    exact ⟨.abstain,Nat.zero_le _,by simp [score,frontier,k,h,e]⟩

/-- Exact all-strategy risk under the joint acquisition and read tariff. -/
theorem decision (hn : 0 < n) (m : Mode) (b : ℕ) :
    (law n).Best target (menu n m b) (frontier n m b) := by
  obtain ⟨p,h,e⟩ := achieve n m b
  obtain ⟨g,i,k⟩ := (packagePrice hn m p (b - start m p)).attain
  refine ⟨⟨g,⟨p,h,i⟩,k.trans e⟩,?_⟩
  rintro v ⟨q,t,j⟩
  exact (floorPrice (n := n) m q b t).trans ((packagePrice hn m q _).bound v j)

/-- There is a real decoder on this purchase attaining the global optimum. -/
def Wins (n : ℕ) (m : Mode) (b : ℕ) (p : Purchase) :=
  start m p ≤ b ∧ ∃ g ∈ options n m p (b - start m p), (law n).risk target g = frontier n m b

/-- Check all ties without enumerating adaptive trees. -/
theorem wins_iff (hn : 0 < n) (m : Mode) (b : ℕ) (p : Purchase) :
    Wins n m b p ↔ start m p ≤ b ∧ score n m p (b - start m p) = frontier n m b := by
  have a := packagePrice hn m p (b - start m p)
  constructor
  · rintro ⟨h,g,i,e⟩
    exact ⟨h,le_antisymm ((a.bound g i).trans e.le) (floorPrice (n := n) _ _ _ h)⟩
  rintro ⟨h,e⟩
  obtain ⟨g,i,t⟩ := a.attain
  exact ⟨h,g,i,t.trans e⟩

/-- At total budget five, free decoding uniquely picks the fine data,
while paid decoding uniquely picks the supplied noisy bit. -/
theorem reversal (hn : 2 ≤ n) (p : Purchase) :
    (Wins n .free 5 p ↔ p = .raw) ∧ (Wins n .metered 5 p ↔ p = .noisy) := by
  rw [wins_iff (by omega),wins_iff (by omega)]
  cases p <;> norm_num [score,start,frontier,show ¬ n+4 ≤ 5 by omega,show ¬ n ≤ 1 by omega]

/-- Resolve the pairwise comparison by innovation and approximation
error. From one read onward the coarse mean is affordable. Its squared
distance from the fine mean is 3/4. The fine approximation bill is one
until n reads, then zero. Both sides pay the same acquisition and output. -/
theorem balance (hn : 0 < n) {k : ℕ} (hk : 0 < k) :
    (law n).Best shrink (reads sensor k) 0 ∧
    (law n).Best target (reads fine k) (if n ≤ k then 0 else 1) ∧
    (law n).risk target shrink = 3/4 ∧
    (score n .metered .raw k < score n .metered .noisy k ↔ n ≤ k) := by
  have a : (law n).Best shrink (reads sensor k) 0 := by
    refine ⟨⟨shrink,?_,((law n).zero_iff _ _).mpr rfl⟩,fun g _ => (law n).nonneg _ g⟩
    obtain ⟨g,m,e⟩ := (coarsePrice hn k).attain
    have v : Determines sensor g := reads_visible _ _ m
    have seen : Determines coarse g := fun _ _ t => v _ _ (funext fun _ => t)
    rw [(posterior hn).split seen,coarseRisk hn,ite_eq_right hk.ne'] at e
    rwa [((law n).zero_iff shrink g).mp (by linarith)]
  have exactFine : (law n).Projection fine target target := by
    refine ⟨fun _ _ e => congrArg target (fine_injective e),?_⟩
    intro v _
    simp [Law.pairing]
  have legal : reads (@sensor n) k ⊆ (visible (@coarse n) : Set (State n → ℝ)) := by
    intro g h x y e
    exact (show Determines sensor g from reads_visible _ _ h) x y (funext fun _ => e)
  have nested : Determines (@fine n) coarse := fun _ _ e => congrArg coarse (fine_injective e)
  have t := (Law.compare nested (posterior hn) exactFine legal
    (reads_visible _ _) a (finePrice n k)).2.2.2
  refine ⟨a,finePrice n k,coarseRisk hn,?_⟩
  rw [((law n).zero_iff target target).mpr rfl,coarseRisk hn,zero_add,add_zero] at t
  rw [score,score,ite_eq_right hk.ne',t]
  split <;> norm_num <;> omega

end Incidence.Transcript.Parity
