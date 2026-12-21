module

public import CRT.Representations.Feedback.SharpShift
public import CRT.Representations.Feedback.OverlapShift
public import CRT.Representations.Feedback.Fanout

/-!
# Diagonal bands inside overlapping rectangular footprints

Use `sameBudgets` for elimination at any finite size. To build an actual
plan, choose a band width w and a time length L. A diagonal band in one
time block fits in L rows and L+w−1 columns. `Band.upper` counts even
unused labels, with no communication discount for identical words.
-/

@[expose] public section

namespace Incidence.DiagonalShift

open Finset OwnerCost
open scoped Classical

variable {n : ℕ} {I W : Type}

/-- A proper step increments both coordinates, so proper successors are unique. -/
theorem linear : Replica.LinearReads (@prev n) := by
  intro y z hy hz e
  unfold prev at *
  split at hy
  · contradiction
  split at hz
  · contradiction
  simp only [*,↓reduceIte,Prod.mk.injEq,Fin.mk.injEq] at e
  apply Prod.ext <;> apply Fin.ext <;> omega

/-- With fixed labels, all fees and budgets give the same feasibility with
or without copies. The rectangles themselves stay unchanged. -/
theorem sameBudgets [Fintype I] (p b : ℕ) :
    (∃ P : Replica (@prev n) I, (Boxes P ∧ Capacity P) ∧ P.cost p ≤ b) ↔
    (∃ P : Replica (@prev n) I, (Boxes P ∧ Capacity P) ∧ P.Single ∧ P.cost p ≤ b) :=
  Replica.budgets linear (fun P => Boxes P ∧ Capacity P) (fun _ _ _ h => h) p b

/-- Positive block dimensions, reserved width and provisioned label counts.
A and B may exceed the required ceiling quotients. -/
structure Band (n : ℕ) where
  w : ℕ
  L : ℕ
  k : ℕ
  A : ℕ
  B : ℕ
  width : 0 < w
  duration : 0 < L
  span : L + w ≤ k + 1
  area : k * L ≤ n
  space : 2*n - 1 ≤ A*w
  time : n ≤ B*L

namespace Band

variable (b : Band n)

/-- Provision the full product, paying for idle charts too. -/
abbrev Label := Fin b.A × Fin b.B

/-- Quotient the shifted diagonal index and the time independently. -/
def owner (x : Site n) : b.Label :=
  (⟨((path x).val - 1) / b.w,(Nat.div_lt_iff_lt_mul b.width).mpr
    (lt_of_lt_of_le (by simp only [path]; omega) b.space)⟩,
   ⟨x.2.val / b.L,(Nat.div_lt_iff_lt_mul b.duration).mpr (x.2.isLt.trans_le b.time)⟩)

/-- Clipped coordinate window, shifted to avoid signed arithmetic. -/
def window (n shift lo len : ℕ) := univ.filter fun x : Fin n =>
  lo ≤ x.val + shift ∧ x.val + shift < lo + len

private theorem size (n shift lo len : ℕ) : (window n shift lo len).card ≤ len := by
  apply le_trans (b := (range len).card) _ (card_range _).le
  apply card_le_card_of_injOn (fun x => x.val + shift - lo)
  · intro x hx
    have := (mem_filter.mp hx).2
    exact mem_range.mpr (by dsimp; omega)
  · intro x hx y hy e
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    apply Fin.ext
    dsimp at e
    omega

/-- Space and time factors bound the active band but need not be filled. -/
def box (i : b.Label) :=
  window n n (i.1.val*b.w + i.2.val*b.L + 1) b.k ×ˢ window n 0 (i.2.val*b.L) b.L

private theorem fits (x : Site n) : x ∈ b.box (b.owner x) := by
  have bounds (a u : ℕ) (hu : 0 < u) :
      a / u * u ≤ a ∧ a < a / u * u + u := by
    exact ⟨Nat.div_mul_le_self _ _, by
      simpa [Nat.succ_mul] using (Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_self (a/u))⟩
  have t := bounds x.2.val b.L b.duration
  have r := bounds (x.1.val + n - x.2.val - 1) b.w b.width
  have := b.span
  rw [box,mem_product]
  constructor <;> apply mem_filter.mpr <;> refine ⟨mem_univ _,?_⟩ <;> simp only [owner,path] <;> omega

private theorem selected {J : Type} (o : Site n → J) (i : J) (x : Site n)
    (h : x ∈ (Replica.partition prev o (fun z => z.2.val) earlier).active i) : o x = i :=
  (mem_filter.mp h).2

/-- Irregular active fibres in reserved rectangles. Proper reads use time rank. -/
noncomputable def plan : Replica (@prev n) b.Label where
  footprint := b.box
  active := (Replica.partition prev b.owner (fun x => x.2.val) earlier).active
  owner := b.owner
  inside i x h := by rw [← selected b.owner i x h]; exact b.fits x
  runs := (Replica.partition prev b.owner (fun x => x.2.val) earlier).runs
  rank x := x.2.val
  earlier := earlier

/-- Footprints satisfy capacity and there are no duplicate executions. -/
theorem valid : Boxes b.plan ∧ Capacity b.plan ∧ b.plan.Single := by
  refine ⟨fun i => ⟨_,_,rfl⟩,?_,selected b.owner⟩
  intro i
  change (b.box i).card ≤ n
  rw [box,card_product]
  exact (Nat.mul_le_mul (size ..) (size ..)).trans b.area

/-- The band cover supports every prescribed diagonal word and occurrence tag. -/
theorem complete (v : Fin (2*n) → W) (tag : Site n → Bool) :
    b.plan.charts.join (b.plan.charts.split (history v tag)) = history v tag :=
  b.plan.recover _

private theorem entry (x : Site n) (h : x ∈ starts prev b.owner) :
    x.1.val = 0 ∨ x.2.val = (b.owner x).2.val * b.L := by
  by_contra! bad
  have lo := Nat.div_mul_le_self x.2.val b.L
  change x.1.val ≠ 0 ∧ x.2.val ≠ x.2.val / b.L * b.L at bad
  have pos : 0 < x.2.val := by omega
  have a : (prev x).2.val = x.2.val - 1 := by simp [prev,bad.1,pos.ne']
  have ne : prev x ≠ x := fun e => by rw [e] at a; omega
  apply ((mem_starts ..).mp h).resolve_left ne
  apply Prod.ext <;> apply Fin.ext
  · simp only [owner,same]
  · simp only [owner,a]
    have hi := (Nat.div_lt_iff_lt_mul b.duration).mp (Nat.lt_succ_self (x.2.val / b.L))
    exact Nat.div_eq_of_lt_le (by omega) ((Nat.sub_le _ _).trans_lt hi)

/-- At most one entry per space coordinate per time block plus the left rim. -/
theorem entries : (starts prev b.owner).card ≤ n*b.B+n := by
  let a := (starts prev b.owner).filter fun x => x.2.val = (b.owner x).2.val * b.L
  let c := (starts prev b.owner).filter fun x => x.1.val = 0
  have sub : starts prev b.owner ⊆ a ∪ c := by
    intro x hx
    rcases b.entry x hx with h|h
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
  have ha : a.card ≤ n*b.B := by
    apply le_trans (b := (univ : Finset (Fin n × Fin b.B)).card) _ (by simp)
    apply card_le_card_of_injOn (fun x => (x.1,(b.owner x).2)) (fun _ _ => mem_univ _)
    intro x hx y hy e
    obtain ⟨h,g⟩ := Prod.mk.inj e
    exact Prod.ext h (Fin.ext (by rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2,g]))
  have hc : c.card ≤ n := by
    apply le_trans (b := (univ : Finset (Fin n)).card) _ (by simp)
    apply card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
    intro x hx y hy e
    exact Prod.ext (Fin.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)) e
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add ha hc))

/-- Count every setup and every entry for any natural replica fee. -/
theorem upper (p : ℕ) : b.plan.cost p ≤ b.A*b.B + (n*b.B+n) := by
  have eq : b.plan.cost p = price prev b.owner :=
    Replica.partition_cost b.owner (fun x => x.2.val) earlier p
  rw [eq,price]
  change Fintype.card (Fin b.A × Fin b.B) + _ ≤ _
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  exact Nat.add_le_add_left b.entries _

/-- A concrete improvement at k = 16, charging even the empty labels. -/
def sample : Band (16*16) := ⟨4,13,16,128,20,by decide,by decide,by decide,
  by decide,by decide,by decide⟩

/-- Every full rectangular owner partition costs strictly more at this size. -/
theorem improvement [Fintype I] (p : ℕ) (o : Site (16*16) → I)
    (r : Rectangles o) (c : Fits o) : sample.plan.cost p < price prev o := by
  exact lt_of_le_of_lt (sample.upper p)
    (lt_of_lt_of_le (by decide) (rectangular_lower o r c 16 (by decide) rfl))

/-- Use s columns of diagonal indices and k+1−s time rows. Rounding the
label counts up further simplifies the leading constant estimate. -/
def family (k s : ℕ) (pos : 1 ≤ s) (small : 2*s ≤ k) (enough : k ≤ s*s) :
    Band (k*k) where
  w := s
  L := k + 1 - s
  k := k
  A := 2*k*s
  B := k + 2*s
  width := pos
  duration := by omega
  span := by omega
  area := Nat.mul_le_mul_left _ (by omega)
  space := by apply le_trans (Nat.sub_le _ _); nlinarith [Nat.mul_le_mul_left (2*k) enough]
  time := by
    have h : k + 1 - s + s = k+1 := by omega
    nlinarith [congrArg (fun x => (k+2*s)*x) h, Nat.mul_le_mul_left s small]

/-- For all sufficiently large k choose s as the ceiling square root.
The lower bound applies separately to every feasible box plan. -/
theorem leading_bound (k : ℕ) (large : 9 ≤ k) (p : ℕ) :
    ∃ b : Band (k*k), b.plan.cost p ≤ k*k*k + 7*k*k*(Nat.sqrt (k-1)+1) := by
  let s := Nat.sqrt (k-1)+1
  have pos : 1 ≤ s := by unfold s; omega
  have small : 2*s ≤ k := by
    unfold s
    have sq := Nat.sqrt_le (k-1)
    by_cases h : Nat.sqrt (k-1) ≤ 3
    · omega
    have h2 := Nat.mul_le_mul_right (Nat.sqrt (k-1)) (show 4 ≤ Nat.sqrt (k-1) by omega)
    omega
  have enough : k ≤ s*s := by
    have t := Nat.lt_succ_sqrt (k-1)
    unfold s
    exact le_trans (show k ≤ (k-1).succ by omega) t
  refine ⟨family k s pos small enough, le_trans ((family k s pos small enough).upper p) ?_⟩
  change 2*k*s*(k+2*s)+(k*k*(k+2*s)+k*k) ≤ k*k*k+7*k*k*s
  nlinarith [Nat.mul_le_mul_left (2*k*s) small,Nat.mul_le_mul_left (k*k) pos]

end Band
end Incidence.DiagonalShift
