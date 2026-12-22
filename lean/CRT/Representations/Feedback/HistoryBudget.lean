module

public import CRT.Representations.Feedback.History
public import Mathlib.Order.KonigLemma

/-!
# Compactness for licensed windows

Use `compact` with finite extension fibres or discharge branching by
`finite_next`. The threshold in `threshold` tests every earlier bill.
-/

@[expose] public section
namespace Incidence.TimeExpansion.Slice.Request
variable {S : Signature} {B : Slice S} {M : Model S} {I O : Type*}
  {P : Request B M I O} {m n : ℕ}

/-- Fixing the initial bank leaves at most one empty assignment. -/
theorem unique_root (a b : P.Window 0) : a = b := by
  apply Window.ext
  apply (B.assignmentEquiv 0 M).injective
  apply Schedule.ext
  · funext s i w
    have e : i = 0 := by omega
    subst i
    exact congrFun (congrFun (a.first.trans b.first.symm) s) w
  · funext i; exact Fin.elim0 i

/-- A successor bank together with a full tick at the requested ports. -/
abbrev Next (P : Request B M I O) (i : ℕ) (b : B.Bank M) :=
  Σ t, P.read.Witness (P.input i) b t (P.output i)

/-- All possible one-step extensions of this particular assignment. -/
abbrev Children (x : P.Window n) :=
  {y : P.Window (n+1) // cut (Nat.le_succ n) y = x}

/-- Read the new bank and frame, retaining the seam proof. -/
def newTick (x : P.Window n) (y : Children x) :
    Next P n (B.atBank x.val (Fin.last n)) := by
  refine ⟨B.atBank y.val.val (Fin.last _),
    (B.toSchedule y.val.val).frame (Fin.last n),?_,rfl,y.val.sees (Fin.last n)⟩
  exact congrArg (fun z : P.Window n => B.atBank z.val (Fin.last n)) y.property

/-- Finiteness is needed only over the actual last bank. -/
theorem finite_next (x : P.Window n)
    [Finite (Next P n (B.atBank x.val (Fin.last n)))] : Finite (Children x) := by
  apply Finite.of_injective (newTick x)
  intro y z e
  have old := congrArg Window.val (y.property.trans z.property.symm)
  apply Subtype.ext
  apply Window.ext
  apply (B.assignmentEquiv (n+1) M).injective
  apply Schedule.ext
  · funext s i w
    induction i using Fin.lastCases with
    | last => exact congrArg (fun a => a.1 s w) e
    | cast i => exact congrArg (fun a => B.atBank a i s w) old
  · funext i
    induction i using Fin.lastCases with
    | last => exact congrArg (fun a => a.2.val) e
    | cast i =>
      have eq := congrArg (fun a => (B.toSchedule a).frame i) old
      simp only [cut, Slice.prefix_frame] at eq
      exact eq

variable (L : ∀ n, P.Window n → Prop)

/-- Licences must be inherited by every earlier assignment. -/
def Stable := ∀ ⦃m n⦄ (h : m ≤ n) (x : P.Window n), L n x → L m (cut h x)

/-- Branching may be infinite outside the licensed subfamily. -/
def Branches := ∀ n (x : P.Window n), L n x →
  Finite {y : Children x // L (n+1) y.val}

/-- A finite supply of complete ticks per bank suffices for every licence. -/
theorem branching [∀ n b, Finite (Next P n b)] : Branches L := by
  intro n x _
  let := finite_next x
  infer_instance

/-- Existence on all finite levels is exact under prefix stability and
finite branching. No extension of an arbitrary dead end is required. -/
theorem compact (stable : Stable L) (branch : Branches L) :
    (∃ x : P.History, ∀ n, L n (window x n)) ↔ ∀ n, ∃ x, L n x := by
  refine ⟨fun ⟨x,h⟩ n => ⟨_,h n⟩,fun h => ?_⟩
  let A n := {x : P.Window n // L n x}
  let : ∀ i, Nonempty (A i) := fun i => by obtain ⟨x,hx⟩ := h i; exact ⟨⟨x,hx⟩⟩
  let : Subsingleton (A 0) := ⟨fun x y => Subtype.ext (unique_root x.val y.val)⟩
  let π : ∀ {i j}, i ≤ j → A j → A i :=
    fun e a => ⟨cut e a.val,stable e a.val a.property⟩
  have fin (i) (a : A i) : {b : A (i+1) | π (Nat.le_succ i) b = a}.Finite := by
    let := branch i a.val a.property
    apply Set.finite_coe_iff.mp
    apply Finite.of_injective (fun b => (⟨⟨b.val.val,congrArg Subtype.val b.property⟩,
      b.val.property⟩ : {y : Children a.val // L (i+1) y.val}))
    exact fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun z => z.val.val) e))
  obtain ⟨f,g⟩ := exists_seq_forall_proj_of_forall_finite (α := A) π
    (fun _ a => Subtype.ext (same a.val))
    (fun _ _ _ a b x => Subtype.ext (nested a b x.val)) fin
  have u : P.Coherent (fun i => (f i).val) := fun _ _ e => congrArg Subtype.val (g e)
  refine ⟨recover u,fun n => ?_⟩
  rw [recover_cut]
  exact (f n).property

/-- Compactness expressed entirely by finite chart feasibility and an
infinite matching tower. Each licence is assessed on the joined assignment. -/
theorem chart_compact {J : ℕ → Type*} (C : ∀ n, SiteCover (B.expand n) (J n))
    (R : ∀ {m n}, (h : m ≤ n) → (C n).Refinement (C m) (B.prefix h))
    (stable : Stable L) (branch : Branches L) :
    (∃ a : ∀ n, (C n).Matching M,
      (∀ n, ∃ x, (C n).join (a n) = x.val ∧ L n x) ∧
      ∀ ⦃m n⦄ (h : m ≤ n), (C n).pull (C m) (R h) (a n) = a m) ↔
    ∀ n, ∃ a : (C n).Matching M, ∃ x, (C n).join a = x.val ∧ L n x := by
  refine ⟨fun ⟨a,g,_⟩ n => ⟨_,g n⟩,fun h => ?_⟩
  obtain ⟨x,g⟩ := (compact L stable branch).mpr (fun n => by
    obtain ⟨_,y,_,hy⟩ := h n
    exact ⟨y,hy⟩)
  have e (n) : (C n).join ((C n).split (window x n).val) = (window x n).val :=
    (C n |>.descent M).symm_apply_apply _
  exact ⟨_, fun n => ⟨_,e n,g n⟩, (realization C R (window x) _ e).mpr ⟨x,fun _ => rfl⟩⟩

variable (bill : ∀ n, P.Window n → ℕ) (cap : ℕ → ℕ)

/-- Charge all retained prefixes, including the bank at horizon zero. -/
def Safe (n : ℕ) (x : P.Window n) :=
  L n x ∧ ∀ m (h : m ≤ n), bill m (cut h x) ≤ cap m

/-- Safety is inherited even for a decreasing or irregular envelope. -/
theorem safe_stable (s : Stable L) : Stable (Safe L bill cap) := by
  intro m n h x a
  refine ⟨s h x a.1, fun i e => ?_⟩
  rw [nested]
  exact a.2 _ _

/-- Exact condition for replacing all prefix checks by the last one. -/
theorem endpoint (s : Stable L) :
    Stable (fun i x => L i x ∧ bill i x ≤ cap i) ↔
      ∀ i x, L i x → bill i x ≤ cap i → Safe L bill cap i x := by
  constructor
  · exact fun g _ x a b => ⟨a,fun _ h => (g h x ⟨a,b⟩).2⟩
  · exact fun g _ _ h x a => ⟨s h x a.1,(g _ x a.1 a.2).2 _ h⟩

/-- A history within the envelope exists exactly when every safe level
is inhabited. Branching need only be finite after the budget test. -/
theorem envelope (s : Stable L) (b : Branches (Safe L bill cap)) :
    (∃ x : P.History, ∀ n, L n (window x n) ∧ bill n (window x n) ≤ cap n) ↔
      ∀ n, ∃ x, Safe L bill cap n x := by
  rw [← compact _ (safe_stable L bill cap s) b]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨x,fun n => ⟨(h n).1,fun m e => by rw [compatible]; exact (h m).2⟩⟩
  · rintro ⟨x,h⟩
    refine ⟨x,fun n => ⟨(h n).1,?_⟩⟩
    simpa only [same] using (h n).2 n le_rfl

/-- A finite worst-prefix optimum, with attainment as part of the claim.
An empty level therefore has no spurious zero optimum. -/
def Best (n r : ℕ) :=
  (∃ x, Safe L bill (fun _ => r) n x) ∧
    ∀ t, (∃ x, Safe L bill (fun _ => t) n x) → r ≤ t

/-- A uniform threshold is precisely a common upper bound for the
attained finite worst-prefix minima. -/
theorem threshold (s : Stable L) (c : ℕ) (b : Branches (Safe L bill (fun _ => c))) :
    (∃ x : P.History, ∀ n, L n (window x n) ∧ bill n (window x n) ≤ c) ↔
      ∀ n, ∃ r, Best L bill n r ∧ r ≤ c := by
  classical
  rw [envelope L bill (fun _ => c) s b]
  constructor
  · intro h n
    have a : ∃ r, ∃ x, Safe L bill (fun _ => r) n x := ⟨c,h n⟩
    exact ⟨Nat.find a,⟨Nat.find_spec a,fun _ => Nat.find_min' a⟩,
      Nat.find_min' a (h n)⟩
  · intro h n
    obtain ⟨_,⟨⟨x,hx⟩,_⟩,e⟩ := h n
    exact ⟨x,hx.1,fun m a => (hx.2 m a).trans e⟩

end Incidence.TimeExpansion.Slice.Request

namespace Incidence.TimeExpansion.Countdown

/-- The unique empty schedule has no first choice. Each positive level
stores the initial counter, enough to reconstruct the strict countdown. -/
def Level (n : ℕ) := {a : ℕ // (n = 0 → a = 0) ∧ n ≤ a+1}

/-- Forget the first choice precisely on returning to the root. -/
def drop {m n : ℕ} (h : m ≤ n) (a : Level n) : Level m :=
  ⟨if m = 0 then 0 else a.val,by split <;> have := a.property.2 <;> omega⟩

/-- The root is fixed and each horizon admits a strictly decreasing list. -/
theorem finite_runs (n : ℕ) : ∃ a : Level n, ∀ i, i+1 < n → a.val-i > a.val-(i+1) :=
  ⟨⟨n,by omega⟩,by dsimp; intros; omega⟩

/-- Every natural number is a possible first value over this one root. -/
theorem first (r : Level 0) (i : ℕ) : ∃ a : Level 1, drop (by decide) a = r ∧ a.val = i :=
  ⟨⟨i,by omega⟩, Subtype.ext (r.property.1 rfl).symm, rfl⟩

/-- After the first tick the countdown is deterministic. -/
theorem later (n : ℕ) : Function.Injective (drop (Nat.le_succ (n+1))) :=
  fun _ _ e => Subtype.ext (congrArg (fun x : Level (n+1) => x.val) e)

/-- No coherent family survives beyond its own initial counter. -/
theorem fails : ¬ ∃ a : ∀ n, Level n, ∀ ⦃m n⦄ (h : m ≤ n), drop h (a n) = a m := by
  rintro ⟨a,h⟩
  let n := (a 1).val + 2
  have e : (a n).val = (a 1).val := congrArg Subtype.val (h (show 1 ≤ n by omega))
  have := (a n).property.2
  omega

end Incidence.TimeExpansion.Countdown
