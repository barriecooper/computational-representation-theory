module

public import CRT.Representations.Feedback.OwnerCost
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Paid entries for replicated predecessor computations

A footprint reserves space. Active sites inside it execute the tagged
copy equation, including all output owners. A transient port from outside
the active set is a read, never a local computation. Use `recover` to
retain the complete assignment and `charging` to bound service by class.
Self reads are external. Other reads always come from earlier ranks.
-/

@[expose] public section

namespace Incidence

open OwnerCost Finset
open scoped Classical

variable {X I W L : Type} {d : X → X}

/-- A schedule of permanent copies, one per active chart and site.
Only the output owner is unique. Footprints may intersect arbitrarily. -/
structure Replica (d : X → X) (I : Type) where
  footprint : I → Finset X
  active : I → Finset X
  inside : ∀ i, active i ⊆ footprint i
  owner : X → I
  runs : ∀ x, x ∈ active (owner x)
  rank : X → ℕ
  earlier : ∀ x, d x ≠ x → rank (d x) < rank x

namespace Replica

variable (P : Replica d I)

/-- A paid destination receives an external word or needs a predecessor
absent locally. Every other active read can use an earlier local result. -/
noncomputable def paid (i : I) : Finset X :=
  (P.active i).filter fun x => d x = x ∨ d x ∉ P.active i

/-- Billing is determined by execution, independent of word equality. -/
theorem billed (i : I) (x : X) :
    x ∈ P.paid i ↔ x ∈ P.active i ∧ (d x = x ∨ d x ∉ P.active i) :=
  mem_filter

/-- Trace backwards along local computations. A preserved label at any
active site has an origin paid for in that same chart. -/
theorem origin (label : X → L) (step : ∀ x, label (d x) = label x)
    (i : I) (x : X) (hx : x ∈ P.active i) :
    ∃ y ∈ P.paid i, label y = label x := by
  by_cases e : d x = x ∨ d x ∉ P.active i
  · exact ⟨x,(P.billed i x).mpr ⟨hx,e⟩,rfl⟩
  · push Not at e
    obtain ⟨y,hy,t⟩ := origin label step i (d x) e.2
    exact ⟨y,hy,t.trans (step x)⟩
termination_by P.rank x
decreasing_by exact P.earlier x (fun he => e (Or.inl he))

/-- A paid non-source delivery really crosses charts. The predecessor's
output owner has already run at a smaller rank. -/
theorem sender (i : I) (x : X) (h : x ∈ P.paid i) (ne : d x ≠ x) :
    P.owner (d x) ≠ i ∧ P.rank (d x) < P.rank x := by
  refine ⟨fun e => ?_,P.earlier x ne⟩
  exact ((P.billed i x).mp h).2.resolve_left ne (e ▸ P.runs (d x))

variable [Fintype X]

/-- Keep each active gate and both its ports. An inactive predecessor
appears only as a vertex, with no locally available gate witness. -/
def charts : SiteCover (network d) I where
  V i _ x := x ∈ P.active i ∨ ∃ y ∈ P.active i, d y = x
  E i _ x := x ∈ P.active i
  closed i _ j x hx := by
    change slot d x j.val ∈ P.active i ∨ ∃ y ∈ P.active i, d y = slot d x j.val
    generalize j.val = n
    cases n
    · exact Or.inr ⟨x,hx,rfl⟩
    · exact Or.inl hx
  vo _ x := ⟨P.owner x,Or.inl (P.runs x)⟩
  eo _ x := ⟨P.owner x,P.runs x⟩

/-- Splitting and reassembling retains every supplied word and tag.
Conversely descent recovers every compatible local copy. -/
theorem recover (a : Assignment (network d) (words W)) :
    P.charts.join (P.charts.split a) = a :=
  (P.charts.descent _).left_inv a

/-- Local reads agree with their source owner. Duplicated gates also
carry the exact same tag, even if the read is transient. -/
theorem payload (a : P.charts.Matching (words W)) (i : I) (x : X)
    (hx : x ∈ P.active i) :
    (a.val i).vertex () ⟨d x,Or.inr ⟨x,hx,rfl⟩⟩ =
      (P.charts.join a).vertex () (d x) ∧
    (a.val i).occurrence () ⟨x,hx⟩ = (P.charts.join a).occurrence () x :=
  ⟨a.property.1 i () (d x) _,a.property.2 i () x hx⟩

/-- Trace the actual word as well as its class. The paid read at y
carries the word output at x, even when equal words occur on other paths. -/
theorem trace_word (a : P.charts.Matching (words W))
    (label : X → L) (step : ∀ x, label (d x) = label x)
    (i : I) (x : X) (hx : x ∈ P.active i) :
    ∃ y ∈ P.paid i, label y = label x ∧
      (P.charts.join a).vertex () (d y) = (P.charts.join a).vertex () x := by
  let f := P.charts.join a
  obtain ⟨y,hy,e⟩ := P.origin (fun z => (label z,f.vertex () z))
    (fun z => Prod.ext (step z) (copy d f z)) i x hx
  exact ⟨y,hy,congrArg Prod.fst e,(copy d f y).trans (congrArg Prod.snd e)⟩

/-- Discard non-owner equations but keep the owner's port reads. The
resulting owner charts refine the replica charts over the same syntax. -/
def owners : P.charts.Refinement (cover d P.owner) (Hom.id _) where
  parent := id
  vertices _ _ x hx := by
    rcases hx with e | ⟨y,h,rfl⟩
    · exact Or.inl (e ▸ P.runs x)
    · exact Or.inr ⟨y,h ▸ P.runs y,rfl⟩
  gates _ _ x h := h ▸ P.runs x

/-- Projection to the old owner charts preserves the assembled witness,
so the protocol comparison asks for the same observations and tags. -/
theorem project (a : P.charts.Matching (words W)) :
    (cover d P.owner).join (P.charts.pull _ P.owners a) = P.charts.join a := by
  rw [SiteCover.naturality,Assignment.restrict_id]

variable [Fintype I]

/-- One incoming word per billed chart and destination. -/
noncomputable def entries := ∑ i, (P.paid i).card

/-- Add one setup per label including idle ones. An optional fee applies
only to active non-owner copies. -/
noncomputable def cost (fee : ℕ) := Fintype.card I + P.entries +
  fee * ∑ i, ((P.active i).filter fun x => P.owner x ≠ i).card

/-- Paid entry bound for dependency paths. It suffices to limit the
number of owned sites per label, irrespective of how many replicas
are available. Local fan-out is free within this bound. -/
theorem charging [DecidableEq L] (label : X → L) (step : ∀ x, label (d x) = label x)
    (h : ℕ) (limit : ∀ i l, (univ.filter fun x => P.owner x = i ∧ label x = l).card ≤ h) :
    Fintype.card X ≤ h * P.entries := by
  classical
  have total : Fintype.card X = ∑ i, (univ.filter fun x => P.owner x = i).card :=
    (card_univ.symm.trans (card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)))
  rw [total,entries,mul_sum]
  apply sum_le_sum
  intro i _
  let s := univ.filter fun x => P.owner x = i
  have maps : Set.MapsTo label s ((P.paid i).image label) := by
    intro x hx
    have hx' : x ∈ P.active i := (mem_filter.mp hx).2 ▸ P.runs x
    exact mem_image.mpr (P.origin label step i x hx')
  rw [show (univ.filter fun x => P.owner x = i) = s from rfl,
    card_eq_sum_card_fiberwise maps]
  calc
    _ ≤ ∑ _l ∈ (P.paid i).image label, h := by
      apply sum_le_sum
      intro l _
      simpa only [s,filter_filter] using limit i l
    _ ≤ _ := by
      rw [sum_const]
      change _ * h ≤ h * _
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ card_image_le

/-- Embed disjoint ownership by computing exactly the owner fibres. -/
noncomputable def partition (d : X → X) (o : X → I) (r : X → ℕ)
    (e : ∀ x, d x ≠ x → r (d x) < r x) : Replica d I where
  footprint i := univ.filter fun x => o x = i
  active i := univ.filter fun x => o x = i
  inside _ := Subset.rfl
  owner := o
  runs _ := by simp
  rank := r
  earlier := e

/-- No replica fee survives on a partition. Each old request is paid
exactly once, in the chart of its destination. -/
theorem partition_cost (o : X → I) (r : X → ℕ)
    (e : ∀ x, d x ≠ x → r (d x) < r x) (fee : ℕ) :
    (partition d o r e).cost fee = price d o := by
  classical
  have eq (i : I) : (partition d o r e).paid i =
      (starts d o).filter fun x => o x = i := by
    ext x
    simp only [billed,partition,mem_filter,mem_univ,true_and,mem_starts]
    by_cases h : o x = i <;> simp [h]
  have z (i : I) : ((partition d o r e).active i).filter (fun x => o x ≠ i) = ∅ := by
    ext x
    simp [partition]
  have total : (starts d o).card = ∑ i, ((starts d o).filter fun x => o x = i).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  unfold cost entries price
  simp only [eq, ← total]
  change _ + fee * ∑ i, (((partition d o r e).active i).filter fun x => o x ≠ i).card = _
  simp [z]

end Replica
end Incidence
