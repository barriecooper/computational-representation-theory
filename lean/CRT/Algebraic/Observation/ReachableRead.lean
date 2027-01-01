module

public import CRT.Algebraic.Observation.RealReader

/-!
# Cost of recovering one value on a joint domain

Use `oneRead` for an individual query and `service` for a shared installation.
The variation pseudometric and the directed service contract are separate.
Every acquisition starts afresh and names an allowed route budget. All legs
are charged together. The proof only needs finiteness of the realised log.
-/

@[expose] public section

namespace Incidence.Access

open Finset Dirichlet
open scoped Classical

/-- Variation on the field domain. Zero distance can identify different sites. -/
structure Gauge (X : Type) where
  d : X → X → ℝ
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z

/-- A movement cap includes initialisation at the named start and access to
the final sampling port. Legality can be directed. Waiting is permitted. -/
structure Network (X : Type) where
  can : ℕ → X → X → Prop
  more : ∀ {a b s y}, a ≤ b → can a s y → can b s y

/-- One fresh excursion. Read only at the endpoint. -/
structure Leg (X : Type) where
  start : X
  sample : X
  cost : ℕ

variable {X : Type} (d : Gauge X) (A : Network X)

/-- No anchor is given for free. Constants of any magnitude are possible. -/
def Field (f : X → ℝ) := ∀ x y, |f x - f y| ≤ d.d x y

/-- An installed start serves a query if one reachable sample is close enough. -/
def Patch (r : ℕ) (e : ℝ) (s x : X) := ∃ y, A.can r s y ∧ d.d x y ≤ e

/-- The reader sees only the sample, with no data stored at initialisation. -/
def answer (f : X → ℝ) (l : Leg X) := f l.sample

/-- On every legal field count actual repeated acquisitions, sum all movement
reservations and test the output of the same run. -/
def Works (S : Finset X) (r b : ℕ) (e : ℝ) (x : X) (t : Reader (Leg X)) :=
  ∀ f, Field d f →
    let log := t.reads (answer f)
    log.length ≤ b ∧ (log.map Leg.cost).sum ≤ r ∧
      (∀ l ∈ log, l.start ∈ S ∧ A.can l.cost l.start l.sample) ∧
      |(t.run (answer f)).2 - f x| ≤ e

private theorem nonneg (x y : X) : 0 ≤ d.d x y := by
  have h := d.tri x y x
  rw [d.self,d.symm y x] at h
  linarith

private theorem vanish {S : Finset X} {r b : ℕ} {e : ℝ} {x : X} {t : Reader (Leg X)}
    (h : Works d A S r b e x t) (g : X → ℝ) (good : Field d g)
    (zero : ∀ l ∈ t.reads (answer 0), g l.sample = 0) : g x ≤ e := by
  have neg : Field d (-g) := by
    intro u v
    rw [d.symm u v]
    simpa [sub_eq_add_neg,add_comm] using good v u
  have hp := (h g good).2.2.2
  have hm := (h (-g) neg).2.2.2
  rw [Reader.replay t (answer 0) (answer g) zero] at hp
  rw [Reader.replay t (answer 0) (answer (-g)) (by
    intro l hl; simp [answer,zero l hl]),Pi.neg_apply] at hm
  linarith [(abs_le.mp hp).1,(abs_le.mp hm).2]

/-- Even with arbitrary adaptive branching and nonlinear output, the zero
run contains a sample within tolerance. This also rules out an empty log. -/
theorem closeRead {S : Finset X} {r b : ℕ} {e : ℝ} {x : X} {t : Reader (Leg X)}
    (h : Works d A S r b e x t) :
    ∃ l ∈ t.reads (answer 0), d.d x l.sample ≤ e := by
  let L := (t.reads (answer 0)).toFinset
  by_cases ne : L.Nonempty
  · obtain ⟨l,hl,least⟩ := exists_min_image L (fun i => d.d x i.sample) ne
    let c := d.d x l.sample
    let g := fun y => max (c - d.d x y) 0
    have good : Field d g := by
      intro u v
      have a := d.tri x u v
      have b := d.tri x v u
      rw [d.symm v u] at b
      have p := nonneg d u v
      unfold g
      rw [abs_le]
      rcases le_total (c - d.d x u) 0 with hu|hu
      · rw [max_eq_right hu]
        rcases le_total (c - d.d x v) 0 with hv|hv
        · rw [max_eq_right hv]; constructor <;> linarith
        · rw [max_eq_left hv]; constructor <;> linarith
      rw [max_eq_left hu]
      rcases le_total (c - d.d x v) 0 with hv|hv
      · rw [max_eq_right hv]; constructor <;> linarith
      · rw [max_eq_left hv]; constructor <;> linarith
    have bound := vanish d A h g good (fun i hi =>
      max_eq_right (sub_nonpos.mpr (least i (List.mem_toFinset.mpr hi))))
    exact ⟨l,List.mem_toFinset.mp hl,(le_max_left _ _).trans
      (show max (d.d x l.sample) 0 ≤ e by simpa [g,c,d.self] using bound)⟩
  · have bad := vanish d A h (fun _ => e+1)
      (by intro u v; simpa using nonneg d u v)
      (fun i hi => (ne ⟨i,List.mem_toFinset.mpr hi⟩).elim)
    linarith

/-- Read at one endpoint and copy the reply. -/
def copyAt (s y : X) (r : ℕ) : Reader (Leg X) :=
  .ask ⟨s,y,r⟩ .stop

/-- Exact budget threshold, including a zero read allowance. Each successful
single-site chart has a concrete one-question implementation. -/
theorem oneRead (S : Finset X) (r b : ℕ) (e : ℝ) (x : X) :
    (∃ t, Works d A S r b e x t) ↔ 0 < b ∧ ∃ s ∈ S, Patch d A r e s x := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨l,hl,near⟩ := closeRead d A h
    obtain ⟨count,fee,ok,_⟩ := h 0 (by intro u v; simpa using nonneg d u v)
    have small := List.single_le_sum (fun i _ => Nat.zero_le i) l.cost
      (List.mem_map_of_mem (f := Leg.cost) hl)
    exact ⟨lt_of_lt_of_le (List.length_pos_of_mem hl) count,l.start,(ok l hl).1,
      l.sample,A.more (small.trans fee) (ok l hl).2,near⟩
  · rintro ⟨pos,s,hs,y,leg,near⟩
    refine ⟨copyAt s y r,fun f hf => ?_⟩
    have err := hf y x
    rw [d.symm y x] at err
    simpa [copyAt,Reader.reads,Reader.run,answer,hs,leg] using
      (show 1 ≤ b ∧ |f y - f x| ≤ e from ⟨pos,err.trans near⟩)

/-- One fixed installation, with fresh service for each named query. -/
def Serves (Q : Set X) (S : Finset X) (r b : ℕ) (e : ℝ) :=
  ∀ x ∈ Q, ∃ t, Works d A S r b e x t

/-- The same provisioned addresses must cover the entire request set. -/
theorem service (Q : Set X) (S : Finset X) (r : ℕ) {b : ℕ} (pos : 0 < b) (e : ℝ) :
    Serves d A Q S r b e ↔ ∀ x ∈ Q, ∃ s ∈ S, Patch d A r e s x := by
  simp only [Serves,oneRead,pos,true_and]

end Incidence.Access
