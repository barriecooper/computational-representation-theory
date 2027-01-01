module

public import CRT.Algebraic.Observation.ReachableRead

/-!
# Optimising and transporting a service atlas

`radius` exhibits a worst query and an attained minimax price in error.
`install` instead minimises installation at fixed accuracy. `transfer`
simulates whole patches. It recompiles the reader, without assuming
that observed values from two different fields agree.
-/

@[expose] public section

namespace Incidence.Access

open Finset Dirichlet
open scoped Classical

variable {X Y : Type} (d : Gauge X) (A : Network X)

/-- On finite nonempty requests with any accessible sample, the least
uniform error equals an actual query-to-accessible-site distance. -/
theorem radius [Fintype X] (Q S : Finset X) (nonempty : Q.Nonempty)
    (r : ℕ) {b : ℕ} (pos : 0 < b) (live : ∃ s ∈ S, ∃ y, A.can r s y) :
    ∃ x ∈ Q, ∃ y, (∃ s ∈ S, A.can r s y) ∧
      (∀ z, (∃ s ∈ S, A.can r s z) → d.d x y ≤ d.d x z) ∧
      ∀ e, Serves d A Q S r b e ↔ d.d x y ≤ e := by
  let T := univ.filter fun y => ∃ s ∈ S, A.can r s y
  have mem (y : X) : y ∈ T ↔ ∃ s ∈ S, A.can r s y := by simp [T]
  obtain ⟨s,hs,y,h⟩ := live
  have ne : T.Nonempty := ⟨y,(mem y).mpr ⟨s,hs,h⟩⟩
  choose f hit least using fun x => exists_min_image T (d.d x) ne
  obtain ⟨a,ha,top⟩ := exists_max_image Q (fun x => d.d x (f x)) nonempty
  refine ⟨a,ha,f a,(mem _).mp (hit a),fun z hz => least a z ((mem z).mpr hz),?_⟩
  intro e
  rw [service d A _ _ _ pos]
  constructor
  · intro cover
    obtain ⟨u,hu,z,leg,c⟩ := cover a ha
    exact (least a z ((mem _).mpr ⟨u,hu,leg⟩)).trans c
  · intro cap x hx
    obtain ⟨u,hu,leg⟩ := (mem _).mp (hit x)
    exact ⟨u,hu,f x,leg,(top x hx).trans cap⟩

/-- One installation serves the query set under separate hard caps. -/
def Feasible (Q : Set X) (m r b : ℕ) (e : ℝ) :=
  ∃ S : Finset X, S.card ≤ m ∧ Serves d A Q S r b e

/-- Equality of the two feasible tails gives equality of the two minimum
cardinalities whenever either is finite. -/
theorem install (Q : Set X) (m r : ℕ) {b : ℕ} (pos : 0 < b) (e : ℝ) :
    Feasible d A Q m r b e ↔
      ∃ S : Finset X, S.card ≤ m ∧ ∀ x ∈ Q, ∃ s ∈ S, Patch d A r e s x := by
  simp only [Feasible,service d A _ _ _ pos]

/-- Retain the identical installation and programs on relaxing any cap. -/
theorem relax {Q : Set X} {m r b m' r' b' : ℕ} {e e' : ℝ}
    (h : Feasible d A Q m r b e) (hm : m ≤ m') (hr : r ≤ r')
    (hb : b ≤ b') (he : e ≤ e') : Feasible d A Q m' r' b' e' := by
  obtain ⟨S,size,serve⟩ := h
  refine ⟨S,size.trans hm,fun x hx => ?_⟩
  obtain ⟨t,a⟩ := serve x hx
  refine ⟨t,fun f hf => ?_⟩
  obtain ⟨c,w,l,g⟩ := a f hf
  exact ⟨c.trans hb,w.trans hr,l,g.trans he⟩

/-- Simulate each old start and readable endpoint. New queries may be
rounded to old ones. The two geometry comparisons concern just the
thresholds in use, so additive distortion and directed moves are allowed. -/
theorem transfer (d' : Gauge Y) (A' : Network Y) {Q : Set X} {Q' : Set Y}
    {m r b r' : ℕ} {e e' : ℝ} (pos : 0 < b) (h : Feasible d A Q m r b e)
    (start sample : X → Y) (lift : Y → X) (queries : ∀ y ∈ Q', lift y ∈ Q)
    (move : ∀ s x, A.can r s x → A'.can r' (start s) (sample x))
    (error : ∀ y ∈ Q', ∀ x, d.d (lift y) x ≤ e → d'.d y (sample x) ≤ e') :
    Feasible d' A' Q' m r' 1 e' := by
  obtain ⟨S,size,cov⟩ := (install d A _ _ _ pos _).mp h
  apply (install d' A' _ _ _ (by decide : 0 < 1) _).mpr
  refine ⟨S.image start,card_image_le.trans size,fun y hy => ?_⟩
  obtain ⟨s,hs,x,a,c⟩ := cov _ (queries y hy)
  exact ⟨start s,mem_image_of_mem start hs,sample x,move s x a,error y hy x c⟩

/-- Count test queries by assigning each to one serving start and a local
slot. Slots need only distinguish queries within the same patch. -/
theorem count {n w : ℕ} (S : Finset X) (P : X → Fin n → Prop)
    (cover : ∀ i, ∃ s ∈ S, P s i) (slot : X → Fin n → ℕ)
    (small : ∀ s i, P s i → slot s i < w)
    (sep : ∀ s i j, P s i → P s j → slot s i = slot s j → i = j) :
    n ≤ S.card * w := by
  choose owner use serves using cover
  let code : Fin n → S × Fin w := fun i =>
    (⟨owner i,use i⟩,⟨slot (owner i) i,small _ i (serves i)⟩)
  have inj : Function.Injective code := by
    intro i j h
    have a : owner i = owner j := congrArg (fun z => z.1.val) h
    have b : slot (owner i) i = slot (owner j) j := congrArg (fun z => z.2.val) h
    rw [a] at b
    exact sep _ i j (a ▸ serves i) (serves j) b
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective code inj

end Incidence.Access
