module

public import CRT.Representations.Morphisms.PortBags

/-! # An exact image criterion for the linearization of ordered substitutions -/

@[expose] public section
noncomputable section
namespace Incidence.RootedPorts
open Tables
variable {V W k : Type} [Field k] (P : RootedPorts V) (Q : RootedPorts W)

variable {edge : V → V → Prop} {E : V → W → Prop}

theorem available (h : Ready P Q edge E) (i j : V) (e : edge i j) :
    (family P Q E).Available i j := by
  obtain ⟨a,b⟩ := h.partners i j e
  constructor
  · intro x
    obtain ⟨y,m,t⟩ := a x.val x.property
    exact ⟨⟨y,m⟩,t⟩
  · intro y
    obtain ⟨x,m,t⟩ := b y.val y.property
    exact ⟨⟨x,m⟩,t⟩

abbrev Whole (E : V → W → Prop) := (family P Q E).Pack Set.univ

theorem value (x : Whole P Q E) (v : V) :
    ((family P Q E).get (Set.mem_univ v) x).val = x.val v :=
  (force_self P Q v _).symm.trans
    ((family P Q E).reads (Set.mem_univ v) x v (Set.mem_insert _ _)).symm

theorem whole_local (h : Ready P Q edge E) (x : Whole P Q E) (v : V) :
    Local P Q v x.val := by
  let c := (family P Q E).get (Set.mem_univ v) x
  have a := force_local P Q (h.valid v c.val c.property)
  have d : ∀ u ∈ P.bag v, x.val u = forced P Q v c.val u :=
    (family P Q E).reads (Set.mem_univ v) x
  have ar (u) (m : u ∈ P.bag v) : P.arity u = Q.arity (x.val u) := by
    rw [d u m]; exact a.arity u m
  refine ⟨a.count,ar,fun j m => (a.output j m).trans (d _ m).symm,?_⟩
  intro i
  have same (w z : W) (e : w = z) (l : P.arity v = Q.arity w)
      (r : P.arity v = Q.arity z) :
      Q.operand w (Fin.cast l i) = Q.operand z (Fin.cast r i) := by subst z; rfl
  exact (same _ _ (d v (Set.mem_insert _ _)) _ _).trans
    ((a.operand i).trans (d _ (.inr ⟨i,rfl⟩)).symm)

def recover (e : P.outputCount = Q.outputCount) (h : Ready P Q edge E)
    (x : Whole P Q E) : Substitution P Q where
  vertex := x.val
  arity v := (whole_local P Q h x v).arity v (Set.mem_insert _ _)
  operand v := (whole_local P Q h x v).operand
  count := e
  output j := (whole_local P Q h x (P.output j)).output j (Set.mem_insert _ _)

/-- On a join tree the greatest mutually available family consists
exactly of the individually extendable choices. -/
theorem greatest (e : P.outputCount = Q.outputCount) (t : Tree P.bag edge Set.univ)
    (h : Ready P Q edge E) (v : V) (w : W) (a : E v w) : Extends P Q v w := by
  let D := family P Q E
  have z : ∀ i j, edge i j → D.Agree (k := ℚ) 0 i j := by
    intro i j _
    unfold Cover.Agree
    simp
  have sur := (D.induction_step t (available P Q h) _ z).1
  obtain ⟨x,b⟩ := sur v (Set.mem_univ _) ⟨w,a⟩
  exact ⟨recover P Q e h x,(value P Q x v).symm.trans (congrArg Subtype.val b)⟩

def Supported (E : V → W → Prop) (r : Rows V W k) := ∀ v w, r v w ≠ 0 → E v w

theorem reconstruct (e : P.outputCount = Q.outputCount) (t : Tree P.bag edge Set.univ)
    (h : Ready P Q edge E) (r : Rows V W k) (s : Supported E r)
    (g : ∀ i j, edge i j → gap P Q i j r = 0) : r ∈ LinearMap.range (rows P Q) := by
  let D := family P Q E
  let m : ∀ v, D.L v →₀ k := fun v => (r v).subtypeDomain (E v)
  let u : ∀ v, D.L v → W := fun _ => Subtype.val
  have d (v) : send (u v) (m v) = r v := trim _ _ (s v)
  have agree : ∀ i j, edge i j → D.Agree m i j := by
    intro i j l
    have a := (gap_iff P Q r i j).mp (g i j l)
    rw [← d i,← d j,compose,compose] at a
    exact a
  obtain ⟨z,b⟩ := (D.criterion t (available P Q h) m).mpr agree
  refine ⟨send (recover P Q e h) z,?_⟩
  funext v
  change send (fun f : Substitution P Q => f.vertex v) (send _ z) = _
  rw [compose,← d v,← b v (Set.mem_univ _),compose]
  exact congrArg (fun a => send a z) (funext fun x => (value P Q x v).symm)

theorem local_test (e : P.outputCount = Q.outputCount) (t : Tree P.bag edge Set.univ)
    (r : Rows V W k) :
    InSpan P Q (operator r) ↔
      (∃ E, Ready P Q edge E ∧ Supported E r) ∧ ∀ i j, edge i j → gap P Q i j r = 0 := by
  rw [span_iff]
  constructor
  · rintro ⟨m,rfl⟩
    exact ⟨⟨_,ready_extends P Q edge,rows_extend m⟩,fun i j _ => gap_zero P Q m i j⟩
  · rintro ⟨⟨_,h,s⟩,g⟩
    exact reconstruct P Q e t h r s g

theorem image_iff (e : P.outputCount = Q.outputCount) (t : Tree P.bag edge Set.univ)
    (r : Rows V W k) :
    InSpan P Q (operator r) ↔ Supported (Extends P Q) r ∧
      ∀ i j, edge i j → gap P Q i j r = 0 := by
  rw [span_iff]
  constructor
  · rintro ⟨m,rfl⟩
    exact ⟨rows_extend m,fun i j _ => gap_zero P Q m i j⟩
  · exact fun ⟨s,g⟩ => reconstruct P Q e t (ready_extends P Q edge) r s g

end Incidence.RootedPorts
