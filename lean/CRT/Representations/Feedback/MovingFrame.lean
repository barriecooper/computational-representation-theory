module

public import CRT.Representations.Feedback.ChartTransport
public import CRT.Representations.Feedback.SharpShift

/-!
# Straightening an open dependency

A frame maps new addresses to old ones. `parent` transports even the
transient read copies. `unchanged` prices a plan supplied in the new
coordinates. For the diagonal shift use `decode`, `vertical` and `restore`.
The modular seam starts a fresh path inside a column.
-/

@[expose] public section

namespace Incidence.OwnerCost

open Finset
open scoped Classical

variable {X Y I : Type} [Fintype X] [Fintype Y] (e : Y ≃ X) (d : X → X)

/-- Change both the argument of the dependency and its return address. -/
def drag (y : Y) := e.symm (d (e y))

/-- Map each copy gate and its two labelled ports, including self reads. -/
def rename : Hom (network (drag e d)).toDiagram (network d).toDiagram where
  vertex _ := e
  occurrence _ := e
  port _ i y := by
    change e (slot (drag e d) y i.val) = slot d (e y) i.val
    generalize i.val = j
    cases j <;> simp [slot, drag]

/-- Send gates back with the inverse addresses. The two diagrams still
use their own predecessor maps. -/
def unrename : Hom (network d).toDiagram (network (drag e d)).toDiagram where
  vertex _ := e.symm
  occurrence _ := e.symm
  port _ i x := by
    change e.symm (slot d x i.val) = slot (drag e d) (e.symm x) i.val
    generalize i.val = j
    cases j <;> simp [slot,drag]
    exact congrArg d (e.apply_symm_apply x).symm

/-- Complete matching families in the two frames correspond, for every
model of the two-port syntax, with arbitrary covers on either side. -/
def exchange {J : Type} (C : SiteCover (network d) I)
    (D : SiteCover (network (drag e d)) J) (M : Model sig) :
    C.Matching M ≃ D.Matching M where
  toFun := C.carry D (rename e d)
  invFun := D.carry C (unrename e d)
  left_inv := C.back D (rename e d) (unrename e d) (by
    apply Hom.ext_components <;> funext _ x <;> exact e.apply_symm_apply x)
  right_inv := D.back C (unrename e d) (rename e d) (by
    apply Hom.ext_components <;> funext _ y <;> exact e.symm_apply_apply y)

/-- Transport the entire destination chart, including its exposed predecessor. -/
def parent (o : X → I) :
    (cover d o).Refinement (cover (drag e d) (o ∘ e)) (rename e d) where
  parent := id
  vertices _ _ x h := by
    rcases h with h|⟨y,hy,rfl⟩
    · exact .inl h
    · exact .inr ⟨e y,hy,(e.apply_symm_apply _).symm⟩
  gates _ _ _ h := h

omit [Fintype X] [Fintype Y] in
/-- A transported boundary request remains external. -/
theorem outside (y : Y) : drag e d y = y ↔ d (e y) = e y := by
  rw [← e.injective.eq_iff (a := drag e d y)]
  simp [drag]

/-- Bijection preserves counts of all filtered sites, including owner fibres. -/
theorem recount (P : X → Prop) :
    (univ.filter fun y => P (e y)).card = (univ.filter P).card := by
  apply card_bij (fun y _ => e y)
  · simp
  · exact fun _ _ _ _ h => e.injective h
  · intro x hx
    exact ⟨e.symm x, by simpa using hx, e.apply_symm_apply x⟩

/-- With the same provisioned labels the image plan pays exactly the
old interface price. This excludes computing the address conversion. -/
theorem unchanged [Fintype I] (o : X → I) :
    price (drag e d) (o ∘ e) = price d o := by
  have h (y : Y) : y ∈ starts (drag e d) (o ∘ e) ↔ e y ∈ starts d o := by
    simp only [mem_starts, outside, Function.comp_apply]
    simp [drag]
  unfold price
  congr 1
  apply card_bij (fun y _ => e y)
  · exact fun y => (h y).mp
  · exact fun _ _ _ _ a => e.injective a
  · intro x hx
    exact ⟨e.symm x, (h _).mpr (by simpa using hx), e.apply_symm_apply x⟩

/-- A read-only relabelling with both indices already available preserves
any cap on slots per owner and any total interface budget. Charging a
serial adapter instead adds its address work once. -/
theorem planBudget [Fintype I] (o : X → I) (slots fees work extra : ℕ)
    (h : ∀ i, (univ.filter fun x => o x = i).card ≤ slots)
    (b : price d o ≤ fees) :
    (∀ i, (univ.filter fun y => (o ∘ e) y = i).card ≤ slots) ∧
    (show SiteCover.Resources from (slots,price (drag e d) (o ∘ e),work + extra)) ≤
      SiteCover.serial (slots,fees,work) (0,0,extra) := by
  constructor
  · intro i
    exact (recount e (fun x => o x = i)).le.trans (h i)
  · rw [unchanged]
    exact ⟨le_max_left .., b, le_rfl⟩

end Incidence.OwnerCost

namespace Incidence.DiagonalShift

open OwnerCost

variable {n : ℕ} [NeZero n] {I W : Type}

/-- Add time to decode. The inverse uses precisely the existing cyclic owner. -/
def decode (n : ℕ) [NeZero n] : Site n ≃ Site n where
  toFun y := (y.1 + y.2, y.2)
  invFun x := (cyclic x, x.2)
  left_inv _ := Prod.ext (add_sub_cancel_right ..) rfl
  right_inv _ := Prod.ext (sub_add_cancel ..) rfl

/-- Vertical except at time zero and at a spatial reset. The second
component explicitly decreases off the two boundary sides. -/
theorem vertical (y : Site n) :
    (drag (decode n) prev y).1 = y.1 ∧
    (drag (decode n) prev y = y ↔ (y.1 + y.2).val = 0 ∨ y.2.val = 0) ∧
    (drag (decode n) prev y).2.val =
      if (y.1 + y.2).val = 0 then y.2.val else y.2.val - 1 := by
  refine ⟨(cyclic_same _).trans (add_sub_cancel_right ..), ?_⟩
  rw [outside]
  change (prev (y.1 + y.2, y.2) = (y.1 + y.2, y.2) ↔ _) ∧
    (prev (y.1 + y.2, y.2)).2.val = _
  simp only [prev]
  split
  · split <;> simp_all
  · simp only [Prod.ext_iff, Fin.ext_iff]
    split <;> omega

/-- Address change preserves the local slot cap for arbitrary owners. -/
theorem slots (o : Site n → I) : Fits (o ∘ decode n) ↔ Fits o := by
  unfold Fits cells
  simp only [Function.comp_apply]
  exact forall_congr' fun i => by rw [recount (decode n) (fun x => o x = i)]

/-- Reconstruct both the arbitrary input word and the hidden occurrence bit
from the local pull, reading each at the inverse address. -/
theorem restore (o : Site n → I) (v : Fin (2*n) → W) (tag : Site n → Bool) (x : Site n) :
    let D := cover (drag (decode n) prev) (o ∘ decode n)
    let p := (cover prev o).split (history v tag)
    let a := D.join ((cover prev o).pull D (parent (decode n) prev o) p)
    a.vertex () ((decode n).symm x) = v (path x) ∧
      a.occurrence () ((decode n).symm x) = (v (path x), tag x) := by
  dsimp only
  rw [SiteCover.naturality, recover]
  change v (path (decode n ((decode n).symm x))) = _ ∧
    (v (path (decode n ((decode n).symm x))), tag (decode n ((decode n).symm x))) = _
  rw [Equiv.apply_symm_apply]
  exact ⟨rfl,rfl⟩

end Incidence.DiagonalShift
