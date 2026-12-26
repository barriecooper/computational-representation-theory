module

public import CRT.Representations.Feedback.CyclicSection

/-!
# Connectivity inside each reachable fibre

Start with Support, the absence of a nonconstant Boolean colouring
constant along retained links within a fibre. Use propagatePins before
any coverage or finiteness assumptions. Orientation is immaterial.
-/

@[expose] public section
namespace Incidence.ChargedRunner
variable {I S T L O C : Type} [AddMonoid C] {P : ChargedRunner S L O C}
  {Q : ChargedRunner T L O C} {r : I → T} {e : I → I → Bool}

/-- Constancy on linked roots that can both reach the specified state. -/
def Along (Q : ChargedRunner T L O C) (r : I → T) (e : I → I → Bool)
    (t : T) (c : I → Bool) :=
  ∀ i j, e i j = true → t ∈ Q.orbit (r i) → t ∈ Q.orbit (r j) → c i = c j

/-- Induced connectivity in cut form. Empty and singleton fibres pass. -/
def Support (Q : ChargedRunner T L O C) (r : I → T) (e : I → I → Bool) :=
  ∀ t c, Q.Along r e t c → ∀ i j, t ∈ Q.orbit (r i) → t ∈ Q.orbit (r j) → c i = c j

/-- Local coherence and support propagate endpoint agreement without
assuming every base state is covered. -/
theorem propagatePins (a : Q.Support r e) {f : S → T} (h : P.Hom Q f)
    (x : I → S) (p : ∀ i, f (x i) = r i)
    (k : ∀ i, P.CompatibleStarts f (x i) (x i))
    (b : ∀ i j, e i j = true → P.CompatibleStarts f (x i) (x j))
    (i j : I) : P.CompatibleStarts f (x i) (x j) := by
  classical
  intro u m v n eq
  let c := fun l => decide (u ∈ P.orbit (x l))
  have lift (l) : f u ∈ Q.orbit (r l) ↔ ∃ z ∈ P.orbit (x l), f z = f u := by
    rw [← p l,h.region]
  have d : Q.Along r e (f u) c := by
    intro l o link ml mo
    obtain ⟨z,hz,ez⟩ := (lift l).mp ml
    obtain ⟨w,hw,ew⟩ := (lift o).mp mo
    apply Bool.eq_iff_iff.mpr
    simp only [c,decide_eq_true_eq]
    constructor
    · intro g
      exact (b l o link _ g _ hw ew.symm).symm ▸ hw
    · intro g
      exact (b l o link _ hz _ g ez) ▸ hz
  have y := a _ c d i j ((lift i).mpr ⟨u,m,rfl⟩) ((lift j).mpr ⟨v,n,eq.symm⟩)
  have z : u ∈ P.orbit (x j) := by simpa [c,m] using y.symm
  exact k j _ z _ n eq

/-- The attachment-order running intersection certificate already
implies the cut criterion for its directed links. -/
theorem treeSupport (tree : Tables.Tree (fun i => Q.orbit (r i))
    (fun i j => e i j = true) Set.univ) : Q.Support r e := by
  intro t c a
  suffices h : ∀ i ∈ (Set.univ : Set I), ∀ j ∈ (Set.univ : Set I),
      t ∈ Q.orbit (r i) → t ∈ Q.orbit (r j) → c i = c j from
    fun i j => h i trivial j trivial
  generalize h : (Set.univ : Set I) = U at tree ⊢
  clear h
  induction tree with
  | root i =>
    intro j m k n _ _
    rw [show j = i from m,show k = i from n]
  | @attach U i j _ old _ link run ih =>
    have step (l) (m : l ∈ U) (u : t ∈ Q.orbit (r l)) (v : t ∈ Q.orbit (r j)) :
        c l = c j :=
      (ih l m i old u (run l m t u v)).trans (a i j link (run l m t u v) v)
    rintro l (rfl|m) o (rfl|n) u v
    · rfl
    · exact (step o n v u).symm
    · exact step l m u v
    exact ih l m o n u v

end Incidence.ChargedRunner
