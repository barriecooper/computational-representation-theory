module

public import CRT.Representations.Feedback.TreeWeight

/-!
# Exchanging residual links
Ground the visited set at false. A minimal set of equality constraints
forcing the next label contains a crossing. Once the label is grounded,
that crossing is redundant by Boolean superposition.
-/

@[expose] public section
namespace Incidence.Prim
open ChargedRunner
variable {I : Type} [DecidableEq I]

/-- Colourings grounded on J and constant along the remaining links. -/
def Fixed (J : Finset I) (E : Finset (I × I)) (c : I → Bool) :=
  (∀ i ∈ J, c i = false) ∧ ∀ p ∈ E, c p.1 = c p.2

/-- Residual links connect every vertex to the grounded set. -/
def Complete (J : Finset I) (E : Finset (I × I)) :=
  ∀ c, Fixed J E c → ∀ i, c i = false

/-- Either orientation is admissible in the competing tree. -/
def Cross (J : Finset I) (p : I × I) :=
  (p.1 ∈ J ∧ p.2 ∉ J) ∨ (p.2 ∈ J ∧ p.1 ∉ J)

omit [DecidableEq I] in
private theorem force {J : Finset I} {E : Finset (I × I)} {j : I}
    (h : ∀ c, Fixed J E c → c j = false) (n : j ∉ J) : ∃ p ∈ E, Cross J p := by
  classical
  by_contra! bad
  have a := h (fun x => decide (x ∉ J)) ⟨by simp,by
    intro p m
    have := bad p m
    simp only [Cross] at this
    simp
    tauto⟩
  simp [n] at a

/-- Remove one crossing constraint while grounding any prescribed new vertex. -/
theorem exchange {J : Finset I} {E : Finset (I × I)} {j : I}
    (h : Complete J E) (n : j ∉ J) :
    ∃ p ∈ E, Cross J p ∧ Complete (insert j J) (E.erase p) := by
  classical
  let F := fun D => ∀ c, Fixed J D c → c j = false
  let pool := E.powerset.filter F
  have mem (D) : D ∈ pool ↔ D ⊆ E ∧ F D := by simp [pool]
  obtain ⟨D,m,minimal⟩ := pool.exists_min_image Finset.card
    ⟨E,(mem E).mpr ⟨by exact fun _ a => a,fun c a => h c a j⟩⟩
  obtain ⟨sub,f⟩ := (mem D).mp m
  obtain ⟨p,u,v⟩ := force f n
  have bad : ¬ F (D.erase p) := fun a =>
    (Finset.card_erase_lt_of_mem u).not_ge
      (minimal _ ((mem _).mpr ⟨(Finset.erase_subset _ _).trans sub,a⟩))
  unfold F at bad
  push Not at bad
  obtain ⟨b,bf,bj⟩ := bad
  have bp : b p.1 ≠ b p.2 := by
    intro eq
    apply bj
    apply f
    refine ⟨bf.1,fun q w => ?_⟩
    by_cases e : q = p
    · exact e.symm ▸ eq
    exact bf.2 q (Finset.mem_erase.mpr ⟨e,w⟩)
  refine ⟨p,sub u,v,fun c a => h c ⟨fun i w => a.1 i (by simp [w]),fun q w => ?_⟩⟩
  by_cases e : q = p
  · subst q
    by_contra ne
    apply bj
    have z := f (fun x => xor (b x) (c x)) ⟨by
      intro i l
      simp [bf.1 i l,a.1 i (by simp [l])],by
      intro q l
      by_cases d : q = p
      · subst q
        cases B : b p.1 <;> cases C : c p.1 <;>
          cases A : b p.2 <;> cases H : c p.2 <;> simp_all
      simp only [bf.2 q (Finset.mem_erase.mpr ⟨d,l⟩),
        a.2 q (Finset.mem_erase.mpr ⟨d,sub l⟩)]⟩
    simpa [a.1 j (by simp)] using z
  exact a.2 q (Finset.mem_erase.mpr ⟨e,w⟩)
end Incidence.Prim
