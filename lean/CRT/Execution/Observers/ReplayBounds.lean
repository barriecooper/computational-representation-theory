module

public import CRT.Execution.Observers.Recompute

/-! # Work and storage bounds for replay

How much can a prepaid bank save when recomputation is allowed?
For a rooted network with decidable vertex equality, prove `valid P s a u t = true`
for the proposed plan. Apply `first_use` to an output missing from the initial
bank, or `volume` to the whole final bank. Both are necessary conditions.
Finding a plan under a peak limit is a separate search problem.
-/

@[expose] public section

namespace Incidence.RootedPorts.Replay
variable {V : Type} [DecidableEq V] {P : RootedPorts V} {s a t : Finset V} {u : Plan V}

/-- Before allocating a new final value, the machine holds all its parents.
Count any subset of distinct parents once each, even for repeated ports.
Adding the new value gives a lower bound on the peak before deletion and
on the size of the initial bank plus the number of instructions. -/
theorem first_use (h : valid P s a u t = true) {v : V} (out : v ∈ t) (fresh : v ∉ a)
    (d : Finset V) (parents : d ⊆ Finset.univ.image (P.operand v)) :
    d.card + 1 ≤ high a u ∧ d.card + 1 ≤ a.card + u.length := by
  induction u generalizing a with
  | nil =>
    simp [valid] at h
    exact False.elim (fresh (h.symm ▸ out))
  | cons x xs ih =>
    obtain ⟨w,c⟩ := x
    rw [valid,Bool.and_eq_true] at h
    obtain ⟨_,_,inputs,sub,_⟩ := of_decide_eq_true h.1
    rw [high,List.length_cons]
    by_cases eq : v = w
    · subst w
      have bound : d ⊆ a := by
        intro i hi
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (parents hi)
        exact inputs j
      have := Finset.card_le_card bound
      omega
    have l := ih h.2 (fun hv => fresh ((Finset.mem_insert.mp (sub hv)).resolve_left eq))
    have := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    omega

/-- Each instruction adds at most one value. The exact final bank fits
within the initial size plus work and within the larger of the initial
size and allocation peak. An empty plan can retain a nonempty bank. -/
theorem volume (h : valid P s a u t = true) :
    t.card ≤ a.card + u.length ∧ t.card ≤ max a.card (high a u) := by
  induction u generalizing a with
  | nil => simp [valid] at h; simp [h,high]
  | cons x xs ih =>
    obtain ⟨w,c⟩ := x
    rw [valid,Bool.and_eq_true] at h
    have l := ih h.2
    have := (Finset.card_le_card (of_decide_eq_true h.1).2.2.2.1).trans
      (Finset.card_insert_le _ _)
    rw [high,List.length_cons]
    omega

end Incidence.RootedPorts.Replay
