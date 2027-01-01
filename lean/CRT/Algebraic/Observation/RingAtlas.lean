module

public import CRT.Algebraic.Observation.ServiceWalk

/-!
# Concentric rings with a circular seam

Use C+1 sectors, fixed over the family. `radial` limits every ball
independently of angular strategy. The matching construction `locate`
uses quotient blocks, with no installation beyond the cutoff.
-/

@[expose] public section

namespace Incidence.Access

open Finset Dirichlet
open scoped Classical

namespace Ring

/-- First index is depth, second is angular sector. -/
abbrev Cell (N C : ℕ) := Fin (N+1) × Fin (C+1)

variable {N C : ℕ}

/-- Radial neighbours share a sector. Lateral neighbours include both
directions across the circular seam. A stationary step is harmless. -/
def Edge (x y : Cell N C) :=
  (x.2 = y.2 ∧ x.1.val ≤ y.1.val+1 ∧ y.1.val ≤ x.1.val+1) ∨
  (x.1 = y.1 ∧ ((x.2.val ≤ y.2.val+1 ∧ y.2.val ≤ x.2.val+1) ∨
    (x.2.val = 0 ∧ y.2.val = C) ∨ (y.2.val = 0 ∧ x.2.val = C)))

/-- The last and first sectors really are neighbours. -/
theorem wrap (t : Fin (N+1)) : Edge (t,Fin.last C) (t,0) :=
  .inr ⟨rfl,.inr (.inr ⟨rfl,rfl⟩)⟩

/-- There is no preferred orientation. -/
theorem sym (x y : Cell N C) (h : Edge x y) : Edge y x := by
  unfold Edge at *
  grind

/-- No sequence of angular shortcuts can evade the radial projection. -/
theorem radial {r : ℕ} {x y : Cell N C} (h : Walk Edge r x y) :
    x.1.val ≤ y.1.val+r ∧ y.1.val ≤ x.1.val+r := by
  induction h with
  | stay => omega
  | step a _ ih =>
    rcases a with ⟨_,u,v⟩|⟨eq,_⟩
    · omega
    · rw [eq]; omega

/-- Increasing one finite index while staying inside the supplied cutoff. -/
theorem along {L : ℕ} (f : Fin (L+1) → Cell N C)
    (next : ∀ a b : Fin (L+1), a.val+1 = b.val → Edge (f a) (f b))
    (i j : Fin (L+1)) (le : i.val ≤ j.val) :
    Walk Edge (j.val-i.val) (f i) (f j) := by
  generalize e : j.val-i.val = r
  induction r generalizing i with
  | zero =>
    have h : i = j := Fin.ext (by omega)
    rw [h]; exact .stay ..
  | succ r ih =>
    let a : Fin (L+1) := ⟨i.val+1,by omega⟩
    exact .step (next i a rfl) (ih a (by simp [a]; omega) (by simp [a]; omega))

/-- A segment of the path of constant angle. -/
theorem inward (i j : Fin (N+1)) (u : Fin (C+1)) (h : i.val ≤ j.val) :
    Walk Edge (j.val-i.val) (i,u) (j,u) :=
  along (fun t => (t,u)) (fun a b e => .inl ⟨rfl,by simp only; omega,by simp only; omega⟩)
    i j h

/-- Reach a sector along the ordinary angular chain and then descend. -/
theorem rootWalk (x : Cell N C) : Walk Edge (C+N) (0,0) x := by
  have a := along (fun u : Fin (C+1) => ((0 : Fin (N+1)),u))
    (fun i j e => .inr ⟨rfl,.inl ⟨by simp only; omega,by simp only; omega⟩⟩)
    0 x.2 (Nat.zero_le _)
  have b := inward 0 x.1 x.2 (Nat.zero_le _)
  exact (a.join b).more (by omega)

/-- The graph includes all angular shortcuts, even though the construction
uses only radial moves. -/
def graph (N C : ℕ) : Graph (Cell N C) where
  edge := Edge
  sym := sym
  paths x y := ⟨_,((rootWalk x).flip sym).join (rootWalk y)⟩

/-- Block number and sector, with a final possibly short block. -/
abbrev Key (N C R : ℕ) := Fin (N/(R+1)+1) × Fin (C+1)

/-- Decode the provisioned address of the first ring in this block. -/
def entry (R : ℕ) (k : Key N C R) : Cell N C :=
  (⟨k.1.val*(R+1),Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega)).mp
    (Nat.le_of_lt_succ k.1.isLt))⟩,k.2)

/-- One quotient of the supplied depth chooses the block. -/
def locate (R : ℕ) (x : Cell N C) : Key N C R :=
  (⟨x.1.val/(R+1),Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ x.1.isLt))⟩,x.2)

/-- The actual number of levels from the start is the remainder. -/
theorem offset (R : ℕ) (x : Cell N C) :
    (entry R (locate R x)).1.val + x.1.val % (R+1) = x.1.val := by
  change x.1.val/(R+1)*(R+1)+_ = _
  rw [Nat.mul_comm,Nat.div_add_mod]

/-- Shared installation at every block entrance, across all sectors. -/
def starts (N C R : ℕ) : Finset (Cell N C) := univ.image (entry (N := N) (C := C) R)

/-- Number of provisioned addresses, including the top ring. -/
theorem size (N C R : ℕ) : (starts N C R).card ≤ (N/(R+1)+1)*(C+1) :=
  card_image_le.trans (by simp [Key,Fintype.card_prod])

end Ring

end Incidence.Access
