module

public import CRT.Algebraic.Observation.ChoiceRisk

/-!
# Implementing an ideal allocation with paid bits

`realise` is the converse to Choice.grid at a single visible history.
Use it independently on each reached cell. It gives an implementation
price, without claiming that a full tape is the cheapest implementation.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Fair
open Finset
open scoped Classical

namespace Choice

variable {A : Type} {d : ℕ}

/-- Read all d bits then look up whether to buy. Both terminal decoders
are specified in advance. -/
def lookup (stop : A) (buyTable : Bool → A) :
    (d : ℕ) → (Tape d → Bool) → Choice A d
  | 0, f => if f (fun _ => false) then .buy buyTable else .quit stop
  | k+1, f => .toss (lookup stop buyTable k (fun u => f (pushBit true u)))
      (lookup stop buyTable k (fun u => f (pushBit false u)))

/-- The chosen leaf decodes the specified branch on each tape. -/
theorem lookupPath (stop : A) (buyTable : Bool → A) (f : Tape d → Bool) (u : Tape d)
    (b : Bool) :
    let C := lookup stop buyTable d f
    C.bits u = d ∧ C.use u = (if f u then 1 else 0) ∧
      C.out u b = (if f u then buyTable b else stop) := by
  induction d with
  | zero =>
    rw [Subsingleton.elim u (fun _ => false)]
    simp only [lookup]
    split <;> exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    have e : pushBit (u 0) (Fin.tail u) = u := Fin.cons_self_tail u
    cases h : u 0 <;> rw [h] at e
    · simpa [lookup,bits,use,out,h,e,Nat.add_comm 1] using
        ih (fun v => f (pushBit false v)) (Fin.tail u)
    · simpa [lookup,bits,use,out,h,e,Nat.add_comm 1] using
        ih (fun v => f (pushBit true v)) (Fin.tail u)

/-- Every feasible binary grid point is attained at the indicated paid
depth. A shorter expected length may be possible with early stopping. -/
theorem realise (stop : A) (buyTable : Bool → A) (k : ℕ) (ok : k ≤ 2^d) :
    ∃ P : Choice A d, P.frequency = (k : ℝ)/2^d ∧ P.coins = d ∧
      ∀ u b, P.out u b = if P.use u = 1 then buyTable b else stop := by
  obtain ⟨C,_,hc⟩ := exists_subset_card_eq (s := (univ : Finset (Tape d)))
    (show k ≤ (univ : Finset (Tape d)).card by simpa [size] using ok)
  let f := fun u => decide (u ∈ C)
  let P := lookup stop buyTable d f
  have path (u : Tape d) (b : Bool) := lookupPath stop buyTable f u b
  have e : (univ.filter fun u => P.use u = 1) = C := by
    ext u
    simp [P,(path u false).2.1,f]
  refine ⟨P,by rw [grid,e,hc],?_,?_⟩
  · unfold coins P
    simp only [fun u => (path u false).1,flat]
  · intro u b
    simp [P,(path u b).2.1,(path u b).2.2]

end Choice

end Incidence.Transcript.Fair
