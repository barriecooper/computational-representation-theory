module

public import Incidence.NativePost.PostNet

@[expose] public section

namespace NativePost.Net

open Incidence.BooleanCircuit

/-- Evaluate stored rows in order, appending exactly one Boolean per row. -/
def evalPrefix (N : Net m) (x : Fin m → Bool) : Nat → Array Bool
  | 0 => #[]
  | k + 1 =>
    let prior := evalPrefix N x k
    let row := N.rows[k]?.getD (.constant false)
    prior.push (row.eval x fun i => prior[i]?.getD false)

@[simp] theorem evalPrefix_size (N : Net m) (x : Fin m → Bool) (k : Nat) :
    (evalPrefix N x k).size = k := by
  induction k <;> simp_all [evalPrefix]

theorem evalPrefix_get (N : Net m) (x : Fin m → Bool) (k : Nat)
    (hk : k ≤ N.rows.size) (i : Nat) (hi : i < k) :
    (evalPrefix N x k)[i]'(by simpa using hi) = N.eval x i := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    have hp : k ≤ N.rows.size := by omega
    have hn : k < N.rows.size := by omega
    by_cases hl : i < k
    · simpa [evalPrefix, Array.getElem_push, hl] using ih hp i hl
    · have he : i = k := by omega
      subst i
      simp only [evalPrefix, Array.getElem_push, evalPrefix_size, Nat.lt_irrefl, dite_false,
        Array.getElem?_eq_getElem hn, Option.getD_some]
      rw [show N.eval x k = N.rows[k].eval x (N.eval x) from N.eval_row x ⟨k, hn⟩]
      apply Node.eval_congr
      intro j hj
      have h := N.earlier ⟨k, hn⟩ j hj
      have hv : j < (evalPrefix N x k).size := by simpa using h
      simp only [Array.getElem?_eq_getElem hv, Option.getD_some]
      exact ih hp j h

def assignment (N : Net m) (x : Fin m → Bool) : Fin N.rows.size → Bool :=
  let values := evalPrefix N x N.rows.size
  fun i => values[i.val]'(by simp [values])

theorem assignment_correct (N : Net m) (x : Fin m → Bool) (i : Fin N.rows.size) :
    N.assignment x i = N.eval x i :=
  evalPrefix_get N x N.rows.size le_rfl i i.isLt

#print axioms assignment
#print axioms assignment_correct

end NativePost.Net
