module

public import CRT.Algebraic.Observation.BinaryService

/-!
# A bit packet and an executable radial route

Send the quotient block and angular index as a single fixed-width little-endian
address. The decoder sees just the packet and public parameters before it opens
the port. Use arrive and execute for movement and return value.
-/

@[expose] public section

namespace Incidence.Access

open Finset Dirichlet
open scoped Classical

namespace Ring

variable {N C : ℕ}

/-- Emit exactly D bits, padding with zeros. -/
def send : ℕ → ℕ → List Bool
  | 0, _ => []
  | d+1, n => decide (n%2 = 1) :: send d (n/2)

/-- Accumulate the word from its most significant end. -/
def receive : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * receive bs

/-- Truncation loses nothing within the wire bound. -/
theorem receive_send (D n : ℕ) (h : n < 2^D) :
    receive (send D n) = n := by
  induction D generalizing n with
  | zero => simp only [pow_zero] at h; simp [send,receive,show n = 0 by omega]
  | succ d ih =>
    rw [pow_succ] at h
    rw [send,receive,ih _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr h)]
    simp only [decide_eq_true_eq]
    split <;> omega

/-- A dense index for the quotient block and the sector. -/
def pack (R : ℕ) (x : Cell N C) := x.1.val / (R+1) * (C+1) + x.2.val

/-- Unpack the two fields. Clip malformed block numbers at the cutoff. -/
def unpack (N C R n : ℕ) : Cell N C :=
  (⟨min (n/(C+1)*(R+1)) N,Nat.lt_succ_of_le (min_le_right ..)⟩,
   ⟨n%(C+1),Nat.mod_lt _ (by omega)⟩)

/-- Every transmitted key is in the provisioned range. -/
theorem fits (R : ℕ) (x : Cell N C) :
    pack R x < (N/(R+1)+1)*(C+1) := by
  have h : x.1.val/(R+1) ≤ N/(R+1) := Nat.div_le_div_right (Nat.le_of_lt_succ x.1.isLt)
  have a := Nat.mul_le_mul_right (C+1) h
  unfold pack
  rw [Nat.succ_mul]
  omega

/-- The initialisation computed from the transmitted word is correct. -/
theorem openPort {D R : ℕ} (cap : (N/(R+1)+1)*(C+1) ≤ 2^D) (x : Cell N C) :
    unpack N C R (receive (send D (pack R x))) = entry R (locate R x) := by
  rw [receive_send _ _ ((fits R x).trans_le cap)]
  have a : pack R x / (C+1) = x.1.val/(R+1) := by
    apply Nat.div_eq_of_lt_le
    · exact Nat.le_add_right ..
    · unfold pack
      rw [Nat.succ_mul]
      omega
  have b := Nat.mod_add_div (pack R x) (C+1)
  rw [a,Nat.mul_comm (C+1)] at b
  have c := (entry R (locate R x)).1.isLt
  change x.1.val / (R+1)*(R+1) < N+1 at c
  apply Prod.ext <;> apply Fin.ext
  · simp only [unpack,entry,locate,a]
    omega
  · simp only [unpack,entry,locate]
    unfold pack at *
    omega

/-- Steps remaining after the decoder has opened the starting address. -/
def steps (r : ℕ) (s x : Cell N C) := min r (x.1.val - s.1.val)

/-- The physical cursor after j successive inward increments. -/
def cursor (s : Cell N C) (j : ℕ) : Cell N C :=
  (⟨min (s.1.val+j) N,Nat.lt_succ_of_le (min_le_right ..)⟩,s.2)

/-- The cursor starts at the installed key and each increment is a legal edge. -/
theorem increments (s : Cell N C) (j : ℕ) :
    cursor s 0 = s ∧ Edge (cursor s j) (cursor s (j+1)) := by
  constructor
  · exact Prod.ext (Fin.ext (by simp only [cursor]; omega)) rfl
  · exact .inl ⟨rfl,by simp only [cursor]; omega,by simp only [cursor]; omega⟩

/-- No clipping or hidden shortcut is needed on the chosen leg. -/
theorem arrive (r e : ℕ) (x : Cell N C) :
    let s := entry (r+e) (locate (r+e) x)
    cursor s (steps r s x) = sample r e x ∧
      Walk Edge (steps r s x) s (sample r e x) := by
  intro s
  have a : s.1.val + x.1.val%(r+e+1) = x.1.val := offset _ _
  have b : (sample r e x).1.val = min x.1.val (s.1.val+r) := rfl
  constructor
  · apply Prod.ext _ (by rfl)
    apply Fin.ext
    change min (s.1.val + min r (x.1.val-s.1.val)) N = _
    omega
  · exact (inward s.1 (sample r e x).1 x.2 (by omega)).more (by unfold steps; omega)

/-- After selection, a single excursion and an identity decoder. -/
def serve (r : ℕ) (x s : Cell N C) :=
  copyAt s (cursor s (steps r s x)) (steps r s x)

/-- On every graph-Lipschitz field the decoded start, actual paid movement,
single sample and returned answer meet the requested caps. -/
theorem execute (D r e : ℕ) (cap : (N/(r+e+1)+1)*(C+1) ≤ 2^D) (x : Cell N C) :
    let s := unpack N C (r+e) (receive (send D (pack (r+e) x)))
    s ∈ starts N C (r+e) ∧
      Works (graph N C).gauge (travel Edge) {s} r 1 e x (serve r x s) := by
  dsimp only
  rw [openPort cap]
  let s := entry (r+e) (locate (r+e) x)
  obtain ⟨hs,_,last,_⟩ := route r e x
  obtain ⟨arr,leg⟩ := arrive r e x
  refine ⟨hs,fun f hf => ?_⟩
  have err := (hf (sample r e x) x).trans (show
      ((graph N C).length (sample r e x) x : ℝ) ≤ e by
        exact_mod_cast ((graph N C).near _ _ _).mpr last)
  have small : steps r s x ≤ r := min_le_left ..
  simp only [serve,copyAt,Reader.reads,Reader.run,answer,travel,List.map_cons,
    List.map_nil,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]
  simpa [arr,leg,s] using And.intro small err

end Ring

end Incidence.Access
