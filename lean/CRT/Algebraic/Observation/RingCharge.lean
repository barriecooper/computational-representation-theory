module

public import CRT.Algebraic.Observation.RingPacket
public import CRT.Execution.Observers.EventObserver

/-!
# Pricing the radial selector

Read `charged` for simultaneous service and observed work, then
`overhead` for the comparison with every binary selector. The tariff
counts word arithmetic, one transfer per bit and unit physical actions.
It assumes supplied indices and provisioned ports.
-/

@[expose] public section

namespace Incidence.Access

open Finset Dirichlet
open scoped Classical

namespace Ring

variable {N C : ℕ}

/-- The wire trace retains the bit values and the motion trace counts increments. -/
inductive Action where
  | encode
  | bit (value : Bool)
  | decode
  | activate
  | plan
  | hop
  | read
  | emit

/-- Quotient, product and addition for packing. Each bit requires extraction,
shift, transmission, doubling and addition. Unpacking uses quotient, product,
clipping and remainder. Planning uses subtraction and minimum. -/
def price : Action → ℕ
  | .encode => 3
  | .bit _ => 5
  | .decode => 4
  | .plan => 2
  | _ => 1

/-- A passive counter using the execution observer interface. -/
abbrev meter : Instrumentation.EventObserver Action :=
  ⟨ℕ,0,fun a event => a + price event⟩

/-- Chronological charges for the packet and its chosen leg. -/
def actions (bits : List Bool) (moves : ℕ) : List Action :=
  [.encode] ++ bits.map Action.bit ++ [.decode,.activate,.plan] ++
    List.replicate moves .hop ++ [.read,.emit]

/-- Padding is charged even on an all-zero address. -/
theorem width (D n : ℕ) : (send D n).length = D := by
  induction D generalizing n <;> simp [send, *]

/-- Exact work including a read and output at movement zero. -/
theorem invoice (bits : List Bool) (moves a : ℕ) :
    (actions bits moves).foldl meter.observe a = a + 12 + 5*bits.length + moves := by
  have wire (bs : List Bool) (n : ℕ) :
      (bs.map Action.bit).foldl meter.observe n = n + 5*bs.length := by
    induction bs generalizing n with
    | nil => simp
    | cons b bs ih =>
      rw [List.map_cons,List.foldl_cons,ih,List.length_cons]
      change n + 5 + _ = _
      omega
  have walk (k n : ℕ) :
      (List.replicate k Action.hop).foldl meter.observe n = n + k := by
    induction k generalizing n with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ,List.foldl_cons,ih]
      change n + 1 + k = _
      omega
  simp only [actions,List.foldl_append,wire,walk,List.foldl_cons,List.foldl_nil]
  simp only [price]
  omega

/-- The very word and move count used by the reader give an observed
work cap. The live query remains available after port activation. -/
theorem charged (D r e : ℕ) (cap : (N/(r+e+1)+1)*(C+1) ≤ 2^D) (x : Cell N C) :
    let bits := send D (pack (r+e) x)
    let s := unpack N C (r+e) (receive bits)
    bits.length = D ∧ s ∈ starts N C (r+e) ∧
      Works (graph N C).gauge (travel Edge) {s} r 1 e x (serve r x s) ∧
      (actions bits (steps r s x)).foldl meter.observe 0 ≤ 12 + 5*D + r := by
  intro bits s
  obtain ⟨hs,h⟩ := execute D r e cap x
  have w : bits.length = D := width ..
  refine ⟨w,hs,h,?_⟩
  rw [invoice,w,zero_add]
  exact Nat.add_le_add_left (min_le_left ..) _

/-- With four sectors any successful D-bit binary service can be replaced
by the charged packet at a cost of at most three extra bits. -/
theorem overhead {D r b e : ℕ} (pos : 0 < b)
    (h : Binary (graph N 3).gauge (travel Edge) D r b e) :
    (N/(r+e+1)+1)*4 ≤ 2^(D+3) := by
  have z := wire pos h
  have t : N < (2^D*2)*(r+e+1) := by
    apply (Nat.lt_of_succ_le z).trans_le
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have k := (Nat.div_lt_iff_lt_mul (by omega : 0 < r+e+1)).mpr t
  rw [pow_add]
  omega

end Ring

end Incidence.Access
