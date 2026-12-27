module

public import CRT.Algebraic.Deformation.Lifting.NodeData
public import CRT.Algebraic.Deformation.Lifting.TwoNodes

/-!
# Exact decisions for actual product readings
The polynomial and square guarantees agree for the same decoder. Use nodeBox
or nodeBall for row tests, and distinct for the singular case.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Noisy
open Matrix Polynomial
open scoped ComplexConjugate
variable {n : ℕ} {z : Fin n → ℂ} {H L δ : ℝ} {E : (Fin n → ℂ) → Prop}

/-- Both directions preserve every observation and target, without changing the decoder. -/
theorem bridge (hn : 2 ≤ n) (hp : 0 ≤ H) {F} :
    Risk z H E F L ↔ SquareRisk (nodeMatrix z) (high z) (Box H) E F L := by
  constructor
  · intro f x h a e b k
    obtain ⟨p,hp',u,v⟩ := realise hn hp x h a
    have t := f p hp' e b k
    simp_rw [splitEval (z := z) hn p hp'.1,u,v] at t
    exact t
  intro f p a e b k
  simp_rw [splitEval (z := z) hn p a.1]
  exact f _ _ (fun i => a.2 (n+i.val) (by omega)) _ b k

/-- Finite accuracy forces distinct nodes whenever exact readings are allowed.
A repeated sample cannot replace a missing direction. -/
theorem distinct (hn : 2 ≤ n) (hp : 0 ≤ H) (zero : E 0) (f : Possible z H E L) :
    Function.Injective z := by
  obtain ⟨F,t⟩ := f
  have g : SquareRisk (nodeMatrix z) (high z) (Box H) (Box 0) F L := by
    intro c h a e b
    have w : e = 0 := funext fun i => norm_le_zero_iff.mp (b i)
    subst e
    exact (bridge hn hp).mp t c h a _ zero
  apply (nodeUnit hn).mp
  exact necessaryUnit (zeroTest g (fun h a i => by simpa using a i)
    (fun e b i => by simpa using b i)) (fun i => by simpa using hp) (by intro i;simp)

/-- Row price for a common tail cap and independent reading caps. -/
def price (z : Fin n → ℂ) (H : ℝ) (b : Fin n → ℝ) (k : Fin n) :=
  boxCost (fun _ => H) (((nodeMatrix z)⁻¹ * high z) k) + boxCost b ((nodeMatrix z)⁻¹ k)

/-- Exact arbitrary-node box decision, allowing heterogeneous sample caps. -/
theorem nodeBox (hn : 2 ≤ n) (hp : 0 ≤ H) {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i)
    (inj : Function.Injective z) :
    Possible z H (Caps b) L ↔ ∀ k, price z H b k ≤ L := by
  unfold Possible
  simp_rw [bridge hn hp]
  exact squareDecision ((nodeUnit hn).mpr inj) (fun h a i => by simpa using a i)
    (fun e a i => by simpa using a i) (fun _ => boxSharp (fun _ => hp) _)
    (fun _ => boxSharp hb _)

/-- Exact aggregate decision. Only the noise term changes. -/
theorem nodeBall (hn : 2 ≤ n) (hp : 0 ≤ H) (hd : 0 ≤ δ) (inj : Function.Injective z) :
    Possible z H (Ball δ) L ↔ ∀ k,
      boxCost (fun _ => H) (((nodeMatrix z)⁻¹ * high z) k) +
        ballCost δ ((nodeMatrix z)⁻¹ k) ≤ L := by
  unfold Possible
  simp_rw [bridge hn hp]
  exact squareDecision ((nodeUnit hn).mpr inj) (fun h a i => by simpa using a i)
    (fun e a => by simpa [Ball] using a) (fun _ => boxSharp (fun _ => hp) _)
    (fun _ => ballSharp hd _)

/-- The row test recovers the corrected two-node value including the nuisance slope. -/
theorem pairRows {z : Fin 2 → ℂ} {r : ℝ} (hr : 0 < r) (hp : 0 ≤ H) (hd : 0 ≤ δ)
    (circle : ∀ i, ‖z i‖ = r) (inj : Function.Injective z) :
    (∀ k, price z H (fun _ => δ) k ≤ L) ↔ pairLoss z H δ r ≤ L :=
  (nodeBox le_rfl hp (fun _ => hd) inj).symm.trans
    (pairMinimax hr hp hd circle (inj.ne (by decide)))

/-- The same test on the cyclic grid gives exactly the two-branch envelope. -/
theorem gridRows {r : ℝ} (hn : 2 ≤ n) (hr : 0 < r) (hu : r ≤ 1)
    (hp : 0 ≤ H) (hd : 0 ≤ δ) :
    (∀ k : Fin n, price (grid r) H (fun _ => δ) k ≤ L) ↔ envelope n H δ r ≤ L := by
  have p := minimax (L := L) hn hr hu hd hp (box_noise n δ)
  have i := distinct hn hp (E := Box δ) (fun j => by simpa using hd)
    ((minimax hn hr hu hd hp (box_noise n δ)).mpr le_rfl)
  exact (nodeBox hn hp (fun _ => hd) i).symm.trans p

end Incidence.BilinearTensor.Noisy
