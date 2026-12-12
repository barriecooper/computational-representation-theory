module

public import CRT.Algebraic.Affine.CycleHarmonic

@[expose] public section

namespace Incidence.AffineGraph

open scoped BigOperators

noncomputable section

def openPath (n : ℕ) : Graph (Fin (n+1)) (Fin n) := ⟨Fin.castSucc,Fin.succ⟩

theorem openPath_sum (n : ℕ) (u : Fin (n+1) → ℝ) :
    ∑ i, (openPath n).deltaOver u i = u (Fin.last n)-u 0 := by
  have h := Cycle.total_delta n u
  change (∑ i : Fin n, (openPath n).deltaOver u i) + (u 0-u (Fin.last n)) = 0 at h
  linarith

def pathIntegral {n : ℕ} (x : ℝ) (e : Fin n → ℝ) (j : Fin (n+1)) : ℝ :=
  x + Cycle.potential n (Sum.elim e (fun _ => 0)) j

theorem pathIntegral_start {n : ℕ} (x : ℝ) (e : Fin n → ℝ) :
    pathIntegral x e 0 = x := add_zero _

theorem pathIntegral_end {n : ℕ} (x : ℝ) (e : Fin n → ℝ) :
    pathIntegral x e (Fin.last n) = x + ∑ i, e i := by
  rw [pathIntegral, Cycle.potential_last]
  rfl

theorem pathIntegral_delta {n : ℕ} (x : ℝ) (e : Fin n → ℝ) :
    (openPath n).deltaOver (pathIntegral x e) = e := by
  funext i
  have h := Cycle.potential_path n (Sum.elim e (fun _ => (0 : ℝ))) i
  change Cycle.potential n _ i.succ-Cycle.potential n _ i.castSucc = e i at h
  change x + Cycle.potential n _ i.succ - (x + Cycle.potential n _ i.castSucc) = e i
  linarith

def seriesLength {n : ℕ} (l : Fin n → ℝ) : ℝ := ∑ j, l j

def pathExtension {n : ℕ} (l : Fin n → ℝ) (x z : ℝ) : Fin (n+1) → ℝ :=
  pathIntegral x (fun i => ((z-x)/seriesLength l)*l i)

theorem seriesLength_pos {n : ℕ} (l : Fin (n+1) → ℝ) (hl : ∀ i, 0 < l i) :
    0 < seriesLength l :=
  Finset.sum_pos (fun i _ => hl i) Finset.univ_nonempty

theorem pathExtension_endpoints {n : ℕ} (l : Fin (n+1) → ℝ) (hl : ∀ i, 0 < l i) (x z : ℝ) :
    pathExtension l x z 0 = x ∧ pathExtension l x z (Fin.last (n+1)) = z := by
  refine ⟨pathIntegral_start _ _,?_⟩
  rw [pathExtension, pathIntegral_end, ← Finset.mul_sum]
  change x + (z-x)/seriesLength l*seriesLength l = z
  rw [div_mul_cancel₀ _ (seriesLength_pos l hl).ne']
  ring

/-- Arbitrary positive series lengths yield exact energy reduction and an
explicit potential with the prescribed boundary values. -/
theorem pathExtension_energy {n : ℕ} (l : Fin (n+1) → ℝ) (hl : ∀ i, 0 < l i)
    (x z : ℝ) (u : Fin (n+2) → ℝ) (hx : u 0 = x) (hz : u (Fin.last (n+1)) = z) :
    (openPath (n+1)).energy (fun i => (l i)⁻¹) u =
      (z-x)^2 / seriesLength l +
        (openPath (n+1)).energy (fun i => (l i)⁻¹) (u-pathExtension l x z) := by
  let D := (openPath (n+1)).deltaOver (R := ℝ)
  let w := fun i => (l i)⁻¹
  let e := D (pathExtension l x z)
  let r := D (u-pathExtension l x z)
  have hs : ∑ i, r i = 0 := by
    rw [openPath_sum]
    obtain ⟨ha,hb⟩ := pathExtension_endpoints l hl x z
    change u (Fin.last (n+1)) - pathExtension l x z (Fin.last (n+1)) -
      (u 0-pathExtension l x z 0) = 0
    rw [hx,hz,ha,hb,sub_self,sub_self,sub_self]
  have he : e = fun i => ((z-x)/seriesLength l)*l i := pathIntegral_delta _ _
  have hp (y : Fin (n+1) → ℝ) :
      pairing w e y = ((z-x)/seriesLength l) * ∑ i, y i := by
    rw [he,Finset.mul_sum]
    unfold pairing
    apply Finset.sum_congr rfl
    intro i _
    have hh := (hl i).ne'
    dsimp [w]
    field_simp
  have ho : pairing w e r = 0 := by rw [hp,hs,mul_zero]
  have hsum : (∑ i, e i) = z-x := by
    rw [he, ← Finset.mul_sum]
    exact div_mul_cancel₀ _ (seriesLength_pos l hl).ne'
  have h : e+r = D u := by
    dsimp [r,e]
    rw [map_sub]
    abel
  have hp' := pairing_pythagoras w e r ho
  rw [h, hp, hsum] at hp'
  change pairing w (D u) (D u) = (z-x)^2/seriesLength l + pairing w r r
  rw [hp']
  ring

theorem pathExtension_optimal {n : ℕ} (l : Fin (n+1) → ℝ) (hl : ∀ i, 0 < l i)
    (x z : ℝ) (u : Fin (n+2) → ℝ) (hx : u 0 = x) (hz : u (Fin.last (n+1)) = z) :
    (z-x)^2 / seriesLength l ≤ (openPath (n+1)).energy (fun i => (l i)⁻¹) u := by
  rw [pathExtension_energy l hl x z u hx hz]
  exact le_add_of_nonneg_right (pairing_nonneg _ _ (fun i => inv_nonneg.mpr (hl i).le))

theorem pathExtension_attains {n : ℕ} (l : Fin (n+1) → ℝ) (hl : ∀ i, 0 < l i) (x z : ℝ) :
    (openPath (n+1)).energy (fun i => (l i)⁻¹) (pathExtension l x z) =
      (z-x)^2 / seriesLength l := by
  obtain ⟨hx,hz⟩ := pathExtension_endpoints l hl x z
  rw [pathExtension_energy l hl x z _ hx hz, sub_self]
  simp [Graph.energy,pairing]

end

end Incidence.AffineGraph
