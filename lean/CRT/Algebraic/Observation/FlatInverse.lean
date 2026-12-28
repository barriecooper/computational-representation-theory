module

public import CRT.Algebraic.Observation.Saturated
public import CRT.Algebraic.Deformation.Lifting.TruncatedMultiplication

/-!
# Fixed-coordinate identity price

The unnormalised symmetric Fourier matrix spends one unit on the first
port and the reciprocal dimension on the second.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure
open Matrix BilinearTensor
variable {n k : ℕ}

/-- A flat symmetric first response. -/
def fourier (n : ℕ) : Sq n := of fun i j => root n ^ (i.val * j.val)

/-- The compensating second response. -/
def partner (n : ℕ) : Sq n :=
  of fun i j => root n ^ (i.val * (n-j.val)) / (n : ℂ)

private theorem dual (a : 0 < n) : fourier n * partner n = 1 := by
  apply Matrix.ext
  intro i j
  have e : n ∣ i.val+(n-j.val) ↔ i = j := by
    constructor
    · rintro ⟨l,h⟩
      have : l < 2 := by
        by_contra! v
        have := Nat.mul_le_mul_left n v
        omega
      interval_cases l <;> simp at h <;> omega
    · rintro rfl
      exact ⟨1,by omega⟩
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [fourier,partner,of_apply,← mul_div_assoc,← Finset.sum_div]
  have t (l : Fin n) : root n ^ (i.val*l.val) * root n ^ (l.val*(n-j.val)) =
      (root n ^ (i.val+(n-j.val))) ^ l.val := by
    rw [← pow_add,← pow_mul]
    congr 1
    ring
  simp only [t,root_sum _ _ a.ne',e]
  split
  · exact div_self (by exact_mod_cast a.ne')
  · exact zero_div _

/-- Factor the block through one copy of its active input space. -/
theorem flat (a : 0 < n) (e : n = 2*k) :
    Fits (fourier n) 1 (partner n) k ∧ Cap (fourier n) 1 ∧ Cap (partner n) (1/n) := by
  let F := fourier n
  let G := partner n
  have u : F.transpose = F := Matrix.ext fun i j => by
    simp only [transpose_apply,F,fourier,of_apply,Nat.mul_comm]
  have v : F * G = 1 := dual a
  have w : G.transpose * F = 1 := by
    simpa only [transpose_mul,u,transpose_one] using congrArg Matrix.transpose v
  refine ⟨⟨u,?_,?_⟩,?_,?_⟩
  · change G.transpose = G
    rw [← mul_one G.transpose,← v,← mul_assoc,w,one_mul]
  · let L : Matrix (Fin n ⊕ Fin n) (Fin n) ℂ := of (Sum.elim F (1 : Sq n))
    let R : Matrix (Fin n) (Fin n ⊕ Fin n) ℂ := of fun i => Sum.elim ((1 : Sq n) i) (G i)
    have b : block F 1 G = L * R := by
      rw [block,transpose_one]
      ext i j
      cases i <;> cases j
      · exact congrArg (fun M : Sq n => M _ _) (mul_one F).symm
      · exact congrArg (fun M : Sq n => M _ _) v.symm
      · exact congrArg (fun M : Sq n => M _ _) (one_mul (1 : Sq n)).symm
      · exact congrArg (fun M : Sq n => M _ _) (one_mul G).symm
    rw [b,← e]
    exact (rank_mul_le_left _ _).trans (by simpa using L.rank_le_card_width)
  · intro i j
    simp [fourier,norm_pow,root_norm]
  · intro i j
    simp [partner,norm_pow,root_norm]

/-- Exact entrywise switch for a saturated identity of any positive even size. -/
theorem identityPrice {δ P : ℝ} (a : 0 < n) (e : n = 2*k) (d : 0 < δ) :
    Buys (1 : Sq n) k δ P ↔ 1 ≤ (n : ℝ)*(δ*P) := by
  refine ⟨fun h => identityLower h e.ge a,fun h => ?_⟩
  obtain ⟨f,c,b⟩ := flat a e
  apply move (δ := 1) (P := 1/n) one_pos d _ ⟨_,_,f,c,b⟩
  rwa [one_mul,div_le_iff₀ (by positivity),mul_comm (δ*P)]

end Incidence.Pure
