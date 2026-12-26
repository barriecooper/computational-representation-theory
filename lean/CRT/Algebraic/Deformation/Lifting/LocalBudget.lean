module

public import CRT.Algebraic.Deformation.Lifting.BlockPrograms

/-! Restriction and recombination at the regular lower bound. Exact and
border versions use the same fixed splittings and regular direction. -/

@[expose] public section

namespace Incidence.BilinearTensor

open Matrix Module ProductWitnessTangent ProjectiveProductPrograms Filter Topology
noncomputable section

variable {n m k t s : ℕ} {ι : Type} [Fintype ι] {limit : Bool}

/-- Write the contraction as a weighted sum in matrix space. -/
theorem mix_as_sum (X : Fin k → Sq n) (b : Fin k → ℂ) :
    mixedContraction X b = ∑ i, b i • X i := by
  ext x y
  simp [mixedContraction,Matrix.sum_apply]

/-- The same regular combination becomes the identity after normalization. -/
theorem chart_unit (T : Tensor n n k) (b : Fin k → ℂ)
    (hb : IsUnit (mixedContraction T b).det) : mixedContraction (chart b T) b = 1 := by
  rw [mix_as_sum]
  simp only [chart,← Matrix.mul_smul,← Matrix.mul_sum]
  rw [← mix_as_sum (fun i => slice T i) b]
  exact nonsing_inv_mul _ hb

/-- Compression preserves an identity combination. -/
theorem Block.unit {e : Sq n} (B : Block e m) (X : Fin k → Sq n) (b : Fin k → ℂ)
    (hx : mixedContraction X b = 1) : mixedContraction (B.restrict X) b = 1 := by
  rw [mix_as_sum] at hx ⊢
  have h := congrArg (fun M : Sq n => B.K * M * B.J) hx
  unfold Block.restrict
  simpa only [Matrix.mul_sum,Matrix.mul_smul,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_one,B.kj] using h

/-- The local test includes even rank and uses arbitrary fixed coordinates
on the image. The same regular direction gives the matching lower bound. -/
def LocalBudget (limit : Bool) (X : Fin k → Sq n) (e : Sq n) : Prop :=
  ∃ s, e.rank = s+s ∧ ∀ B : Block e (s+s), B.restrict X ∈ budget limit (s+s) k s

/-- One coordinate system suffices. Transport between two splittings
uses fixed maps, including when the image is zero. -/
theorem local_of_one_block {X : Fin k → Sq n} {e : Sq n} (B : Block e (s+s))
    (h : B.restrict X ∈ budget limit (s+s) k s) : LocalBudget limit X e := by
  refine ⟨s,B.rank,fun C => ?_⟩
  have eq (i) : (C.K * B.J) * slice (B.restrict X) i * (B.K * C.J) = C.restrict X i := by
    change (C.K * B.J) * (B.K * X i * B.J) * (B.K * C.J) = C.K * X i * C.J
    rw [← Matrix.mul_assoc (C.K * B.J) _ B.J,← Matrix.mul_assoc (C.K * B.J) B.K,Matrix.mul_assoc C.K B.J,
      B.jk,C.k_left,Matrix.mul_assoc,← Matrix.mul_assoc B.J,B.jk,C.j_right]
  have hh := transport_budget (C.K * B.J) (B.K * C.J) h
  simp only [eq] at hh
  exact hh

/-- On an image with an identity combination the local budget is minimal. -/
theorem local_minimum {X : Fin k → Sq n} {e : Sq n} (h : LocalBudget limit X e)
    (B : Block e (s+s)) (b : Fin k → ℂ) (hb : mixedContraction X b = 1) :
    IsLeast {r | B.restrict X ∈ budget limit (s+s) k r} s := by
  obtain ⟨r,hr,hw⟩ := h
  have he := B.rank
  have : r = s := by omega
  subst r
  exact ⟨hw B,fun _ h' => regular_budget_lower _ b (by rw [B.unit X b hb]; simp)
    (budget.border h')⟩

variable {T : Tensor (t+t) (t+t) k} {b : Fin k → ℂ}

theorem budget_chart (hb : IsUnit (mixedContraction T b).det)
    (ht : T ∈ budget limit (t+t) k t) :
    chart b T ∈ (if limit then closure {Y | Nonempty (PairedChart Y t)}
      else {Y | Nonempty (PairedChart Y t)}) := by
  cases limit
  · obtain ⟨U,V,w,h₁,h₂,h₃⟩ := (exact_regular_iff T b hb).mp ht
    exact ⟨⟨U,V,h₁,h₂,w,h₃⟩⟩
  · exact border_chart T b hb ht

/-- Restriction at the sharp regular budget, without a dimension hypothesis
on the generated algebra or a hypothesis on the chosen diagonalizers. -/
theorem restrict_budget (hb : IsUnit (mixedContraction T b).det)
    (ht : T ∈ budget limit (t+t) k t) (e : Sq (t+t))
    (hm : e ∈ joint (chart b T)) (he : e*e=e) :
    LocalBudget limit (chart b T) e := by
  have aux : ∃ s, e.rank = s+s ∧ ∀ {m : ℕ} (K : Matrix (Fin m) (Fin (t+t)) ℂ)
      (J : Matrix (Fin (t+t)) (Fin m) ℂ),
      (fun i => K * (e * chart b T i) * J) ∈ budget limit m k s := by
    cases limit
    · have h : Nonempty (PairedChart (chart b T) t) := budget_chart hb ht
      exact h.some.projector e hm he
    · exact local_pairs (border_chart T b hb ht) e hm he
  obtain ⟨s,hs,hw⟩ := aux
  refine ⟨s,hs,fun B => ?_⟩
  have h := hw B.K B.J
  simp only [← Matrix.mul_assoc,B.k_left] at h
  exact h

theorem local_extend {X : Fin k → Sq n} {e : Sq n} (h : LocalBudget limit X e)
    (he : e*e=e) (hc : ∀ j, X j * e = e * X j) :
    (fun j => e * X j) ∈ budget limit n k (e.rank/2) := by
  obtain ⟨s,hs,hw⟩ := h
  obtain ⟨B⟩ := block_exists he hs
  have eq (j) : B.J * slice (B.restrict X) j * B.K = e * X j := by
    change B.J * (B.K * X j * B.J) * B.K = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,B.jk,Matrix.mul_assoc,
      B.jk,Matrix.mul_assoc,hc,← Matrix.mul_assoc,he]
  rw [show e.rank/2 = s by omega]
  simpa only [eq] using transport_budget B.J B.K (hw B)

/-- For a resolution by central algebra idempotents the minimal regular
budget is local, both exactly and in closure. Orthogonality need not be
supplied separately. Commutation prevents discarded cross-block maps. -/
theorem budget_iff_blocks (hb : IsUnit (mixedContraction T b).det)
    (E : ι → Sq (t+t)) (hm : ∀ i, E i ∈ joint (chart b T))
    (he : ∀ i, E i * E i = E i) (hs : ∑ i, E i = 1)
    (hc : ∀ i j, chart b T j * E i = E i * chart b T j) :
    T ∈ budget limit (t+t) k t ↔ ∀ i, LocalBudget limit (chart b T) (E i) := by
  refine ⟨fun ht i => restrict_budget hb ht _ (hm i) (he i),fun h => ?_⟩
  have hr : ∑ i, (E i).rank = t+t := by
    have ha := congrArg Matrix.trace hs
    rw [trace_sum,trace_one,Fintype.card_fin] at ha
    simp only [fun i => projection_rank (E i) (he i)] at ha
    exact_mod_cast ha
  have ht : ∑ i, (E i).rank / 2 = t := by
    have hd : ∀ i, (E i).rank = (E i).rank / 2 + (E i).rank / 2 := by
      intro i
      obtain ⟨s,h',_⟩ := h i
      omega
    have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hd i)
    rw [Finset.sum_add_distrib,hr] at hh
    omega
  have hsum := sum_budget (fun i j => E i * chart b T j) _
    (fun i => local_extend (h i) (he i) (hc i))
  simp only [← Matrix.sum_mul,hs,Matrix.one_mul,ht] at hsum
  have ha := transport_budget (mixedContraction T b) (1 : Sq (t+t)) hsum
  have eq (j) : mixedContraction T b * slice (chart b T) j * 1 = slice T j := by
    change mixedContraction T b * ((mixedContraction T b)⁻¹ * slice T j) * 1 = _
    rw [← Matrix.mul_assoc,mul_nonsing_inv _ hb,Matrix.one_mul,Matrix.mul_one]
  simp only [eq] at ha
  exact ha

/-- The invariant-block condition can itself be tested on the right.
In a noncommutative joint algebra, compressions alone lose off-block data. -/
theorem budget_iff_invariant_blocks (hb : IsUnit (mixedContraction T b).det)
    (E : ι → Sq (t+t)) (hm : ∀ i, E i ∈ joint (chart b T))
    (he : ∀ i, E i * E i = E i) (hs : ∑ i, E i = 1) :
    T ∈ budget limit (t+t) k t ↔
      (∀ i j, chart b T j * E i = E i * chart b T j) ∧
      ∀ i, LocalBudget limit (chart b T) (E i) := by
  constructor
  · intro ht
    refine ⟨fun i j => ?_, fun i => restrict_budget hb ht _ (hm i) (he i)⟩
    exact congrArg Subtype.val (chart_commutes (border_chart T b hb (budget.border ht))
      ⟨_,Algebra.subset_adjoin ⟨j,rfl⟩⟩ ⟨_,hm i⟩)
  · exact fun h => (budget_iff_blocks hb E hm he hs h.1).mpr h.2

end
end Incidence.BilinearTensor
