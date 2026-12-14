module

public import CRT.Algebraic.Deformation.Lifting.JointCorner

/-! Exact minimality on an explicitly supplied primary decomposition.
The character values and nilpotence hypotheses are input data. -/

@[expose] public section

namespace Incidence.BilinearTensor

open Matrix Module ProductWitnessTangent ProjectiveProductPrograms Filter Topology
noncomputable section

variable {n k t : ℕ}

/-- Scalar actions use one product per pair of coordinates. -/
theorem scalar_program (s : ℕ) (w : Fin k → ℂ) :
    (fun i => w i • (1 : Sq (s+s))) ∈ programs (s+s) k s := by
  let f : Double s ≃ Fin (s+s) := finSumFinEquiv
  let I := (1 : Sq (s+s))
  apply (paired_slices _).mpr
  refine ⟨I.submatrix id f,I.submatrix f id,fun i _ => w i,fun i => ?_⟩
  have he : repeated (fun _ : Fin s => w i) = fun _ => w i := by
    funext j; cases j <;> rfl
  have hh : diagonal (fun _ : Double s => w i) = w i • (1 : Matrix (Double s) (Double s) ℂ) := by
    ext x y; simp [diagonal_apply,Matrix.one_apply]
  rw [he,hh,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,submatrix_mul_equiv]
  simp [I,slice]

/-- The embedded paired algebra has no nonzero nilpotents. -/
theorem PairedChart.reduced {X : Fin k → Sq n} (p : PairedChart X t)
    (M : Sq n) (hm : M ∈ joint X) (hn : IsNilpotent M) : M = 0 := by
  obtain ⟨z,rfl⟩ := p.covers M hm
  obtain ⟨r,hr⟩ := hn
  have hp (d : ℕ) : model p.U p.V (z^(d+1)) = (model p.U p.V z)^(d+1) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ z (d+1),p.product,ih,pow_succ _ (d+1)]
  have hz : z^(r+1) = 0 := by
    apply p.faithful
    rw [hp,pow_succ,hr,zero_mul,map_zero]
  have h : z = 0 := by
    funext i
    exact eq_zero_of_pow_eq_zero (n := r+1) (by simpa using congrFun hz i)
  rw [h,map_zero]

/-- On each given invariant primary block the nilpotent parts must
vanish for exact minimality. The border test still permits collisions. -/
theorem exact_iff_primary {ι : Type} [Fintype ι]
    (T : Tensor (t+t) (t+t) k) (b : Fin k → ℂ) (hb : IsUnit (mixedContraction T b).det)
    (E : ι → Sq (t+t)) (hm : ∀ i, E i ∈ joint (chart b T))
    (he : ∀ i, E i * E i = E i) (hs : ∑ i, E i = 1)
    (hc : ∀ i j, chart b T j * E i = E i * chart b T j)
    (w : ι → Fin k → ℂ)
    (hn : ∀ i j, IsNilpotent (E i * chart b T j - w i j • E i)) :
    T ∈ programs (t+t) k t ↔
      ∀ i, Even (E i).rank ∧ ∀ j, E i * chart b T j = w i j • E i := by
  constructor
  · intro ht i
    obtain ⟨s,hr,_⟩ := restrict_budget (limit := false) hb ht _ (hm i) (he i)
    refine ⟨⟨s,hr⟩,fun j => ?_⟩
    have hp : Nonempty (PairedChart (chart b T) t) := budget_chart (limit := false) hb ht
    apply sub_eq_zero.mp
    apply hp.some.reduced _ _ (hn i j)
    let A := joint (chart b T)
    exact A.sub_mem (A.mul_mem (hm i) (Algebra.subset_adjoin ⟨j,rfl⟩))
      (A.toSubmodule.smul_mem _ (hm i))
  · intro h
    apply (budget_iff_blocks (limit := false) hb E hm he hs hc).mpr
    intro i
    obtain ⟨⟨s,hr⟩,hw⟩ := h i
    refine ⟨s,hr,fun B => ?_⟩
    have eq : B.restrict (chart b T) = fun j => w i j • (1 : Sq (s+s)) := by
      funext j
      have ha := congrArg (fun M : Sq (t+t) => B.K * M * B.J) (hw j)
      simp only [← Matrix.mul_assoc,B.k_left,Matrix.mul_smul,Matrix.smul_mul,B.kj] at ha
      exact ha
    rw [eq]
    exact scalar_program s (w i)

end
end Incidence.BilinearTensor
