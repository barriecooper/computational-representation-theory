module

public import CRT.Algebraic.Deformation.Lifting.ForkTuple

@[expose] public section

namespace Incidence.BilinearTensor

open Matrix Module ProductWitnessTangent ProjectiveProductPrograms Filter Topology
noncomputable section

variable {n k t d : ℕ}

namespace ForkEight

abbrev A := joint (slice slices)

theorem generators (i : Fin 4) : slice slices i ∈ A := Algebra.subset_adjoin ⟨i,rfl⟩

theorem mix_sum (w : Fin 4 → ℂ) :
    mixedContraction slices w = ∑ i, w i • slice slices i := by
  ext x y
  simp [Matrix.sum_apply,mixedContraction,slice]
  rfl

theorem recover (w : Fin 4 → ℂ) : read (mixedContraction slices w) = w := by
  rw [mix_sum,map_sum]
  have h (j i) : read (slice slices j) i = if i = j then 1 else 0 :=
    (congrArg (fun M : Sq 4 => M i j) pivots).trans Matrix.one_apply
  funext i
  simp [Finset.sum_apply,h]

def law (u v : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![u 0*v 0,u 1*v 1,u 0*v 2+u 2*v 0,u 0*v 3+u 3*v 0]

theorem multiplication (u v : Fin 4 → ℂ) :
    mixedContraction slices u * mixedContraction slices v = mixedContraction slices (law u v) := by
  rw [contraction,contraction,block_mul,contraction,Fork.contraction,Fork.contraction,Fork.contraction]
  have hxx : Fork.X * Fork.X = 0 := by ext; simp [Fork.X,Matrix.mul_apply,Fin.sum_univ_succ,single]
  have hxy : Fork.X * Fork.Y = 0 := by ext; simp [Fork.X,Fork.Y,Matrix.mul_apply,Fin.sum_univ_succ,single]
  have hyx : Fork.Y * Fork.X = 0 := by ext; simp [Fork.X,Fork.Y,Matrix.mul_apply,Fin.sum_univ_succ,single]
  have hyy : Fork.Y * Fork.Y = 0 := by ext; simp [Fork.Y,Matrix.mul_apply,Fin.sum_univ_succ,single]
  congr 1
  · simp only [Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.mul_one,Matrix.one_mul,hxx,hxy,hyx,hyy,smul_zero,add_zero]
    change _ = (u 0*v 0) • (1 : Sq 4) + (u 0*v 2+u 2*v 0) • Fork.X +
      (u 0*v 3+u 3*v 0) • Fork.Y
    dsimp
    module
  · change _ = (u 1*v 1) • (1 : Sq 4)
    rw [Matrix.smul_mul,Matrix.one_mul,smul_smul]

def assemble : (Fin 4 → ℂ) →ₗ[ℂ] A where
  toFun w := ⟨mixedContraction slices w,by
    rw [mix_sum]
    exact Submodule.sum_mem A.toSubmodule (fun i _ => A.toSubmodule.smul_mem _ (generators i))⟩
  map_add' u v := by
    apply Subtype.ext
    change mixedContraction slices (u+v) = mixedContraction slices u + mixedContraction slices v
    simp [mix_sum,add_smul,Finset.sum_add_distrib]
  map_smul' c u := by
    apply Subtype.ext
    change mixedContraction slices (c • u) = c • mixedContraction slices u
    simp [mix_sum,Finset.smul_sum,mul_smul]

theorem span_all (M : Sq 8) (h : M ∈ A) : ∃ w, mixedContraction slices w = M := by
  unfold A joint at h
  induction h using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨Pi.single i 1,by simp [mix_sum,Pi.single_apply,ite_smul]⟩
  | algebraMap r =>
    refine ⟨r • base,?_⟩
    change (assemble (r • base)).val = _
    rw [map_smul,Algebra.algebraMap_eq_smul_one]
    exact congrArg (fun x : Sq 8 => r • x) normalized
  | add _ _ _ _ hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u+v,congrArg Subtype.val (map_add assemble u v)⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨law u v,(multiplication u v).symm⟩

theorem dimension : finrank ℂ (joint (chart base slices)) = 4 := by
  rw [chart_eq]
  have hb : Function.Bijective assemble := by
    constructor
    · intro u v h
      exact (recover u).symm.trans ((congrArg (fun M : A => read M.val) h).trans (recover v))
    · intro x
      obtain ⟨u,hu⟩ := span_all _ x.property
      exact ⟨u,Subtype.ext hu⟩
  exact (LinearEquiv.ofBijective assemble hb).finrank_eq.symm.trans (by simp)

theorem second_action :
    columns read (fun j => slice slices 1 * slice slices j) =
      diagonal ![0,1,0,0] := by
  have he (j : Fin 4) : slice slices 1 * slice slices j =
      if j = 1 then slice slices j else 0 := by
    fin_cases j <;> simp [slice,slices,block_mul,block_zero]
  ext i j
  change read _ i = _
  rw [he]
  split
  · rename_i h
    subst j
    change columns read (slice slices) i 1 = _
    rw [pivots]
    fin_cases i <;> simp [Matrix.one_apply]
  · rename_i h
    fin_cases j <;> simp_all [diagonal_apply]

theorem lower {t : ℕ} (ht : slices ∈ closure (Set.range (@tensorOfOutput 8 8 t 4))) :
    5 ≤ t := by
  have hb : IsUnit (mixedContraction slices base).det := by rw [normalized,det_one]; exact isUnit_one
  have hl := regular_budget_lower (t := 4) slices base hb ht
  by_contra! h
  obtain rfl : t = 4 := by omega
  have hc := border_chart (t := 4) slices base hb ht
  rw [chart_eq] at hc
  have he := (frame_doubled hc read _ generators pivots _ (generators 1)).1
  rw [tr_second,second_action,trace_diagonal] at he
  norm_num [Fin.sum_univ_succ] at he

theorem minimum : IsLeast {t | slices ∈ closure (Set.range (@tensorOfOutput 8 8 t 4))} 5 :=
  ⟨border_five,fun _ h => lower h⟩

end ForkEight

end
end Incidence.BilinearTensor
