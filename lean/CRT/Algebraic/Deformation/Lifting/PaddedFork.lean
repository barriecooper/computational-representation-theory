module

public import CRT.Algebraic.Deformation.Lifting.JointCorner
public import CRT.Algebraic.Deformation.Lifting.ForkObstruction
public import CRT.Algebraic.Deformation.Lifting.BlockCollision

/-! The four-dimensional fork of CommutingFork with six scalar coordinates.
We use the multiplication law of ForkEight but compute both ranks and
the corner dimension in the new representation. -/

@[expose] public section

namespace Incidence.BilinearTensor

open Matrix Module ProductWitnessTangent ProjectiveProductPrograms Filter Topology
noncomputable section

namespace PaddedFork

def block (A : Sq 4) (B : Sq 6) : Sq 10 :=
  (fromBlocks A 0 0 B).submatrix (@finSumFinEquiv 4 6).symm (@finSumFinEquiv 4 6).symm

theorem block_mul (A : Sq 4) (B : Sq 6) (C : Sq 4) (D : Sq 6) :
    block A B * block C D = block (A*C) (B*D) := by
  simp [block,submatrix_mul_equiv,fromBlocks_multiply]

theorem block_add (A : Sq 4) (B : Sq 6) (C : Sq 4) (D : Sq 6) :
    block A B + block C D = block (A+C) (B+D) := by
  unfold block
  exact congrArg (fun M : Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℂ =>
    M.submatrix (@finSumFinEquiv 4 6).symm (@finSumFinEquiv 4 6).symm)
    (by rw [fromBlocks_add,add_zero,add_zero] :
      fromBlocks A (0 : Matrix (Fin 4) (Fin 6) ℂ) 0 B + fromBlocks C 0 0 D = fromBlocks (A+C) 0 0 (B+D))

theorem block_smul (r : ℂ) (A : Sq 4) (B : Sq 6) : r • block A B = block (r • A) (r • B) := by
  unfold block
  exact congrArg (fun M : Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℂ =>
    M.submatrix (@finSumFinEquiv 4 6).symm (@finSumFinEquiv 4 6).symm)
    (by rw [fromBlocks_smul,smul_zero,smul_zero] : r • fromBlocks A (0 : Matrix (Fin 4) (Fin 6) ℂ) 0 B = fromBlocks (r • A) 0 0 (r • B))

theorem block_one : block 1 1 = 1 := by
  unfold block
  rw [fromBlocks_one,submatrix_one_equiv]

theorem block_zero : block 0 0 = 0 := by simp [block]

/-- Independent scalar padding of the original four-dimensional fork. -/
def slices : Tensor 10 10 4 :=
  ![block 1 0,block 0 1,block Fork.X 0,block Fork.Y 0]

def base : Fin 4 → ℂ := ![1,1,0,0]

theorem contraction (w : Fin 4 → ℂ) :
    mixedContraction slices w =
      block (mixedContraction Fork.slices ![w 0,w 2,w 3]) (w 1 • (1 : Sq 6)) := by
  have h : mixedContraction slices w =
      w 0 • block 1 0 + w 1 • block 0 1 + w 2 • block Fork.X 0 + w 3 • block Fork.Y 0 := by
    ext i j
    simp [slices,mixedContraction,Fin.sum_univ_succ,add_assoc]
  rw [h,Fork.contraction]
  simp only [block_smul,block_add,smul_zero,add_zero,zero_add]
  rfl

theorem normalized : mixedContraction slices base = 1 := by
  rw [contraction,Fork.contraction]
  simp [base,block_one]

theorem chart_eq : chart base slices = slice slices := by
  funext i
  rw [chart,normalized,inv_one,Matrix.one_mul]

theorem commute (w z : Fin 4 → ℂ) : mixedContraction slices w * mixedContraction slices z =
    mixedContraction slices z * mixedContraction slices w := by
  rw [contraction,contraction,block_mul,block_mul,Fork.commute]
  simp [smul_comm (z 1) (w 1)]

def read : Sq 10 →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun A := ![A 0 0,A 4 4,A 0 2,A 0 3]
  map_add' A B := by funext i; fin_cases i <;> rfl
  map_smul' c A := by funext i; fin_cases i <;> rfl

theorem pivots : columns read (slice slices) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [columns,read,slice,slices,block,Fork.X,Fork.Y,
    Matrix.single,Matrix.one_apply,finSumFinEquiv,Fin.addCases]

theorem sums (w : Fin 4 → ℂ) : mixedContraction slices w = ∑ i, w i • slice slices i :=
  mix_as_sum (slice slices) w

abbrev A := joint (slice slices)

theorem generators (i : Fin 4) : slice slices i ∈ A := Algebra.subset_adjoin ⟨i,rfl⟩

theorem recover (w : Fin 4 → ℂ) : read (mixedContraction slices w) = w := by
  rw [sums,map_sum]
  have h (j i) : read (slice slices j) i = if i = j then 1 else 0 :=
    (congrArg (fun M : Sq 4 => M i j) pivots).trans Matrix.one_apply
  funext i
  simp [Finset.sum_apply,h]

open ForkEight (law)

theorem multiplication (u v : Fin 4 → ℂ) :
    mixedContraction slices u * mixedContraction slices v = mixedContraction slices (law u v) := by
  rw [contraction,contraction,block_mul,contraction]
  congr 1
  · have h := ForkEight.multiplication u v
    rw [ForkEight.contraction,ForkEight.contraction,ForkEight.block_mul,
      ForkEight.contraction] at h
    let j : Fin 4 → Fin 8 := fun i => finSumFinEquiv (Sum.inl i : Double 4)
    have hleft (M N : Sq 4) : (ForkEight.block M N).submatrix j j = M := by
      ext i k
      simp [ForkEight.block,j]
    simpa only [hleft] using congrArg (fun M => M.submatrix j j) h
  · change _ = (u 1*v 1) • (1 : Sq 6)
    rw [Matrix.smul_mul,Matrix.one_mul,smul_smul]

def assemble : (Fin 4 → ℂ) →ₗ[ℂ] A where
  toFun w := ⟨mixedContraction slices w,by
    rw [sums]
    exact Submodule.sum_mem A.toSubmodule (fun i _ => A.toSubmodule.smul_mem _ (generators i))⟩
  map_add' u v := by
    apply Subtype.ext
    change mixedContraction slices (u+v) = mixedContraction slices u + mixedContraction slices v
    simp [sums,add_smul,Finset.sum_add_distrib]
  map_smul' c u := by
    apply Subtype.ext
    change mixedContraction slices (c • u) = c • mixedContraction slices u
    simp [sums,Finset.smul_sum,mul_smul]

theorem span_all (M : Sq 10) (h : M ∈ A) : ∃ w, mixedContraction slices w = M := by
  unfold A joint at h
  induction h using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨Pi.single i 1,by simp [sums,Pi.single_apply,ite_smul]⟩
  | algebraMap r =>
    refine ⟨r • base,?_⟩
    change (assemble (r • base)).val = _
    rw [map_smul,Algebra.algebraMap_eq_smul_one]
    exact congrArg (fun x : Sq 10 => r • x) normalized
  | add _ _ _ _ hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u+v,congrArg Subtype.val (map_add assemble u v)⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨law u v,(multiplication u v).symm⟩

def coordinates : (Fin 4 → ℂ) ≃ₗ[ℂ] A := by
  have hb : Function.Bijective assemble := by
    constructor
    · intro u v h
      exact (recover u).symm.trans ((congrArg (fun M : A => read M.val) h).trans (recover v))
    · intro x
      obtain ⟨u,hu⟩ := span_all _ x.property
      exact ⟨u,Subtype.ext hu⟩
  exact LinearEquiv.ofBijective assemble hb

theorem dimension : finrank ℂ (joint (chart base slices)) = 4 := by
  rw [chart_eq]
  exact coordinates.finrank_eq.symm.trans (by simp)

theorem independent : LinearIndependent ℂ (slice slices) :=
  decoder_independent read _ (by rw [pivots,det_one]; exact isUnit_one)

def first : A := ⟨slice slices 0,generators 0⟩

theorem idem : first * first = first := by
  apply Subtype.ext
  change block 1 0 * block 1 0 = block 1 0
  rw [block_mul,Matrix.one_mul,Matrix.zero_mul]

theorem first_rank : first.val.rank = 4 := by
  have h := projection_rank _ (show first.val * first.val = first.val from congrArg Subtype.val idem)
  have he : first.val.trace = 4 := by
    norm_num [first,trace,diag,slice,slices,block,finSumFinEquiv,Fin.addCases,Fin.sum_univ_succ]
  rw [he] at h
  exact_mod_cast h.symm

/-- Left multiplication discards the scalar coordinate and keeps both
independent radical directions as well as the fork identity. -/
theorem corner_dimension : finrank ℂ (LinearMap.mul ℂ _ first).range = 3 := by
  let b := (Pi.basisFun ℂ (Fin 4)).map coordinates
  have hb (i : Fin 4) : (b i).val = slice slices i := by
    change mixedContraction slices (Pi.basisFun ℂ (Fin 4) i) = _
    simp [sums,Pi.basisFun_apply,Pi.single_apply,ite_smul]
  let f := LinearMap.mul ℂ _ first
  have hf : f.comp f = f := by
    apply LinearMap.ext
    intro x
    change first * (first * x) = first * x
    rw [← mul_assoc,idem]
  have ha (i : Fin 4) : f (b i) = if i = 1 then 0 else b i := by
    apply Subtype.ext
    change first.val * (b i).val = _
    rw [hb]
    split
    · subst i
      change block 1 0 * block 0 1 = 0
      simp [block_mul,block_zero]
    · rename_i h
      rw [hb]
      change block 1 0 * slice slices i = _
      fin_cases i <;> simp_all [slice,slices,block_mul]
  have h := projection_trace b f hf
  have hh : (LinearMap.toMatrix b b f).trace = 3 := by
    norm_num [trace,diag,Fin.sum_univ_succ,LinearMap.toMatrix_apply,ha]
  rw [hh] at h
  exact_mod_cast h.symm

/-- The strict global bound leaves slack, but the first projector has
rank four and corner dimension three. -/
theorem not_border_five : slices ∉ closure (programs 10 4 5) := by
  intro ht
  have hb : IsUnit (mixedContraction slices base).det := by simp [normalized]
  have h := border_corner_bound (t := 5) slices base hb ht
  rw [chart_eq] at h
  have hh := h first idem
  rw [first_rank,corner_dimension] at hh
  omega

/-- On the same splitting, retain a single nonzero square-zero direction.
The two-slice control attains border five and exact six. -/
theorem one_direction_gap :
    ∃ T : Tensor 10 10 2, mixedContraction T ![1,0] = 1 ∧
      IsLeast {r | T ∈ budget true 10 2 r} 5 ∧
      IsLeast {r | T ∈ budget false 10 2 r} 6 := by
  have hp : first.val * first.val = first.val := congrArg Subtype.val idem
  obtain ⟨B⟩ := block_exists hp first_rank
  have hq : (1-first.val)*(1-first.val) = 1-first.val := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hp,sub_self,sub_zero]
  have hr : (1-first.val).rank = 6 := by
    have h := projection_rank _ hq
    rw [trace_sub,trace_one,Fintype.card_fin,projection_rank _ hp,first_rank] at h
    have hh : ((1-first.val).rank : ℂ) = 6 := by rw [← h]; norm_num
    exact_mod_cast hh
  obtain ⟨C⟩ := block_exists hq hr
  have hz : Fork.X * Fork.X = 0 := by
    ext; simp [Fork.X,Matrix.mul_apply,Fin.sum_univ_succ,single]
  have hn : Fork.X ≠ 0 := by
    intro h
    have hh := congrArg (fun M : Sq 4 => M 0 2) h
    simp [Fork.X,single] at hh
  refine ⟨_,?_,collision_gap (t := 5) (s := 3) B C rfl Fork.X hz hn⟩
  ext; simp [mixedContraction,planePair,Fin.sum_univ_two]

end PaddedFork
end
end Incidence.BilinearTensor
