module

public import CRT.Representations.Summands.Multiplicity

/-! # Lift duality modulo the radical while retaining the original columns -/

@[expose] public section
noncomputable section
namespace Incidence.Summands
open LinearMap Module
variable {I : Type} {W X Y : Rep I}

variable {J : Type} [DecidableEq J] (f : J → Hom W X)

def delta (W : Rep I) (i j : J) : End ℂ W.V := if i = j then 1 else 0

theorem delta_mem (W : Rep I) (i j : J) : delta W i j ∈ Hom W W := by
  unfold delta
  split
  · exact one_map W
  · exact zero_mem _

def DualRows (g : J → Hom X W) :=
  ∀ i j, res W ((g i).val.comp (f j).val) = res W (delta W i j)

theorem improve (h : Indecomp W) (g : J → Hom X W) (d : DualRows f g) (s : Finset J) :
    ∃ r : J → Hom X W, DualRows f r ∧
      ∀ i j, j ∈ s → (r i).val.comp (f j).val = delta W i j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨g,d,by simp⟩
  | @insert k s hk ih =>
    obtain ⟨r,a,b⟩ := ih
    have u : IsUnit ((r k).val.comp (f k).val) := by
      by_contra n
      have z := singular h (chain (r k).property (f k).property) n
      rw [a,delta,ite_eq_left rfl,res_one h] at z
      exact one_ne_zero z
    obtain ⟨v,m,e⟩ := inverse_map (chain (r k).property (f k).property) u
    let p := v.comp (r k).val
    have pm : p ∈ Hom X W := chain m (r k).property
    have pk : p.comp (f k).val = 1 := LinearMap.ext e
    let t := fun i => delta W i k - (r i).val.comp (f k).val
    have tm (i) : t i ∈ Hom W W := (Hom W W).sub_mem (delta_mem W i k)
      (chain (r i).property (f k).property)
    refine ⟨fun i => ⟨_,(Hom X W).add_mem (r i).property (chain (tm i) pm)⟩,?_,?_⟩
    · intro i j
      change res W (((r i).val + (t i).comp p).comp (f j).val) = _
      have z : res W (t i) = 0 := by simp [t,a i k]
      rw [add_comp,map_add,a,comp_assoc]
      have q := res_mul h (tm i) (chain pm (f j).property)
      rw [z,zero_mul] at q
      exact add_eq_left.mpr q
    · intro i j hj
      change ((r i).val + (t i).comp p).comp (f j).val = _
      rw [add_comp,comp_assoc]
      rcases Finset.mem_insert.mp hj with rfl|l
      · rw [pk]
        change (r i).val.comp (f j).val + t i = _
        exact add_sub_cancel _ _
      · have ne : k ≠ j := fun e => hk (e.symm ▸ l)
        have z : p.comp (f j).val = 0 := by
          rw [show p = v.comp (r k).val from rfl,comp_assoc,b k j l,delta,ite_eq_right ne,comp_zero]
        rw [z,comp_zero,add_zero,b i j l]

theorem lift_dual [Fintype J] (h : Indecomp W) (g : J → Hom X W) (d : DualRows f g) :
    ∃ C : Copies W X J, C.ins = f := by
  obtain ⟨r,_,e⟩ := improve f h g d Finset.univ
  refine ⟨⟨f,r,?_,?_⟩,rfl⟩
  · intro i x
    exact DFunLike.congr_fun ((e i i (Finset.mem_univ _)).trans (ite_eq_left rfl)) x
  · intro i j n x
    exact DFunLike.congr_fun ((e i j (Finset.mem_univ _)).trans (ite_eq_right n)) x

/-- A left inverse of the scalar matrix suffices, even with redundant rows. -/
theorem lift_matrix [Fintype J] {K : Type} [Fintype K]
    (h : Indecomp W) (g : K → Hom X W) (L : Matrix J K ℂ)
    (d : L * Matrix.of (fun k j => res W ((g k).val.comp (f j).val)) = 1) :
    ∃ C : Copies W X J, C.ins = f := by
  apply lift_dual f h (fun i => ∑ k, L i k • g k)
  intro i j
  have e := congrFun (congrFun d i) j
  rw [Matrix.mul_apply,Matrix.one_apply] at e
  change pairing W X (f j) (∑ k, L i k • g k) = _
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]
  refine e.trans ?_
  unfold delta
  split <;> simp [res_one h]

end Incidence.Summands
