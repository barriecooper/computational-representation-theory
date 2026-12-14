module

public import CRT.Algebraic.Deformation.Lifting.PrimaryBudget
public import CRT.Algebraic.Deformation.Lifting.FourPencil

/-! A nonzero square-zero four-dimensional action plus an even scalar block.
Recombination preserves the local exact versus border gap. -/

@[expose] public section

namespace Incidence.BilinearTensor

open Matrix Module ProductWitnessTangent ProjectiveProductPrograms Filter Topology
noncomputable section

variable {n k t s : ℕ}

/-- Zero extension followed by addition of two lists with common outputs. -/
theorem binary_budget {X Y : Fin k → Sq n} {limit : Bool}
    (hx : X ∈ budget limit n k t) (hy : Y ∈ budget limit n k s) :
    (fun i => X i + Y i) ∈ budget limit n k (t+s) := by
  have h (i : Fin 2) : ![X,Y] i ∈ budget limit n k (![t,s] i) := by
    fin_cases i
    · exact hx
    · exact hy
  have hh := sum_budget ![X,Y] ![t,s] h
  simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using hh

variable {e : Sq n}

theorem collision_upper (B : Block e 4) (C : Block (1-e) (s+s)) (N : Sq 4)
    {limit : Bool} (h : planePair 1 N ∈ budget limit 4 2 t) :
    planePair 1 (B.J*N*B.K + (1-e)) ∈ budget limit n 2 (t+s) := by
  have hc : planePair (1 : Sq (s+s)) 1 ∈ budget limit (s+s) 2 s := by
    have hh : planePair (1 : Sq (s+s)) 1 ∈ programs (s+s) 2 s := by
      have eq : planePair (1 : Sq (s+s)) 1 = fun _ => (1 : ℂ) • (1 : Sq (s+s)) := by
        funext i; fin_cases i <;> simp [planePair] <;> rfl
      rw [eq]
      exact scalar_program _ _
    cases limit
    · exact hh
    · exact subset_closure hh
  have hh := binary_budget (transport_budget B.J B.K h) (transport_budget C.J C.K hc)
  have eq : (fun i => B.J * slice (planePair 1 N) i * B.K +
      C.J * slice (planePair 1 1) i * C.K) = planePair 1 (B.J*N*B.K + (1-e)) := by
    funext i
    fin_cases i
    · change B.J * 1 * B.K + C.J * 1 * C.K = (1 : Sq n)
      rw [Matrix.mul_one,Matrix.mul_one,B.jk,C.jk,add_sub_cancel]
    · change B.J*N*B.K + C.J * 1 * C.K = _
      rw [Matrix.mul_one,C.jk]
      rfl
  rw [← eq]
  exact hh

/-- The complement of the square of the second slice recovers the
collision block. Thus the exact gap cannot disappear under scalar padding. -/
theorem collision_gap {e : Sq (t+t)} (B : Block e 4) (C : Block (1-e) (s+s))
    (hd : t = 2+s) (N : Sq 4) (hz : N*N=0) (hn : N ≠ 0) :
    let T := planePair 1 (B.J*N*B.K + (1-e))
    IsLeast {r | T ∈ budget true (t+t) 2 r} t ∧
    IsLeast {r | T ∈ budget false (t+t) 2 r} (t+1) := by
  intro T
  obtain ⟨hex,hl,hb,_⟩ := square_zero_gap N hz hn
  have hu : mixedContraction T ![1,0] = 1 := by
    ext; simp [T,mixedContraction,planePair,Fin.sum_univ_two]
  have hi : IsUnit (mixedContraction T ![1,0]).det := by simp [hu]
  have hmin {r} (h : T ∈ closure (programs (t+t) 2 r)) := regular_budget_lower T _ hi h
  have hv : T ∈ budget true (t+t) 2 (2+s) := collision_upper B C N hb
  have hw : T ∈ budget false (t+t) 2 (3+s) := collision_upper B C N hex
  rw [← hd] at hv
  rw [show 3+s=t+1 by omega] at hw
  refine ⟨⟨hv,fun _ h => hmin h⟩,hw,?_⟩
  intro r h
  change T ∈ budget false (t+t) 2 r at h
  have hle := hmin (budget.border h)
  by_contra! hlt
  obtain rfl : r = t := by omega
  have he : e*e=e := by
    calc
      _ = e*(B.J*B.K) := congrArg (e * ·) B.jk.symm
      _ = _ := by rw [← Matrix.mul_assoc,B.j_right,B.jk]
  have hk : B.K * (1-e) = 0 := by rw [Matrix.mul_sub,Matrix.mul_one,B.k_left,sub_self]
  have hj : (1-e) * B.J = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,B.j_right,sub_self]
  have hs : slice T 1 * slice T 1 = 1-e := by
    change (B.J*N*B.K + (1-e)) * (B.J*N*B.K + (1-e)) = _
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
      Matrix.mul_assoc (B.J*N) B.K,← Matrix.mul_assoc B.K,← Matrix.mul_assoc B.K,
      B.kj,Matrix.one_mul,← Matrix.mul_assoc,Matrix.mul_assoc B.J N N,hz,
      Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_assoc,hk,Matrix.mul_zero,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,hj,Matrix.zero_mul,Matrix.zero_mul,
      zero_add,zero_add,zero_add,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
      Matrix.mul_one,he,sub_self,sub_zero]
  have hm : e ∈ joint (chart ![1,0] T) := by
    rw [chart_normalized _ _ hu]
    have hm : slice T 1 ∈ joint (slice T) := Algebra.subset_adjoin ⟨1,rfl⟩
    have hh := (joint (slice T)).sub_mem (joint _).one_mem ((joint _).mul_mem hm hm)
    rw [hs,sub_sub_cancel] at hh
    exact hh
  obtain ⟨u,hu',hf⟩ := restrict_budget hi h e hm he
  have hr := B.rank
  obtain rfl : u = 2 := by omega
  have hB := hf B
  rw [chart_normalized _ _ hu] at hB
  have eq : B.restrict (slice T) = planePair 1 N := by
    funext i
    fin_cases i
    · change B.K * 1 * B.J = 1
      rw [Matrix.mul_one,B.kj]
    · change B.K * (B.J*N*B.K + (1-e)) * B.J = N
      rw [Matrix.mul_add,hk,add_zero,← Matrix.mul_assoc,← Matrix.mul_assoc,B.kj,
        Matrix.one_mul,Matrix.mul_assoc,B.kj,Matrix.mul_one]
  have hB' : B.restrict (slice T) ∈ programs 4 2 2 := hB
  rw [eq] at hB'
  exact (by decide : ¬ 3 ≤ 2) (hl 2 hB')

end
end Incidence.BilinearTensor
