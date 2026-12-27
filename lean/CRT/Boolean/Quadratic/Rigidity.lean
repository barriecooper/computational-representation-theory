module

public import CRT.Boolean.Quadratic.PairCost

/-! # Rigidity at the scalar rank bound

A store attaining the largest possible correlation with an external phase
has only one extremal class modulo affine functions. At equality all four
Walsh branches attain the previous bound. Hence both operands are affine.
-/

@[expose] public section

namespace Incidence.BooleanQuadratic.Pairs

open Module Submodule

variable {V : Type} [AddCommGroup V] [Fintype V] {s : ℕ} {S : Space V}

private theorem corners (a b c d e n : ℤ) (w : 2*a = b+c+d-e)
    (u : |2*b| ≤ n) (v : |2*c| ≤ n) (r : |2*d| ≤ n) (t : |2*e| ≤ n) :
    |a| ≤ n ∧ (n ≤ |a| → n ≤ |2*b| ∧ n ≤ |2*c| ∧ n ≤ |2*d|) := by
  have h := abs_add_le b c
  have i := abs_add_le (b+c) d
  have j := abs_sub (b+c+d) e
  have k := congrArg abs w
  simp only [abs_mul,abs_of_pos (by decide : (0 : ℤ) < 2)] at u v r t k ⊢
  omega

/-- Equality in the Walsh amplification bound forces parallel feasibility
of the entire store and uniqueness of the extremal polar class. -/
theorem extremal (t : Trace false s S) (z : V → F) {N : ℤ} (pos : 0 < N)
    (d : ℤ) (init : ∀ v, pol v = 0 → |(2:ℤ)^s * d * walsh (z+v)| ≤ N) :
    (∀ v, pol v ∈ S → |d * walsh (z+v)| ≤ N) ∧
    ∀ u v, pol u ∈ S → pol v ∈ S → N ≤ |d * walsh (z+u)| → N ≤ |d * walsh (z+v)| →
      Trace true s S ∧ pol u = pol v := by
  induction t generalizing d with
  | nil =>
    simp only [pow_zero,one_mul] at init
    exact ⟨fun v m => init v m,fun u v a b _ _ => ⟨.nil,
      (show pol u = 0 from a).trans (show pol v = 0 from b).symm⟩⟩
  | @gate n A _ f g hf hg _ ih =>
    obtain ⟨bound,unique⟩ := ih (2*d) (by simpa only [pow_succ,mul_assoc] using init)
    simp only [mul_assoc] at bound unique
    have step (v : V → F) (m : pol v ∈ push A (f*g)) :
        |d * walsh (z+v)| ≤ N ∧ (N ≤ |d * walsh (z+v)| →
          Trace true (n+1) (push A (f*g)) ∧
          ∃ u, pol u ∈ A ∧ v = u+f*g ∧ N ≤ |2 * (d * walsh (z+u))|) := by
      obtain ⟨u,a,c,rfl⟩ := (readout _ _ _).mp m
      rcases (show ∀ x : F, x = 0 ∨ x = 1 by decide) c with rfl|rfl
      · rw [zero_smul,add_zero]
        have k := bound u a
        rw [abs_mul,abs_of_pos (by decide : (0:ℤ) < 2)] at k
        exact ⟨by omega,fun e => by omega⟩
      rw [one_smul]
      have b : pol (u+f) ∈ A := by rw [map_add]; exact A.add_mem a hf
      have c : pol (u+g) ∈ A := by rw [map_add]; exact A.add_mem a hg
      have e : pol (u+(f+g)) ∈ A := by rw [map_add,map_add]; exact A.add_mem a (A.add_mem hf hg)
      have w := congrArg (d * ·) (walsh_gate (z+u) f g)
      simp only [mul_sub,mul_add,add_assoc] at w
      rw [mul_left_comm d 2,← add_assoc (d * walsh (z+u))] at w
      obtain ⟨l,r⟩ := corners _ _ _ _ _ _ w (bound u a) (bound _ b) (bound _ c) (bound _ e)
      refine ⟨l,fun k => ?_⟩
      obtain ⟨i,j,o⟩ := r k
      obtain ⟨p,x⟩ := unique _ _ a b i j
      have y := (unique _ _ a c i o).2
      rw [map_add] at x y
      exact ⟨p.gate f g hf hg (fun _ => ⟨(add_left_cancel (x.symm.trans (add_zero _).symm)),
        (add_left_cancel (y.symm.trans (add_zero _).symm))⟩),u,a,rfl,i⟩
    refine ⟨fun v m => (step v m).1,fun u v a b i j => ?_⟩
    obtain ⟨p,x,hx,rfl,ex⟩ := (step u a).2 i
    obtain ⟨_,y,hy,rfl,ey⟩ := (step v b).2 j
    exact ⟨p,by rw [map_add,map_add,(unique _ _ hx hy ex ey).2]⟩

variable [Module F V] {f h : V → F}

/-- A single output at its scalar minimum forces parallelization of all
simultaneously available wires, regardless of the other output degrees. -/
theorem rigid (t : Trace false s S) (a : Quad f) (m : pol f ∈ S) (e : cost f = s) :
    Trace true s S := by
  have init (v : V → F) (hv : pol v = 0) :
      |(2:ℤ)^s * 1 * walsh (f+v)| ≤ Fintype.card V := by
    rw [mul_one,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℤ)^s)]
    have b : Quad (f+v) := by rw [quad_iff,map_add,hv,add_zero,← quad_iff]; exact a
    have d := triangle b (show Quad v by rw [quad_iff,hv]; simp) a
      (by rw [← map_add,add_assoc,twice,add_zero])
    have z := covered (show Quad v by rw [quad_iff,hv]; simp) .nil (show pol v ∈ ⊥ from hv)
    by_contra! k
    have r := bias_rank_lt b s k
    rw [(scalar b).1] at r
    omega
  have pos : (0:ℤ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have k : (Fintype.card V : ℤ) ≤ |1 * walsh (f+f)| := by simp [twice,walsh,sign]
  exact ((extremal t f pos 1 init).2 f f m m k k).1

/-- If any parallel construction comes within one of a scalar lower bound,
no chronological circuit can improve the optimum. -/
theorem within_one {ι : Type} {q : ι → V → F} (a : Quad f) (m : pol f ∈ required q)
    (upper : Computes true q (cost f + 1)) (t : Computes false q s) : Computes true q s := by
  have r := rank_bound t a m
  rw [(scalar a).1] at r
  by_cases k : cost f = s
  · obtain ⟨A,p,l⟩ := t
    exact ⟨A,rigid p a (l m) k,l⟩
  exact pad upper (by omega)

end Incidence.BooleanQuadratic.Pairs
