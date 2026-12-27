module

public import CRT.Boolean.Quadratic.Defect

/-!
# Eliminating high residues in Walsh sums

Every new quotient dimension costs at most a factor two in correlation
with an arbitrary external phase. Quadratic recoveries can instead be
absorbed into that phase at no cost.
-/

@[expose] public section

namespace Incidence.BooleanQuadratic

open Module Submodule
variable {V : Type} [AddCommGroup V] [Fintype V]

def sign (u : F) : ℤ := if u = 0 then 1 else -1

/-- Unnormalized signed correlation with the constant phase. -/
def walsh (f : V → F) := ∑ x, sign (f x)

omit [AddCommGroup V] in
/-- Four signed correlations eliminate one product in an arbitrary phase. -/
theorem walsh_gate (z f g : V → F) :
    2 * walsh (z + f*g) = walsh z + walsh (z+f) + walsh (z+g) - walsh (z+(f+g)) := by
  unfold walsh
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact (show ∀ a b c : F, 2 * sign (a+b*c) =
    sign a + sign (a+b) + sign (a+c) - sign (a+(b+c)) by decide) (z x) (f x) (g x)

private theorem best (a b c d e : ℤ) (h : 2*a = b+c+d-e) :
    |a| ≤ 2*|b| ∨ |a| ≤ 2*|c| ∨ |a| ≤ 2*|d| ∨ |a| ≤ 2*|e| := by
  have t := abs_add_le b c
  have u := abs_add_le (b+c) d
  have v := abs_sub (b+c+d) e
  have w := congrArg abs h
  rw [abs_mul, abs_of_pos (by decide : (0:ℤ) < 2)] at w
  omega

/-- Eliminate one AND by choosing one of the four affine combinations
of its operands. The chosen shift is already available in the prefix. -/
theorem eliminate_gate {S : Space V} (z : V → F) {f g u : V → F}
    (hf : pol f ∈ S) (hg : pol g ∈ S) (hu : pol u ∈ S) :
    ∃ v, pol v ∈ S ∧ |walsh (z + (u + f*g))| ≤ 2*|walsh (z+v)| := by
  rw [← add_assoc]
  have h := walsh_gate (z+u) f g
  rcases best _ _ _ _ _ h with a|a|a|a
  · exact ⟨u,hu,a⟩
  · exact ⟨u+f,by rw [map_add]; exact S.add_mem hu hf,by rwa [← add_assoc]⟩
  · exact ⟨u+g,by rw [map_add]; exact S.add_mem hu hg,by rwa [← add_assoc]⟩
  exact ⟨u+(f+g),by rw [map_add,map_add]; exact S.add_mem hu (S.add_mem hf hg),
    by rwa [← add_assoc]⟩

omit [Fintype V] in
private theorem binary_mem {S : Space V} {p f : V → F} (m : pol f ∈ push S p) :
    pol f ∈ S ∨ ∃ u, pol u ∈ S ∧ f = u+p := by
  obtain ⟨u,h,c,rfl⟩ := (readout _ _ _).mp m
  rcases (show ∀ a : F, a = 0 ∨ a = 1 by decide) c with rfl|rfl
  · left; simpa using h
  exact .inr ⟨u,h,by rw [one_smul]⟩

/-- A chronological prefix with defect k can amplify any Walsh correlation
over its quadratic part by at most a factor of 2^k. -/
theorem Trace.compress {s b} {S : Space V} (t : Trace b s S) (z f : V → F)
    (m : pol f ∈ S) :
    ∃ r, pol r ∈ S ∧ Quad r ∧ |walsh (z+f)| ≤ 2^defect S * |walsh (z+r)| := by
  induction t generalizing z f with
  | nil =>
    refine ⟨f,m,(mem_additive _).mp ?_,?_⟩
    · rw [show pol f = 0 from m]; simp
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by decide : (1:ℤ) ≤ 2))
  | @gate s S t a b ha hb _ ih =>
    have sub : S ≤ push S (a*b) := le_sup_left
    rcases binary_mem m with h|⟨u,hu,rfl⟩
    · obtain ⟨r,hr,k,e⟩ := ih z f h
      exact ⟨r,sub hr,k,e.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (defect_mono sub)) (abs_nonneg _))⟩
    by_cases d : residue (a*b) ∈ high S
    · obtain ⟨v,hv,k⟩ := (t.cancel_iff _).mp d
      obtain ⟨r,hr,w,e⟩ := ih (z+(a*b+v)) (u+v) (by rw [map_add]; exact S.add_mem hu hv)
      have eq : z+(a*b+v)+(u+v) = z+(u+a*b) := by
        rw [add_assoc, add_add_add_comm (a*b) v u v, twice, add_zero, add_comm (a*b)]
      rw [eq, add_assoc z (a*b+v) r] at e
      have hp : pol (a*b) ∈ push S (a*b) := mem_sup_right (subset_span (Set.mem_singleton _))
      exact ⟨_,by rw [map_add,map_add]; exact add_mem (add_mem hp (sub hv)) (sub hr),
        k.add w,e.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (defect_mono sub)) (abs_nonneg _))⟩
    obtain ⟨v,hv,c⟩ := eliminate_gate z ha hb hu
    obtain ⟨r,hr,k,e⟩ := ih z v hv
    refine ⟨r,sub hr,k,c.trans ?_⟩
    rw [(departure d).1, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left e (by decide)

end Incidence.BooleanQuadratic
