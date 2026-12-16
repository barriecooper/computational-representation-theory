module

public import CRT.Boolean.Quadratic.Recovery

/-!
# Removing feedback through one nonquadratic direction

If an operand carries the unique high residue, the product either has
zero residue or agrees with that operand modulo quadratics. One Walsh
branch therefore needs no amplification. Strict bias forces a single
affine product to suffice modulo the old store.
-/

@[expose] public section

namespace Incidence.BooleanQuadratic

open Module Submodule
variable {V : Type} [AddCommGroup V] [Fintype V] [Module F V]
variable {S : Space V} {s : ℕ} {f g : V → F}

omit [Module F V] in
private theorem strong_branch (t : Trace false s S) (d : defect S ≤ 1)
    (hf : pol f ∈ S) (hg : pol g ∈ S) (k : Quad (f*g) ∨ Quad (f*g+f)) :
    ∃ v, pol v ∈ S ∧ Quad (f*g+v) ∧ (Fintype.card V : ℤ) < 4 * |walsh (f*g+v)| := by
  by_contra! hn
  let p := f*g
  obtain ⟨u,hu,hq⟩ : ∃ u, pol u ∈ S ∧ Quad (p+u) := by
    rcases k with h|h
    · exact ⟨0,by simp,by rwa [add_zero]⟩
    exact ⟨f,hf,h⟩
  have weak (v : V → F) (m : pol v ∈ S) :
      2 * |walsh (p+v)| ≤ (Fintype.card V : ℤ) := by
    obtain ⟨r,hr,w,e⟩ := t.compress (p+u) (u+v) (by rw [map_add]; exact S.add_mem hu m)
    have eq : p+u+(u+v) = p+v := by rw [add_assoc, ← add_assoc u, twice, zero_add]
    rw [eq,add_assoc] at e
    have a := hn (u+r) (by rw [map_add]; exact S.add_mem hu hr)
      (by rw [← add_assoc]; exact hq.add w)
    have b := e.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) d) (abs_nonneg _))
    rw [pow_one] at b
    change 4 * |walsh (p+(u+r))| ≤ _ at a
    omega
  have b := weak 0 (by simp)
  rw [add_zero] at b
  have c := weak f hf
  have a := weak g hg
  have e := weak (f+g) (by rw [map_add]; exact S.add_mem hf hg)
  have z := walsh_gate p f g
  rw [show p + f*g = 0 from twice p, show walsh (0 : V → F) = (Fintype.card V : ℤ)
    by simp [walsh,sign]] at z
  have pos : (0 : ℤ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have aux (x : ℤ) : -|x| ≤ x ∧ x ≤ |x| := ⟨neg_abs_le x,le_abs_self x⟩
  have i := aux (walsh p)
  have j := aux (walsh (p+f))
  have l := aux (walsh (p+g))
  have o := aux (walsh (p+(f+g)))
  rcases k with h|h
  · have r := hn 0 (by simp) (by rwa [add_zero])
    rw [add_zero] at r
    change 4 * |walsh p| ≤ _ at r
    omega
  have r := hn f hf h
  change 4 * |walsh (p+f)| ≤ _ at r
  omega

private theorem small_product {q : V → F} (h : Quad q) (r : polarRank h < 4) :
    ∃ l m : Dual F V, pol q = wedge l m := by
  obtain ⟨n,S,w,e,d⟩ := scalar_cover h
  have zero : ∃ l m : Dual F V, (0 : V → V → F) = wedge l m :=
    ⟨0,0,by funext x y; simp [wedge]⟩
  have bound : n ≤ 1 := by omega
  cases w with
  | nil => rw [show pol q = 0 from e]; exact zero
  | @cons n T t l m =>
    have a : n = 0 := by omega
    subst n
    cases t
    rw [bot_sup_eq] at e
    obtain ⟨c,hc⟩ := mem_span_singleton.mp e
    rcases (show ∀ x : F, x = 0 ∨ x = 1 by decide) c with rfl|rfl
    · rw [← hc,zero_smul]; exact zero
    exact ⟨l,m,by rw [← hc,one_smul]⟩

omit [Fintype V] [Module F V] in
theorem push_shift (S : Space V) (p v : V → F) (h : pol v ∈ S) :
    push S (p+v) = push S p := by
  have sub (u : V → F) : push S (u+v) ≤ push S u := by
    apply sup_le le_sup_left
    rw [span_singleton_le_iff_mem, map_add]
    exact add_mem (mem_sup_right (subset_span (Set.mem_singleton _))) (mem_sup_left h)
  exact le_antisymm (sub p) (by simpa only [add_assoc, twice, add_zero] using sub (p+v))

/-- A gate reading a high wire can be replaced by a parallel gate
without changing the store, even if the product itself has high degree. -/
theorem replace_feedback (t : Trace false s S) (hf : pol f ∈ S) (hg : pol g ∈ S)
    (d : defect (push S (f*g)) ≤ 1) (bad : ¬ Quad f) :
    ∃ l m : Dual F V, push S (f*g) = push S (⇑l * ⇑m) := by
  have sub : S ≤ push S (f*g) := le_sup_left
  have k : Quad (f*g) ∨ Quad (f*g+f) := by
    by_cases h : Quad (f*g)
    · exact .inl h
    have a : pol (f*g) ∈ push S (f*g) := mem_sup_right (subset_span (Set.mem_singleton _))
    exact .inr ((residue_eq _ _).mp (unique_residue d a (sub hf) h bad))
  obtain ⟨v,m,w,e⟩ := strong_branch t ((defect_mono sub).trans d) hf hg k
  obtain ⟨l,r,eq⟩ := small_product w (bias_rank_lt w 2 e)
  refine ⟨l,r,?_⟩
  rw [← push_shift S (f*g) v m, push, push, eq, pol_mul]

/-- Only the operands are required to be quadratic. Stored functions can
still have degree three or four and can cancel in affine readouts. -/
inductive QuadraticInputs : ℕ → Space V → Prop
  | nil : QuadraticInputs 0 ⊥
  | gate {n T} (prev : QuadraticInputs n T) (a b : V → F)
      (ha : pol a ∈ T) (hb : pol b ∈ T) (qa : Quad a) (qb : Quad b) :
      QuadraticInputs (n+1) (push T (a*b))

omit [Fintype V] [Module F V] in
theorem QuadraticInputs.trace (h : QuadraticInputs s S) : Trace false s S := by
  induction h with
  | nil => exact .nil
  | gate _ a b ha hb _ _ ih => exact .gate ih a b ha hb (by simp)

/-- One-defect normal form. Each replacement preserves the exact prefix,
so the remaining operands retain their chronological meaning. -/
theorem one_defect_normal (d : defect S ≤ 1) :
    Trace false s S ↔ QuadraticInputs s S := by
  refine ⟨?_, QuadraticInputs.trace⟩
  intro h
  induction h with
  | nil => exact .nil
  | @gate n T t a b ha hb _ ih =>
    have prev := ih ((defect_mono (show T ≤ push T (a*b) from le_sup_left)).trans d)
    have use (l r : Dual F V) : QuadraticInputs (n+1) (push T (⇑l * ⇑r)) := by
      have q (u : Dual F V) : Quad (⇑u) := by
        rw [← mem_additive, affine_of_linear]; simp
      exact .gate prev l r (by simp [affine_of_linear]) (by simp [affine_of_linear]) (q l) (q r)
    by_cases x : Quad a
    · by_cases y : Quad b
      · exact .gate prev a b ha hb x y
      rw [mul_comm a b] at d ⊢
      obtain ⟨l,r,e⟩ := replace_feedback t hb ha d y
      rw [e]
      exact use l r
    obtain ⟨l,r,e⟩ := replace_feedback t ha hb d x
    rw [e]
    exact use l r

/-- For quadratic targets a search with one spare gate can restrict both
operands at every step to quadratic wires, at unchanged cost. -/
theorem one_spare_iff {ι : Type} {q : ι → V → F} (hq : ∀ i, Quad (q i))
    (budget : s ≤ finrank F (required q) + 1) :
    Computes false q s ↔ ∃ T, QuadraticInputs s T ∧ required q ≤ T := by
  constructor
  · rintro ⟨T,t,e⟩
    have sub : required q ≤ core T := le_inf e (span_le.mpr (by
      rintro _ ⟨i,rfl⟩
      exact (mem_additive _).mpr (hq i)))
    have a := finrank_mono sub
    have b := t.bound
    have c := defect_exact T
    exact ⟨T,(one_defect_normal (by omega)).mp t,e⟩
  rintro ⟨T,t,e⟩
  exact ⟨T,t.trace,e⟩

end Incidence.BooleanQuadratic
