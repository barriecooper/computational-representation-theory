module

public import CRT.Boolean.Quadratic.Code
public import CRT.Boolean.Quadratic.Scalar

/-!
# When unrestricted complexity attains the output dimension

The condition is intrinsic to the required alternating space. A strict
sequential saving requires at least two extra parallel generators.
-/

@[expose] public section

namespace Incidence.BooleanQuadratic

open Module Submodule
variable {V : Type} [AddCommGroup V] [Module F V]

/-- The rational wedges lying inside the space span it, expressed by
the universal property of their span. -/
def Generated (A : Space V) :=
  ∀ S : Space V, (∀ l r : Dual F V, wedge l r ∈ A → wedge l r ∈ S) → A ≤ S

theorem Wedges.generated {s : ℕ} {S : Space V} (h : Wedges s S) : Generated S := by
  induction h with
  | nil => exact fun _ _ => bot_le
  | @cons n A _ l r ih =>
    intro T hT
    apply sup_le
    · exact ih T fun a b ha => hT a b (mem_sup_left ha)
    · apply (span_singleton_le_iff_mem _ _).mpr
      exact hT l r (mem_sup_right (subset_span (Set.mem_singleton _)))

variable [Fintype V]

private theorem complete_basis {A : Space V} (h : Generated A) (n : ℕ)
    (S : Space V) (t : Wedges (finrank F S) S) (e : S ≤ A)
    (d : finrank F A ≤ finrank F S + n) : Wedges (finrank F A) A := by
  induction n generalizing S with
  | zero =>
    have eq := Submodule.eq_of_le_of_finrank_le e (by omega)
    rwa [← eq]
  | succ n ih =>
    by_cases eq : A ≤ S
    · rwa [le_antisymm eq e]
    obtain ⟨l,r,m,u⟩ : ∃ l r : Dual F V, wedge l r ∈ A ∧ wedge l r ∉ S := by
      by_contra! hn
      exact eq (h S hn)
    have k := finrank_sup_span_singleton (K := F) (V := V → V → F)
      (p := S) (v := wedge l r) u
    exact ih _ (k.symm ▸ t.cons l r : Wedges (finrank F (S ⊔ span F {wedge l r} : Space V))
      (S ⊔ span F {wedge l r})) (sup_le e ((span_singleton_le_iff_mem _ _).mpr m)) (by omega)

variable {ι : Type} {q : ι → V → F}

/-- The same geometric criterion decides attainment for arbitrary
chronological programs and for parallel programs. -/
theorem tight_iff (hq : ∀ i, Quad (q i)) :
    Computes false q (finrank F (required q)) ↔ Generated (required q) := by
  constructor
  · intro h
    obtain ⟨S,t,e⟩ := saturated hq h le_rfl
    have eq := Submodule.eq_of_le_of_finrank_le e t.bound
    rw [eq]
    exact (parallel_iff.mp t).generated
  intro h
  have t := complete_basis h (finrank F (required q)) ⊥ (by simp; exact .nil) bot_le (by simp)
  exact ⟨_,forget_parallel (parallel_iff.mpr t),le_rfl⟩

omit [Module F V] in
/-- A wedge cover within one of dimension closes the sequential question
for this tuple at every budget (using at-most semantics). -/
theorem within_one (hq : ∀ i, Quad (q i)) {s n : ℕ} (t : Computes false q s)
    (cover : Computes true q n) (small : n ≤ finrank F (required q) + 1) :
    ∃ k ≤ s, Computes true q k := by
  by_cases e : s ≤ finrank F (required q)
  · exact ⟨s,le_rfl,saturated hq t e⟩
  exact ⟨n,by omega,cover⟩

omit [Fintype V] in
/-- Look past any initially redundant gates to the first new class. -/
theorem first_wedge {s : ℕ} {S : Space V} (t : Trace false s S) :
    S = ⊥ ∨ ∃ l r : Dual F V, wedge l r ∈ S ∧ wedge l r ≠ 0 := by
  induction t with
  | nil => exact .inl rfl
  | @gate s T _ f g hf hg _ ih =>
    rcases ih with e|⟨l,r,m,u⟩
    · subst T
      obtain ⟨l,hl⟩ := affine_parts (show pol f = 0 from hf)
      obtain ⟨r,hr⟩ := affine_parts (show pol g = 0 from hg)
      have eq : f*g = fun x => (l x+f 0)*(r x+g 0) :=
        funext fun x => congrArg₂ (· * ·) (hl x) (hr x)
      rw [push, eq, wedge_product, bot_sup_eq]
      by_cases h : wedge l r = 0
      · left; simp [h]
      exact .inr ⟨l,r,subset_span (Set.mem_singleton _),h⟩
    exact .inr ⟨l,r,mem_sup_left m,u⟩

/-- If the required space contains no nonzero wedge, even one extra
register cannot give a sequential advantage. The first useful gate
accounts for the entire possible excess dimension. -/
theorem wedge_free {s : ℕ} (hq : ∀ i, Quad (q i))
    (free : ∀ l r : Dual F V, wedge l r ∈ required q → wedge l r = 0)
    (t : Computes false q s) (budget : s ≤ finrank F (required q) + 1) :
    Computes true q s := by
  obtain ⟨S,h,e⟩ := t
  refine ⟨S,h.flatten ?_,e⟩
  intro f hf
  rcases first_wedge h with z|⟨l,r,m,u⟩
  · subst S
    exact quad_of_mem hq (show pol f ∈ required q by rw [show pol f = 0 from hf]; simp)
  have out : wedge l r ∉ required q := fun hm => u (free l r hm)
  have sub : required q ⊔ span F {wedge l r} ≤ S :=
    sup_le e ((span_singleton_le_iff_mem _ _).mpr m)
  have eq := Submodule.eq_of_le_of_finrank_le sub (by
    rw [finrank_sup_span_singleton (K := F) (V := V → V → F)
      (p := required q) (v := wedge l r) out]
    exact h.bound.trans budget)
  rw [← eq, ← pol_mul] at hf
  obtain ⟨g,hg,c,rfl⟩ := (readout _ _ _).mp hf
  rcases (show ∀ a : F, a = 0 ∨ a = 1 by decide) c with rfl | rfl
  · rw [zero_smul, add_zero]
    exact quad_of_mem hq hg
  rw [one_smul]
  exact (quad_of_mem hq hg).add (quad_mul l r)

end Incidence.BooleanQuadratic
