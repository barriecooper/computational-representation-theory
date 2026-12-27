module

public import CRT.Boolean.Quadratic.Rigidity

/-! # Simultaneous restriction for three readout combinations

Work backwards with three different subspaces through zero. Each product
can be charged on two paths if it agrees with an earlier wire on a hyperplane.
This includes every one-sided product even with arbitrary nonlinear feedback
in its other operand.
-/

@[expose] public section

namespace Incidence.BooleanQuadratic.Pairs

open Module Submodule
variable {V : Type} [AddCommGroup V] [Module F V]

/-- A product minus a free prefix correction vanishes on a kernel.
Zero functionals are allowed for redundant products. -/
def Local (S : Space V) (p : V → F) :=
  ∃ v, pol v ∈ S ∧ ∃ l : Dual F V, ∀ x, l x = 0 → p x = v x

/-- Chronological certificates with a local replacement for each gate. -/
inductive LocalTrace : ℕ → Space V → Prop
  | nil : LocalTrace 0 ⊥
  | gate {s S} (prev : LocalTrace s S) (a b : V → F) (ha : pol a ∈ S) (hb : pol b ∈ S)
      (k : Local S (a*b)) : LocalTrace (s+1) (push S (a*b))

variable {s : ℕ} {S : Space V} {a b f h : V → F}

/-- One affine operand suffices. On its level through zero the product
is just a constant multiple of the other operand. -/
theorem one_sided (ha : pol a ∈ S) (hb : pol b ∈ S) (e : pol a = 0 ∨ pol b = 0) :
    Local S (a*b) := by
  have left (u v : V → F) (k : pol u = 0) (m : pol v ∈ S) : Local S (u*v) := by
    obtain ⟨l,r⟩ := affine_parts k
    exact ⟨u 0 • v,by rw [map_smul]; exact S.smul_mem _ m,l,fun x hx => by
      rw [Pi.mul_apply,r x,hx,zero_add]; rfl⟩
  rcases e with e|e
  · exact left a b e hb
  rw [mul_comm]
  exact left b a e ha

/-- Forget local certificates, retaining all gate dependencies. -/
theorem LocalTrace.forget (t : LocalTrace s S) : Trace false s S := by
  induction t with
  | nil => exact .nil
  | gate _ a b ha hb _ ih => exact ih.gate a b ha hb (by simp)

/-- Every parallel program admits local replacements. -/
theorem of_parallel (t : Trace true s S) : LocalTrace s S := by
  induction t with
  | nil => exact .nil
  | gate _ a b ha hb e ih => exact ih.gate a b ha hb (one_sided ha hb (.inl (e rfl).1))

variable [FiniteDimensional F V]

private def feasible (u : V → F) (n : ℕ) :=
  ∃ U : Submodule F V, finrank F V ≤ finrank F U + n ∧ ∀ x ∈ U, ∀ y ∈ U, pol u x y = 0

omit [FiniteDimensional F V] in
private theorem possible (u : V → F) : ∃ n, feasible u n := by
  refine ⟨finrank F V,⊥,by simp,?_⟩
  simp only [mem_bot]
  rintro _ rfl _ rfl
  change u (0+0) + u 0 + u 0 + u 0 = 0
  rw [zero_add,twice,zero_add,twice]

open Classical in
private noncomputable def price (u : V → F) := Nat.find (possible u)

omit [FiniteDimensional F V] in
private theorem free (m : pol f = 0) : price f = 0 := by
  classical
  exact Nat.eq_zero_of_le_zero (Nat.find_min' (possible f) (show feasible f 0 from
    ⟨⊤,by simp,by simp [m]⟩))

private theorem restrict (l : Dual F V) (e : ∀ x, l x = 0 → f x = h x) :
    price f ≤ price h + 1 := by
  classical
  obtain ⟨U,d,k⟩ := (show feasible h (price h) from Nat.find_spec (possible h))
  let W := U ⊓ l.ker
  refine Nat.find_min' (possible f) (show feasible f (price h + 1) from ⟨W,?_,?_⟩)
  · have i := finrank_sup_add_finrank_inf_eq U l.ker
    have j := l.finrank_range_add_finrank_ker
    have r := l.range.finrank_le
    rw [Module.finrank_self] at r
    have b := (U ⊔ l.ker : Submodule F V).finrank_le
    unfold W
    omega
  intro x hx y hy
  have m := k x hx.1 y hy.1
  change f (x+y) + f x + f y + f 0 = 0
  rw [e _ (W.add_mem hx hy).2,e _ hx.2,e _ hy.2,e _ (map_zero _)]
  exact m

omit [Module F V] [FiniteDimensional F V] in
private theorem split {p : V → F} (m : pol f ∈ push S p) :
    pol f ∈ S ∨ ∃ u, pol u ∈ S ∧ f = u+p := by
  obtain ⟨u,h,c,rfl⟩ := (readout _ _ _).mp m
  rcases (show ∀ x : F, x = 0 ∨ x = 1 by decide) c with rfl|rfl
  · left; simpa using h
  exact .inr ⟨u,h,by rw [one_smul]⟩

private theorem control (t : LocalTrace s S) (m : pol f ∈ S) (n : pol h ∈ S) :
    price f + price h + price (f+h) ≤ 2*s := by
  induction t generalizing f h with
  | nil => rw [free m,free n,free (by rw [map_add,show pol f = 0 from m,show pol h = 0 from n,add_zero])]
  | @gate s S _ a b _ _ k ih =>
    obtain ⟨v,d,l,e⟩ := k
    have step (u : V → F) (r : pol u ∈ S) : pol (u+v) ∈ S := by
      rw [map_add]; exact S.add_mem r d
    have z (u : V → F) : price (u+a*b) ≤ price (u+v)+1 :=
      restrict l fun x hx => by simp only [Pi.add_apply,e x hx]
    rcases split m with mf|⟨u,mf,rfl⟩ <;> rcases split n with mh|⟨w,mh,rfl⟩
    · have := ih mf mh; omega
    · have i := ih mf (step w mh)
      rw [← add_assoc f w] at i ⊢
      have := z w
      have := z (f+w)
      omega
    · have i := ih (step u mf) mh
      rw [add_right_comm u v] at i
      rw [add_right_comm u (a*b)]
      have := z u
      have := z (u+h)
      omega
    · have i := ih (step u mf) (step w mh)
      rw [add_add_add_comm u v w v,twice,add_zero] at i
      rw [add_add_add_comm u (a*b) w (a*b),twice,add_zero]
      have := z u
      have := z w
      omega

private theorem lower (a : Quad f) : cost f ≤ price f := by
  classical
  obtain ⟨U,d,k⟩ := (show feasible f (price f) from Nat.find_spec (possible f))
  have e := isotropic_rank a U k
  rw [(scalar a).1] at e
  omega

/-- The three half ranks charge each locally replaceable AND at most twice. -/
theorem local_bound (t : LocalTrace s S) (a : Quad f) (b : Quad h)
    (m : pol f ∈ S) (n : pol h ∈ S) : cost f + cost h + cost (f+h) ≤ 2*s := by
  have := control t m n
  have := lower a
  have := lower b
  have := lower (a.add b)
  omega

end Incidence.BooleanQuadratic.Pairs
