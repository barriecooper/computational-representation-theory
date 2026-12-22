module

public import CRT.Boolean.Quadratic.RestrictedClosure

/-!
# A common lift criterion for parallel replacement

An anchor is an auxiliary function representing the high direction.
It need not be available. Each product must reduce to one wedge modulo
its two operands and the anchor. The proof never executes the anchor.
-/

@[expose] public section

namespace Incidence.BooleanQuadratic

open Module Submodule
variable {V : Type} [AddCommGroup V] [Module F V]

/-- Local replacement condition on the quadratic operands allowed in A.
Only products lying in the proposed final store are relevant. -/
def Anchored (A : Space V) (t : V → F) :=
  ∀ f g, pol f ∈ core A → pol g ∈ core A → pol (f*g) ∈ A →
    ∃ (l r : Dual F V) (i j c : F),
      pol (f*g) = wedge l r + i • pol f + j • pol g + c • pol t

/-- Boolean lift in the five-coordinate cubic case. The equality is
pointwise, including all lower terms created by repeated variables. -/
theorem cubic_lift (x y z a c b : F) :
    (x*y+z)*(x*a+b*y*z+c) = z*(c+b*y)+x*(y*(a+c+b*z)+z*a) := by
  revert x y z a c b
  decide

/-- After clearing the xa and xy coefficients, adjusting the lift by xz
and xc still costs only one wedge modulo the first operand. -/
theorem cubic_clear (x y z c : Dual F V) (g d e : F) :
    pol (fun v => z v*(c v+g*y v)+x v*(d*z v+e*c v)) =
      wedge (z+e • x) (c+g • y+d • x) +
        (e*g) • pol (fun v => x v*y v+z v) := by
  have h : (fun v => z v*(c v+g*y v)+x v*(d*z v+e*c v)) =
      ⇑(z+e • x) * ⇑(c+g • y+d • x) +
      (e*g) • (fun v => x v*y v+z v) + ⇑((e*d) • x + (e*g) • z) := by
    funext v
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul]
    exact (show ∀ x y z c g d e : F, z*(c+g*y)+x*(d*z+e*c) =
      (z+e*x)*(c+g*y+d*x)+e*g*(x*y+z)+(e*d*x+e*g*z) by decide) _ _ _ _ _ _ _
  rw [h, map_add, affine_of_linear, add_zero, map_add, pol_mul, map_smul]

omit [Module F V] in
/-- A high direction cannot contribute to a quadratic readout over a low store. -/
theorem drop_anchor {B : Space V} {t : V → F} (bad : ¬ Quad t)
    (low : B ≤ additive V) (u : V → F) (h : pol u ∈ push B t)
    (q : Quad u) : pol u ∈ B := by
  obtain ⟨v,m,c,rfl⟩ := (readout B t u).mp h
  rcases (show ∀ x : F, x = 0 ∨ x = 1 by decide) c with rfl|rfl
  · simpa using m
  rw [one_smul] at q
  have a := ((mem_additive _).mp (low m)).add q
  rw [← add_assoc, twice, zero_add] at a
  exact (bad a).elim

/-- Simulate one gate at a time, carrying the unused anchor only in the
containment invariant. Quadratic operands always lift without it. -/
theorem QuadraticInputs.simulate {s : ℕ} {A P : Space V} {t : V → F}
    (h : QuadraticInputs s P) (sub : P ≤ A) (bad : ¬ Quad t) (localize : Anchored A t) :
    ∃ B, Trace true s B ∧ B ≤ additive V ∧ P ≤ push B t := by
  induction h with
  | nil => exact ⟨⊥,.nil,bot_le,bot_le⟩
  | @gate n S _ f g hf hg qf qg ih =>
    have e : S ≤ A := le_trans (show S ≤ push S (f*g) from le_sup_left) sub
    obtain ⟨B,hb,low,m⟩ := ih e
    have a := drop_anchor bad low f (m hf) qf
    have b := drop_anchor bad low g (m hg) qg
    obtain ⟨l,r,i,j,c,z⟩ := localize f g ⟨e hf,(mem_additive _).mpr qf⟩
      ⟨e hg,(mem_additive _).mpr qg⟩ (sub (mem_sup_right (subset_span (Set.mem_singleton _))))
    let C := push B (⇑l * ⇑r)
    have inc : B ≤ C := le_sup_left
    have w : wedge l r ∈ C := by
      rw [← pol_mul]
      exact mem_sup_right (subset_span (Set.mem_singleton _))
    refine ⟨C,.gate hb l r (by simp [affine_of_linear]) (by simp [affine_of_linear])
      (fun _ => ⟨affine_of_linear l,affine_of_linear r⟩),?_,?_⟩
    · exact sup_le low ((span_singleton_le_iff_mem _ _).mpr
        ((mem_additive _).mpr (quad_mul l r)))
    apply sup_le (m.trans (sup_le_sup_right inc _))
    rw [span_singleton_le_iff_mem,z]
    exact add_mem (mem_sup_left (C.add_mem (C.add_mem w (C.smul_mem i (inc a)))
      (C.smul_mem j (inc b)))) (mem_sup_right (mem_span_singleton.mpr ⟨c,rfl⟩))

/-- A common anchor suffices to flatten every quadratic readout of the
given one-defect store at the same budget. -/
theorem parallel_of_anchor [Fintype V] {s : ℕ} {A : Space V} {t : V → F}
    {ι : Type} {q : ι → V → F} (hq : ∀ i, Quad (q i))
    (h : Trace false s A) (e : required q ≤ A) (d : defect A ≤ 1)
    (bad : ¬ Quad t) (localize : Anchored A t) : Computes true q s := by
  obtain ⟨B,b,low,m⟩ := ((one_defect_normal d).mp h).simulate le_rfl bad localize
  refine ⟨B,b,span_le.mpr ?_⟩
  rintro _ ⟨i,rfl⟩
  exact drop_anchor bad low _ (m (e (subset_span ⟨i,rfl⟩))) (hq i)

end Incidence.BooleanQuadratic
