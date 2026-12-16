module

public import CRT.Algebraic.Deformation.SectionPencil
public import CRT.Algebraic.Deformation.SignalAction

/-! # When a measured slot representation is exactly the successive defect -/

@[expose] public section
noncomputable section
namespace Incidence

/-- An ordered substitution fixing every output index fixes its entire cone. -/
theorem RootedPorts.Substitution.rigid {V : Type} {P : RootedPorts V}
    (f : P.Substitution P) {v : V} (h : P.Reachable v) : f.vertex v = v := by
  obtain ⟨p⟩ := h
  induction p with
  | root j =>
    obtain ⟨i,rfl⟩ := j
    exact (f.output i).symm
  | @step w _ _ i ih =>
    obtain ⟨j,rfl⟩ := i
    rw [← f.operand]
    exact (show ∀ u (e : P.arity w = P.arity u), u = w →
      P.operand u (Fin.cast e j) = P.operand w j from by
        rintro _ _ rfl; rfl) _ _ ih

namespace Gluing
open LinearMap Extension
variable {I X Y H W E Q : Type} [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup H] [Module ℂ H]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup Q] [Module ℂ Q] {A : X →ₗ[ℂ] Y} {D : X →ₗ[ℂ] H} {F : X →ₗ[ℂ] W}

theorem fixes_defect (p : Comparison A D A D)
    (h : ∀ x, A (p.state x) = A x) (q : Defect A D) : p.transport q = q := by
  obtain ⟨x,rfl⟩ := represented _ _ q
  rw [p.natural]
  exact independent _ _ (h x)

/-- If all generators fix the observations, arbitrary equivariant policy
rows still give the trivial action on both defect spaces. -/
theorem fixed_split (f : I → Filtered A D F)
    (h : ∀ i x, A ((f i).initial.state x) = A x) : (staged f).obstruction = 0 := by
  apply (staged f).vanishes.mpr
  refine ⟨_,(staged f).lift_eq,fun i q => ?_⟩
  exact (fixes_defect (f i).allRows (by rw [(f i).same]; exact h i) _).trans
    (congrArg (staged f).lift (fixes_defect (f i).initial (h i) q).symm)

/-- With no homogeneous change in the test signal, equality of defect
classes reduces to equality of observed signal values. -/
theorem faithful (h : ∀ x, A x = 0 → D x = 0) (x y : X) :
    obstruction A D x = obstruction A D y ↔ D x = D y := by
  rw [← sub_eq_zero,← map_sub,vanish,← sub_eq_zero,← map_sub]
  constructor
  · rintro ⟨z,e,m⟩
    have t := h (z-(x-y)) (by rw [map_sub,e,sub_self])
    rw [map_sub,m,zero_sub,neg_eq_zero] at t
    exact t
  · exact fun m => ⟨_,rfl,m⟩

/-- A quotient chart can ignore internal coordinates. It need not be
injective on the original state space. -/
def chart (A : X →ₗ[ℂ] Y) (D : X →ₗ[ℂ] H) (r : X →ₗ[ℂ] E) (j : E →ₗ[ℂ] X)
    (hj : ∀ u, r (j u) = u)
    (eq : ∀ x y, obstruction A D x = obstruction A D y ↔ r x = r y) :
    E ≃ₗ[ℂ] Defect A D :=
  LinearEquiv.ofBijective ((obstruction A D).comp j) (by
    constructor
    · intro x y e
      simpa only [hj] using (eq _ _).mp e
    · intro q
      obtain ⟨x,rfl⟩ := represented _ _ q
      exact ⟨r x,(eq _ _).mpr (hj _)⟩)

/-- Observe first πr, then all of r. The only detection assumption
is that a homogeneous state has zero slot projection. -/
def slotBridge (r : X →ₗ[ℂ] E) (j : E →ₗ[ℂ] X) (hj : ∀ u, r (j u) = u)
    (h : ∀ x, A x = 0 → r x = 0)
    (π : E →ₗ[ℂ] Q) (s : Q →ₗ[ℂ] E) (hs : ∀ q, π (s q) = q)
    (a : I → Pair ℂ E Q) (f : I → Filtered A (π.comp r) r)
    (state : ∀ i x, r ((f i).initial.state x) = (a i).1 (r x))
    (proj : ∀ i u, π ((a i).1 u) = (a i).2 (π u)) :
    Bridge π a (staged f).π (staged f).act := by
  let d := π.comp r
  have low := faithful (D := d) (A := A) (fun x e => by simp [d,h x e])
  have high (x y : X) : obstruction A (d.prod r) x = obstruction A (d.prod r) y ↔
      r x = r y := by
    rw [faithful (D := d.prod r) (fun z e => by simp [d,h z e])]
    exact ⟨fun e => congrArg Prod.snd e,fun e => Prod.ext (congrArg π e) e⟩
  refine ⟨chart A _ r j hj high,chart A d d (j.comp s) (by simp [d,hj,hs]) low,?_,?_,?_⟩
  · intro x
    change (first A d r).transport (obstruction A _ (j x)) = obstruction A d (j (s (π x)))
    rw [Comparison.natural]
    exact (low _ _).mpr (by simp [d,hj,hs,first])
  · intro i x
    change (f i).allRows.transport (obstruction A _ (j x)) =
      obstruction A _ (j ((a i).1 x))
    rw [Comparison.natural]
    exact (high _ _).mpr (by rw [(f i).same,state,hj,hj])
  · intro i q
    change (f i).initial.transport (obstruction A _ (j (s q))) =
      obstruction A _ (j (s ((a i).2 q)))
    rw [Comparison.natural]
    exact (low _ _).mpr (by simp [d,state,hj,proj,hs])

end Gluing

namespace PortJet
open Gluing Extension LinearMap
variable {V L E Q Y I : Type} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup Q] [Module ℂ Q] [AddCommGroup Y] [Module ℂ Y]
  {P : RootedPorts V} {D : P.Decorated L} (p : Rules L ℂ)
  (wf : WellFounded P.toOperandPorts.Depends) (z : V → Bank ℂ)
  (T : E →ₗ[ℂ] External V ℂ) (O : (V → ℂ) →ₗ[ℂ] Y)

abbrev measuredResponse (D : P.Decorated L) := O.comp ((solve D p wf z).comp T)

/-- Compare both tests through the same decorated substitution. -/
def measured (π : E →ₗ[ℂ] Q) (f : D.Map D) (base : z ∘ f.vertex = z)
    (a : Pair ℂ E Q) (t : Module.End ℂ Y)
    (slots : ∀ x, T (a.1 x) = T x ∘ f.vertex)
    (policy : ∀ x, π (a.1 x) = a.2 (π x))
    (obs : ∀ x, O (x ∘ f.vertex) = t (O x)) :
    Filtered (measuredResponse p wf z T O D) π LinearMap.id where
  allRows := signalMap p wf z T (π.prod LinearMap.id) O f base a.1
    (a.2.prodMap a.1) t slots (fun x => Prod.ext (policy x) rfl) obs
  initial := signalMap p wf z T π O f base a.1 a.2 t slots policy obs
  same := rfl

/-- Internal choices invisible to the observer cannot create an action
on the defect when all observed coordinates are reachable. -/
theorem reachable_split {H W : Type} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup W] [Module ℂ W] {M : E →ₗ[ℂ] H} {F : E →ₗ[ℂ] W}
    (f : I → D.Map D) (base : ∀ i, z ∘ (f i).vertex = z)
    (g : I → Filtered (measuredResponse p wf z T O D) M F)
    (slots : ∀ i x, T ((g i).initial.state x) = T x ∘ (f i).vertex)
    (support : ∀ x y, (∀ v, P.Reachable v → x v = y v) → O x = O y) :
    (staged g).obstruction = 0 := by
  apply fixed_split
  intro i x
  have e := solve_pull p wf (f i) wf z (T x)
  rw [base,← slots] at e
  apply support
  intro v h
  exact (congrFun e v).trans (congrArg _ ((f i).toSubstitution.rigid h))

end PortJet
end Incidence
