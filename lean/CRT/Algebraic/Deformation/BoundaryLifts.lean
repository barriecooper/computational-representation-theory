module

public import CRT.Algebraic.Deformation.HigherResponse

/-! # Output obstructions after eliminating every order of a polynomial arc -/

@[expose] public section
namespace Incidence.PortJet
noncomputable section
open Polynomial

variable {V W R L U : Type} [CommRing R] [AddCommGroup U] [Module R U]
  {P : RootedPorts V} {Q : RootedPorts W} (D : P.Decorated L) (p : Rules L R)
  (wf : WellFounded P.toOperandPorts.Depends)

def correction (x : V → R) (a : External V R) :=
  pack x (fun v => (a v).1) (fun v => (a v).2)

theorem forced (z : V → Bank R) (x r : V → R) (a : External V R) :
    jacobian D p z (correction x a) = -r ↔
      x = solve D p wf z a - (internalEquiv D p wf z).symm r := by
  have eq : correction x a = pack x 0 0 + external a := by
    funext v
    exact Prod.ext (add_zero _).symm (zero_add (a v)).symm
  rw [eq,map_add]
  let T := internalEquiv D p wf z
  change T x + jacobian D p z (external a) = -r ↔
    x = T.symm (-jacobian D p z (external a)) - T.symm r
  rw [← map_sub,T.eq_symm_apply,eq_sub_iff_add_eq]
  rw [← add_eq_zero_iff_eq_neg,← add_eq_zero_iff_eq_neg,add_right_comm]

/-- The desired increment in output, adjusted for the old order-n
residual. If the existing arc already has an order-n term, request
the difference from that term. -/
def demand (a : V → Bank R[X]) (n : ℕ) (y : Fin P.outputCount → R) :=
  y + (internalEquiv D p wf (termAt a 0)).symm (rowCoeff D p a n) ∘ P.output

theorem boundary_lift (T : U →ₗ[R] External V R) (a : V → Bank R[X])
    (n : ℕ) (hn : 0 < n) (low : ∀ k < n, rowCoeff D p a k = 0)
    (y : Fin P.outputCount → R) :
    (∃ u x, x ∘ P.output = y ∧
      ∀ k ≤ n, rowCoeff D p (extendArc a n (correction x (T u))) k = 0) ↔
      demand D p wf a n y ∈ ((PortJet.read D p wf (termAt a 0)).comp T).range := by
  have next (u : U) (x : V → R) :
      (∀ k ≤ n, rowCoeff D p (extendArc a n (correction x (T u))) k = 0) ↔
      x = solve D p wf (termAt a 0) (T u) -
        (internalEquiv D p wf (termAt a 0)).symm (rowCoeff D p a n) := by
    rw [← forced]
    constructor
    · intro h
      have e := h n le_rfl
      rwa [recurrence D p _ _ hn _ n le_rfl,ite_eq_left rfl,add_comm,add_eq_zero_iff_eq_neg] at e
    intro h k hk
    rw [recurrence D p _ _ hn _ k hk]
    split
    · subst k; rw [h,add_neg_cancel]
    rw [low k (by omega),add_zero]
  constructor
  · rintro ⟨u,x,h,e⟩
    rw [(next u x).mp e] at h
    exact ⟨u,sub_eq_iff_eq_add.mp
      (show PortJet.read D p wf (termAt a 0) (T u) - _ = y from h)⟩
  rintro ⟨u,h⟩
  refine ⟨u,_,?_,(next u _).mpr rfl⟩
  exact sub_eq_iff_eq_add.mpr h

variable {D} {E : Q.Decorated L}

theorem inverse_pull (f : D.Map E) (wq : WellFounded Q.toOperandPorts.Depends)
    (z : W → Bank R) (r : W → R) :
    (internalEquiv D p wf (z ∘ f.vertex)).symm (r ∘ f.vertex) =
      (internalEquiv E p wq z).symm r ∘ f.vertex := by
  rw [LinearEquiv.symm_apply_eq]
  have h := internal_pull p f z ((internalEquiv E p wq z).symm r)
  exact (congrArg (fun x => x ∘ f.vertex)
    ((internalEquiv E p wq z).apply_symm_apply r).symm).trans h.symm

theorem demand_pull (f : D.Map E) (wq : WellFounded Q.toOperandPorts.Depends)
    (a : W → Bank R[X]) (n : ℕ) (y : Fin Q.outputCount → R) :
    demand D p wf (a ∘ f.vertex) n (y ∘ Fin.cast f.count) =
      demand E p wq a n y ∘ Fin.cast f.count := by
  unfold demand
  rw [natural p f]
  have e : termAt (a ∘ f.vertex) 0 = termAt a 0 ∘ f.vertex := rfl
  rw [e,inverse_pull p wf f wq]
  funext j
  simp [f.output]

theorem tied_iff (f : D.Map E) (wq : WellFounded Q.toOperandPorts.Depends)
    (T : U →ₗ[R] External W R) (a : W → Bank R[X]) (n : ℕ) (y : Fin Q.outputCount → R) :
    demand D p wf (a ∘ f.vertex) n (y ∘ Fin.cast f.count) ∈
      ((PortJet.read D p wf (termAt (a ∘ f.vertex) 0)).comp
        ((copy R (R × R) f.vertex).comp T)).range ↔
    demand E p wq a n y ∈ ((PortJet.read E p wq (termAt a 0)).comp T).range := by
  rw [demand_pull p wf f wq]
  have eq (u : U) :
      PortJet.read D p wf (termAt (a ∘ f.vertex) 0) (copy R (R × R) f.vertex (T u)) =
      PortJet.read E p wq (termAt a 0) (T u) ∘ Fin.cast f.count :=
    read_pull p wf f wq (termAt a 0) (T u)
  constructor
  · rintro ⟨u,h⟩
    have k := (eq u).symm.trans h
    refine ⟨u,funext fun j => ?_⟩
    obtain ⟨i,rfl⟩ := (finCongr f.count).surjective j
    exact congrFun k i
  rintro ⟨u,h⟩
  exact ⟨u,(eq u).trans (congrArg (fun x => x ∘ Fin.cast f.count) h)⟩

end
end Incidence.PortJet
