module

public import CRT.Representations.Summands.Reconstruction
public import CRT.Representations.Summands.ProbePresentation

/-! # Computing a coend from pointwise relations -/

@[expose] public section
noncomputable section
namespace Incidence.Probes
open CategoryTheory
universe u
variable {k : Type} [Field k] {C : Type u} [Category.{0} C] [Preadditive C] [Linear k C]
  {T J L : Type} {P : T → C} {A B X : C}

structure Pointwise (P : T → C) (d : A ⟶ B) (q : B ⟶ X) : Prop where
  zero : d ≫ q = 0
  lift : ∀ i (f : P i ⟶ X), ∃ b : P i ⟶ B, b ≫ q = f
  rel : ∀ i (b : P i ⟶ B), b ≫ q = 0 → ∃ a : P i ⟶ A, a ≫ d = b

namespace Pointwise
variable (F : Realization k C) {d : A ⟶ B} {q : B ⟶ X} (H : Pointwise P d q)

abbrev Coker (F : Realization k C) (d : A ⟶ B) := F.V B ⧸ LinearMap.range (F.map d)

def value (d : A ⟶ B) (i : T) : (P i ⟶ B) →ₗ[k] F.V (P i) →ₗ[k] Coker F d :=
  F.map.compr₂ (LinearMap.range (F.map d)).mkQ

include H in
theorem same (i : T) (b c : P i ⟶ B) (e : b ≫ q = c ≫ q) :
    value (P := P) F d i b = value (P := P) F d i c := by
  rw [← sub_eq_zero,← map_sub]
  obtain ⟨a,ha⟩ := H.rel i (b-c) (by simp [e])
  rw [← ha]
  apply LinearMap.ext
  intro v
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨F.map a v,(F.comp a d v).symm⟩

def pick (H : Pointwise P d q) (i : T) (f : P i ⟶ X) := (H.lift i f).choose

theorem picked (i : T) (f : P i ⟶ X) : H.pick i f ≫ q = f := (H.lift i f).choose_spec

def balanced (H : Pointwise P d q) : Balanced P X F (Coker F d) where
  pair i :=
    { toFun := fun f => value (P := P) F d i (H.pick i f)
      map_add' := by
        intro f g
        rw [← map_add]
        apply H.same
        simp [picked]
      map_smul' := by
        intro r f
        rw [RingHom.id_apply,← map_smul]
        apply H.same
        rw [Linear.smul_comp,picked,picked] }
  slide := by
    intro i j a f v
    have e := H.same F i (H.pick i (a ≫ f)) (a ≫ H.pick j f) (by simp [picked])
    exact (DFunLike.congr_fun e v).trans
      (congrArg (LinearMap.range (F.map d)).mkQ (F.comp a _ v))

variable [DecidableEq T] [Fintype J] [Fintype L]
  (R : Resolution P A J) (S : Resolution P B L)

def read (H : Pointwise P d q) := descend (H.balanced F)

theorem read_pair (i : T) (b : P i ⟶ B) (v : F.V (P i)) :
    H.read F ((generators P X F).pair i (b ≫ q) v) =
      (LinearMap.range (F.map d)).mkQ (F.map b v) := by
  rw [read,descend_apply]
  exact DFunLike.congr_fun (H.same F i _ b (H.picked i _)) v

def send (S : Resolution P B L) (q : B ⟶ X) : F.V B →ₗ[k] Coend P X F :=
  (transport P F q).comp (reconstruction F S).symm.toLinearMap

theorem send_pair (i : T) (b : P i ⟶ B) (v : F.V (P i)) :
    send F S q (F.map b v) = (generators P X F).pair i (b ≫ q) v := by
  have e : (reconstruction F S).symm (F.map b v) = (generators P B F).pair i b v := by
    apply (reconstruction F S).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (eval_pair P F i b v).symm
  change transport P F q ((reconstruction F S).symm _) = _
  rw [e,transport_pair]

include R H in
theorem kills : LinearMap.range (F.map d) ≤ LinearMap.ker (send F S q) := by
  rintro _ ⟨x,rfl⟩
  rw [LinearMap.mem_ker,← total R F x,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [← F.comp,send_pair,Category.assoc,H.zero]
  simp

def back (H : Pointwise P d q) (R : Resolution P A J) (S : Resolution P B L) :
    Coker F d →ₗ[k] Coend P X F :=
  (LinearMap.range (F.map d)).liftQ (send F S q) (H.kills F R S)

def comparison (H : Pointwise P d q) (R : Resolution P A J) (S : Resolution P B L) :
    Coend P X F ≃ₗ[k] Coker F d :=
  LinearEquiv.ofLinearMap (H.read F) (H.back F R S)
    (by
      apply LinearMap.ext
      intro u
      induction u using Submodule.Quotient.induction_on with
      | _ x =>
        change H.read F (send F S q x) = (LinearMap.range (F.map d)).mkQ x
        rw [← total S F x,map_sum,map_sum,map_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [send_pair,read_pair])
    (by
      apply on_generators
      intro i f v
      obtain ⟨b,rfl⟩ := H.lift i f
      rw [LinearMap.comp_apply,read_pair]
      exact send_pair F S i b v)

def induced (H : Pointwise P d q) : Coker F d →ₗ[k] F.V X :=
  (LinearMap.range (F.map d)).liftQ (F.map q) (by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker,← F.comp,H.zero,map_zero]
    rfl)

include R S in
theorem evaluation :
    evalAt P F X = (H.induced F).comp (H.comparison F R S).toLinearMap := by
  apply on_generators
  intro i f v
  obtain ⟨b,rfl⟩ := H.lift i f
  rw [eval_pair,F.comp]
  change _ = H.induced F (H.read F _)
  rw [read_pair]
  rfl

include R S in
theorem evaluation_iff :
    Function.Bijective (evalAt P F X) ↔ Function.Bijective (H.induced F) := by
  rw [H.evaluation F R S]
  exact (H.comparison F R S).bijective.of_comp_iff (H.induced F)

include S in
theorem evaluation_range (q : B ⟶ X)
    (lift : ∀ i (f : P i ⟶ X), ∃ b : P i ⟶ B, b ≫ q = f) :
    LinearMap.range (evalAt P F X) = LinearMap.range (F.map q) := by
  let m := (LinearMap.range (F.map q)).mkQ
  have e : m.comp (evalAt P F X) = 0 := by
    apply on_generators
    intro i f v
    obtain ⟨b,rfl⟩ := lift i f
    rw [LinearMap.comp_apply,eval_pair,F.comp]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mp (DFunLike.congr_fun e u)
  · rintro _ ⟨x,rfl⟩
    refine ⟨send F S q x,?_⟩
    rw [← total S F x,map_sum,map_sum,map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [send_pair,eval_pair,F.comp]

include R S H in
theorem injective_iff :
    Function.Injective (evalAt P F X) ↔
      LinearMap.ker (F.map q) ≤ LinearMap.range (F.map d) := by
  rw [H.evaluation F R S]
  constructor
  · intro inj x hx
    have a : Function.Injective (H.induced F) :=
      by
        intro u v h
        obtain ⟨s,rfl⟩ := (H.comparison F R S).surjective u
        obtain ⟨t,rfl⟩ := (H.comparison F R S).surjective v
        exact congrArg (H.comparison F R S) (inj h)
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply a
    rw [map_zero]
    exact LinearMap.mem_ker.mp hx
  · intro e
    have a : Function.Injective (H.induced F) := by
      rw [← LinearMap.ker_eq_bot]
      exact Submodule.ker_liftQ_eq_bot _ _ _ e
    exact a.comp (H.comparison F R S).injective

end Pointwise
end Incidence.Probes
