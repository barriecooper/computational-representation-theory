module

public import CRT.Representations.Summands.Cells
public import CRT.Representations.Summands.Evaluation
public import CRT.Algebraic.Deformation.SectionPrice

/-! # Ordered endpoint pairs in the common-section obstruction -/

@[expose] public section
noncomputable section
namespace Incidence.Extension.Sequence
open Summands LinearMap
variable {I N E Q J K : Type} [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup Q] [Module ℂ Q] [FiniteDimensional ℂ Q]
  (S : Sequence ℂ I N E Q)

abbrev lowerRep : Rep I := ⟨N,S.lower⟩
abbrev baseRep : Rep I := ⟨Q,fun i => (S.act i).2⟩

variable [Fintype J] [Fintype K] (A : Blocks S.lowerRep J) (B : Blocks S.baseRep K)

theorem boundary_rows (p : J × K) (h : Q →ₗ[ℂ] N) :
    rows A B p (S.boundary h) = differential (A.obj p.1) (B.obj p.2) (cut A B p h) :=
  separate A B p h

def components := classEquiv A B S.obstruction

theorem independent_blocks {s : Q →ₗ[ℂ] E} (hs : ∀ q, S.π (s q) = q) :
    classes A B (S.error s) = S.components A B :=
  congrArg (classEquiv A B) (S.independent hs)

theorem split_iff : Common S.π S.act ↔ ∀ p, S.components A B p = 0 := by
  rw [← S.vanishes]
  constructor
  · intro h p
    exact congrFun ((congrArg (classEquiv A B) h).trans (map_zero _)) p
  · intro h
    apply (classEquiv A B).injective
    exact (show classEquiv A B S.obstruction = 0 from funext h).trans (map_zero _).symm

/-- Every entry between two chosen types uses the very same operator. -/
theorem repeated {U V : Rep I} (p : J × K)
    (a : Iso (A.obj p.1) U) (b : Iso V (B.obj p.2)) (h : Q →ₗ[ℂ] N) (i : I) :
    a.fwd.comp ((rows A B p (S.boundary h) i).comp b.fwd) =
      differential U V (a.fwd.comp ((cut A B p h).comp b.fwd)) i := by
  rw [S.boundary_rows]
  ext x
  simp only [differential,coe_mk,AddHom.coe_mk,comp_apply,LinearMap.sub_apply,map_sub,a.fw i,b.fw i]

/-- Any independent list of sections can be matched in the indicated rows
by one section of the original sequence. No decomposition of E is used. -/
theorem combine (s : J × K → Q →ₗ[ℂ] E) (hs : ∀ p q, S.π (s p q) = q) :
    ∃ t : Q →ₗ[ℂ] E, (∀ q, S.π (t q) = q) ∧
      ∀ p, rows A B p (S.error t) = rows A B p (S.error (s p)) := by
  choose h e using fun p => S.difference (hs p) S.lift_eq
  let r := rebuild A B (fun p => cut A B p (h p))
  let t := S.lift + S.inc.comp r
  have ht : ∀ q, S.π (t q) = q := by simp [t,S.lift_eq,S.zero_inc]
  have d : S.error t = S.error S.lift + S.boundary r := by
    ext i q
    apply S.mono
    change S.inc (S.error t i q) = S.inc (S.error S.lift i q +
      (S.lower i (r q) - r ((S.act i).2 q)))
    rw [S.factor ht,map_add,S.factor S.lift_eq,map_sub,← S.left]
    simp only [t,LinearMap.add_apply,comp_apply,map_add]
    abel
  refine ⟨t,ht,fun p => ?_⟩
  have eq : rows A B p (S.boundary r) = rows A B p (S.boundary (h p)) := by
    rw [S.boundary_rows,S.boundary_rows]
    unfold r
    rw [cut_rebuild]
  rw [d,map_add,eq,e,map_sub,add_sub_cancel]

variable {H : J × K → Type} [∀ p, NormedAddCommGroup (H p)]
  [∀ p, InnerProductSpace ℂ (H p)] [∀ p, FiniteDimensional ℂ (H p)]
  (C : ∀ p, (I → Cell A B p) →ₗ[ℂ] H p)

def orthogonalChart : (I → Q →ₗ[ℂ] N) →ₗ[ℂ] PiLp 2 H :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp
    (LinearMap.pi fun p => (C p).comp (rows A B p))

omit [∀ p, FiniteDimensional ℂ (H p)] in
theorem chart_injective (h : ∀ p, Function.Injective (C p)) :
    Function.Injective (S.orthogonalChart A B C) := by
  intro d e a
  apply row_ext A B
  intro p
  exact h p (congrArg (fun z : PiLp 2 H => z p) a)

/-- Each projected global least-squares problem uses only the corresponding
small differential, even if the marking of the middle term is complicated. -/
theorem local_residual (p : J × K) :
    S.residual ((C p).comp (rows A B p)) =
      C p (rows A B p (S.error S.lift)) -
        (range ((C p).comp (differential (A.obj p.1) (B.obj p.2)))).starProjection
          (C p (rows A B p (S.error S.lift))) := by
  have e : range (((C p).comp (rows A B p)).comp S.boundary) =
      range ((C p).comp (differential (A.obj p.1) (B.obj p.2))) := by
    ext x
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨cut A B p h,congrArg (C p) (S.boundary_rows A B p h).symm⟩
    · rintro ⟨u,rfl⟩
      let h := (A.inc p.1).comp (u.comp (B.out p.2))
      have eq : cut A B p h = u := by
        ext y
        simp [cut,h,A.diag,B.diag]
      refine ⟨h,?_⟩
      change C p (rows A B p (S.boundary h)) = _
      rw [S.boundary_rows,eq]
      rfl
  let y := C p (rows A B p (S.error S.lift))
  exact congrArg (fun L : Submodule ℂ (H p) => y - L.starProjection y) e

/-- One actual section realizes every separately projected residual. -/
theorem simultaneous_minima :
    ∃ t : Q →ₗ[ℂ] E, (∀ q, S.π (t q) = q) ∧ ∀ p,
      C p (rows A B p (S.error t)) = S.residual ((C p).comp (rows A B p)) := by
  choose s hs eq using fun p => S.attained ((C p).comp (rows A B p))
  obtain ⟨t,ht,r⟩ := S.combine A B s hs
  exact ⟨t,ht,fun p => (congrArg (C p) (r p)).trans (eq p)⟩

theorem additive_price {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] (D : (I → Q →ₗ[ℂ] N) →ₗ[ℂ] G)
    (orth : ∀ e, ‖D e‖^2 = ∑ p, ‖C p (rows A B p e)‖^2) :
    ‖S.residual D‖^2 = ∑ p, ‖S.residual ((C p).comp (rows A B p))‖^2 := by
  apply le_antisymm
  · obtain ⟨s,h,e⟩ := S.simultaneous_minima A B C
    calc
      _ ≤ ‖D (S.error s)‖^2 := by
        rw [S.pythagoras D h]
        exact le_add_of_nonneg_right (sq_nonneg _)
      _ = _ := by rw [orth]; simp only [e]
  · obtain ⟨s,h,e⟩ := S.attained D
    rw [← e,orth]
    apply Finset.sum_le_sum
    intro p _
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq
      (S.pythagoras ((C p).comp (rows A B p)) h).symm

theorem orthogonal_price :
    ‖S.residual (S.orthogonalChart A B C)‖^2 =
      ∑ p, ‖S.residual ((C p).comp (rows A B p))‖^2 :=
  S.additive_price A B C _ (fun e => PiLp.norm_sq_eq_of_L2 _ (S.orthogonalChart A B C e))

theorem orthogonal_residual (p : J × K) :
    S.residual (S.orthogonalChart A B C) p =
      S.residual ((C p).comp (rows A B p)) := by
  obtain ⟨s,h,e⟩ := S.simultaneous_minima A B C
  let D := S.orthogonalChart A B C
  have a : ‖D (S.error s)‖^2 = ‖S.residual D‖^2 := by
    rw [show ‖D (S.error s)‖^2 = ∑ j, ‖C j (rows A B j (S.error s))‖^2 from
      PiLp.norm_sq_eq_of_L2 _ (D (S.error s)),S.orthogonal_price A B C]
    simp only [e]
  have z := S.pythagoras D h
  rw [a,eq_comm,add_eq_left,sq_eq_zero_iff,norm_eq_zero,sub_eq_zero] at z
  exact (congrArg (fun y : PiLp 2 H => y p) z.symm).trans (e p)

theorem indecomposable_test :
    ∃ (J K : Type) (_ : Fintype J) (_ : Fintype K)
      (A : Blocks S.lowerRep J) (B : Blocks S.baseRep K),
      (∀ j, Indecomp (A.obj j)) ∧ (∀ k, Indecomp (B.obj k)) ∧
      (Common S.π S.act ↔ ∀ p, S.components A B p = 0) := by
  obtain ⟨J,t,A,a⟩ := decompose S.lowerRep
  obtain ⟨K,u,B,b⟩ := decompose S.baseRep
  exact ⟨J,K,t,u,A,B,a,b,S.split_iff A B⟩

end Incidence.Extension.Sequence
