module

public import CRT.Representations.Summands.Diagram
public import CRT.Homological.Quivers.Results.Diamond.Hom

/-! # Detecting actual diamonds in arbitrary ambient diagrams -/

@[expose] public section
noncomputable section
namespace Incidence.DiamondRepresentation
open Summands Summands.Diagram LinearMap Module

abbrev model (M : Representation) : Data source target where
  F _ := ℂ
  arrow e := (M e) • LinearMap.id

def vertices (M N : Representation) : Hom M N ≃ₗ[ℂ] Maps (model M) (model N) :=
  LinearEquiv.ofBijective
    { toFun := fun f => ⟨fun v => f.val v • LinearMap.id,by
        intro e x
        have h := (mem_Hom _ _ _).mp f.property e
        change f.val (target e) * (M e * x) = N e * (f.val (source e) * x)
        rw [← mul_assoc,← mul_assoc,h]⟩
      map_add' := by intro f g; ext; simp
      map_smul' := by intro c f; ext; simp }
    (by
      constructor
      · intro f g h
        apply Subtype.ext
        funext v
        have a := congrArg (fun u : Maps (model M) (model N) => u.val v 1) h
        change f.val v * 1 = g.val v * 1 at a
        simpa using a
      · intro g
        have r (v) (x : ℂ) : g.val v x = g.val v 1 * x := by
          simpa [mul_comm] using (g.val v).map_smul x (1 : ℂ)
        refine ⟨⟨fun v => g.val v 1,(mem_Hom _ _ _).mpr ?_⟩,?_⟩
        · intro e
          have a := g.property e 1
          change g.val (target e) (M e * 1) = N e * g.val (source e) 1 at a
          rw [mul_one,r] at a
          exact a.symm
        · apply Subtype.ext
          funext v
          exact LinearMap.ext fun x => (r v x).symm)

def embed (M N : Representation) : Hom M N ≃ₗ[ℂ] Summands.Hom (total (model M)) (total (model N)) :=
  (vertices M N).trans (equivalence _ _)

theorem embed_apply (M N : Representation) (f : Hom M N) (x : Fin 4 → ℂ) (v : Fin 4) :
    (embed M N f).val x v = f.val v * x v := rfl

abbrev diamond (a : ℂ) := total (model (actual a))

theorem ambient_hom (a b : ℂ) :
    finrank ℂ (Summands.Hom (diamond a) (diamond b)) = if a = b then 1 else 0 :=
  (embed (actual a) (actual b)).finrank_eq.symm.trans (actual_hom_finrank _ _)

theorem atom (a : ℂ) : Indecomp (diamond a) := by
  apply (idempotents (by change Nontrivial (Fin 4 → ℂ); infer_instance)).mpr
  intro f m e
  obtain ⟨u,h⟩ := (embed (actual a) (actual a)).surjective ⟨f,m⟩
  have d (x : Fin 4 → ℂ) v : f x v = u.val v * x v := by
    rw [← show (embed _ _ u).val = f from congrArg Subtype.val h]
    rfl
  by_contra z
  apply actual_indecomposable a
  refine ⟨u.val,(mem_Hom _ _ _).mp u.property,?_,?_,?_⟩
  · intro v
    have t := congrFun (DFunLike.congr_fun (show f * f = f from e) (fun _ => 1)) v
    change f (f _) v = f _ v at t
    simpa only [d,mul_one] using t
  · intro t
    exact z (.inl (LinearMap.ext fun x => funext fun v => by simp [d,t]; rfl))
  · intro t
    exact z (.inr (LinearMap.ext fun x => funext fun v => by simp [d,t]))

theorem bricks {T : Type} (p : T → ℂ) (hp : Function.Injective p) :
    Orthogonal (diamond ∘ p) where
  scalar := by
    intro t f
    obtain ⟨u,rfl⟩ := (embed (actual (p t)) (actual (p t))).surjective f
    have e := ((actual_commutes _ _ _).mp ((mem_Hom _ _ _).mp u.property)).1
    refine ⟨u.val 0,LinearMap.ext fun x => funext fun v => ?_⟩
    exact congrArg (fun c : ℂ => c * x v) (congrFun e v)
  disjoint := by
    intro s t n f
    obtain ⟨u,rfl⟩ := (embed (actual (p s)) (actual (p t))).surjective f
    obtain ⟨e,z⟩ := (actual_commutes _ _ _).mp ((mem_Hom _ _ _).mp u.property)
    have y := (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr (hp.ne n))
    exact LinearMap.ext fun x => funext fun v => by rw [embed_apply,e,y,zero_mul]; rfl

theorem evaluate_diamonds {T J : Type} [Fintype T] [DecidableEq T] [Fintype J]
    (p : T → ℂ) (hp : Function.Injective p) (l : J → T) :
    Function.Bijective (evaluation (diamond ∘ p) (direct ((diamond ∘ p) ∘ l))) := by
  classical
  exact canonical (bricks p hp) (present _ l)

/-- The input needs no decomposition. Solve the two vertex-square systems,
then take the scalar of each composite at vertex zero. -/
theorem arrow_rank (a : ℂ) (X : Data source target) {J K : Type}
    [Fintype J] [Fintype K] [DecidableEq J]
    (u : Basis J ℂ (Maps (model (actual a)) X)) (v : Basis K ℂ (Maps X (model (actual a)))) :
    (Matrix.of fun i j => (v i).val 0 ((u j).val 0 1)).rank =
      mult (diamond a) (total X) := by
  rw [← matrix_rank (u.map (equivalence _ _)) (v.map (equivalence _ _))]
  congr 1
  ext i j
  let f := equivalence _ _ (u j)
  let g := equivalence _ _ (v i)
  obtain ⟨c,h⟩ := (bricks id Function.injective_id).scalar a ⟨_,chain g.property f.property⟩
  change g.val (f.val (fun _ => 1)) 0 = res (diamond a) (g.val.comp f.val)
  change g.val.comp f.val = c • (1 : End ℂ (diamond a).V) at h
  have r := congrFun (DFunLike.congr_fun h (fun _ => 1)) 0
  change g.val (f.val (fun _ => 1)) 0 = c * 1 at r
  rw [r,h,map_smul,res_one (atom a)]
  rfl

theorem same (a b : ℂ) : Nonempty (Iso (diamond a) (diamond b)) ↔ a = b := by
  constructor
  · rintro ⟨e⟩
    by_contra n
    have z : e.fwd = 0 := (bricks id Function.injective_id).disjoint a b n ⟨_,e.fw⟩
    have r := e.left (fun _ => 1)
    rw [z,LinearMap.zero_apply,map_zero] at r
    exact zero_ne_one (α := ℂ) (congrFun r 0)
  · rintro rfl
    exact ⟨1,1,one_map _,one_map _,fun _ => rfl,fun _ => rfl⟩

open scoped Classical in
theorem repetitions {J : Type} [Fintype J] (p : J → ℂ) (a : ℂ) :
    mult (diamond a) (direct (diamond ∘ p)) = Fintype.card {j // a = p j} := by
  let A := standard (diamond ∘ p)
  rw [count A (atom a) (fun j => atom (p j))]
  exact Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl J) fun j => same a (p j))

end Incidence.DiamondRepresentation
