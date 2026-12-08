module

public import CRT.Algebraic.Affine.Interface
import Mathlib.Tactic.Abel

@[expose] public section

namespace Incidence.AffineGraph

section

variable (G : Graph (I ⊕ L) EL) (H : Graph (I ⊕ R) ER)

def extendRight : C0 I →ₗ[F₂] C0 (I ⊕ R) where
  toFun d := Sum.elim d 0
  map_add' d e := by funext v; cases v <;> simp
  map_smul' k d := by funext v; cases v <;> simp

def insertRight : C1 ER →ₗ[F₂] C1 (EL ⊕ ER) where
  toFun c := Sum.elim 0 c
  map_add' b c := by funext e; cases e <;> simp
  map_smul' k c := by funext e; cases e <;> simp

def connectionRaw : C0 I →ₗ[F₂] (join G H).H1 :=
  -((join G H).classOf.comp (insertRight.comp (H.delta.comp extendRight)))

theorem connectionRaw_rep (d : C0 I) :
    connectionRaw G H d = (join G H).classOf (Sum.elim 0 (-H.delta (extendRight d))) := by
  change -((join G H).classOf (insertRight (H.delta (extendRight d)))) = _
  rw [← map_neg]
  congr 1
  funext e
  cases e with
  | inl e => exact neg_zero
  | inr e => rfl

theorem connectionRaw_zero (d : C0 I) :
    connectionRaw G H d = 0 ↔ d ∈ LinearMap.range (shifts G H) := by
  let x : G.Solution 0 := ⟨0, map_zero _⟩
  let y : H.Solution (-H.delta (extendRight d)) := ⟨-extendRight d, map_neg _ _⟩
  have hm : mismatch x.val y.val = d := by
    funext i
    change (0 : F₂) - -d i = d i
    rw [zero_sub, neg_neg]
  rw [connectionRaw_rep, ← obstruction_zero_iff_global G H x y,
      obstruction, hm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- The connecting map for the stated vertices-only interface. -/
def connection : InterfaceObstruction G H →ₗ[F₂] (join G H).H1 :=
  (LinearMap.range (shifts G H)).liftQ (connectionRaw G H)
    (fun d hd => LinearMap.mem_ker.mpr ((connectionRaw_zero G H d).mpr hd))

theorem connection_injective : Function.Injective (connection G H) := by
  intro p q h
  have hz : connection G H (p - q) = 0 := by rw [map_sub, h, sub_self]
  apply sub_eq_zero.mp
  obtain ⟨d, hd⟩ := (LinearMap.range (shifts G H)).mkQ_surjective (p - q)
  rw [← hd] at hz ⊢
  change connectionRaw G H d = 0 at hz
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact (connectionRaw_zero G H d).mp hz

theorem glueVertices_right_defect (x : C0 (I ⊕ L)) (y : C0 (I ⊕ R)) :
    glueVertices x y ∘ rightVertex = y + extendRight (mismatch x y) := by
  funext v
  cases v with
  | inl i =>
    change x (.inl i) = y (.inl i) + (x (.inl i) - y (.inl i))
    abel
  | inr i =>
    change y (.inr i) = y (.inr i) + 0
    exact (add_zero _).symm

theorem connection_obstruction {b : C1 EL} {c : C1 ER}
    (x : G.Solution b) (y : H.Solution c) :
    connection G H (obstruction G H x y) = (join G H).classOf (Sum.elim b c) := by
  let d := mismatch x.val y.val
  let z := glueVertices x.val y.val
  have hR : z ∘ rightVertex = y.val + extendRight d :=
    glueVertices_right_defect x.val y.val
  have hδ : (join G H).delta z = Sum.elim b c + insertRight (H.delta (extendRight d)) := by
    funext e
    cases e with
    | inl e =>
      have h := congrFun (delta_join_left G H z) e
      rw [show z ∘ leftVertex = x.val from glueVertices_left _ _, x.property] at h
      change (join G H).delta z (.inl e) = b e + 0
      simpa only [add_zero, Function.comp_apply] using h
    | inr e =>
      have h := congrFun (delta_join_right G H z) e
      rw [hR, map_add, y.property] at h
      exact h
  have hzero : (join G H).classOf ((join G H).delta z) = 0 :=
    ((join G H).class_eq_zero_iff _).mpr ⟨⟨z, rfl⟩⟩
  rw [hδ, map_add] at hzero
  change -((join G H).classOf (insertRight (H.delta (extendRight d)))) = _
  exact (eq_neg_of_add_eq_zero_left hzero).symm

/-- Any right lift with the same interface values gives the same global class. -/
theorem connectionRaw_of_lift (d : C0 I) (u : C0 (I ⊕ R))
    (hu : ∀ i, u (.inl i) = d i) :
    connectionRaw G H d = (join G H).classOf (Sum.elim 0 (-H.delta u)) := by
  let x : G.Solution 0 := ⟨0, map_zero _⟩
  let y : H.Solution (-H.delta u) := ⟨-u, map_neg _ _⟩
  have he : mismatch x.val y.val = d := by
    funext i
    change (0 : F₂) - -u (.inl i) = d i
    rw [zero_sub, neg_neg, hu]
  have h := connection_obstruction G H x y
  rw [obstruction, he] at h
  exact h

theorem connection_range_iff (q : (join G H).H1) :
    q ∈ LinearMap.range (connection G H) ↔
      ∃ b : C1 EL, ∃ c : C1 ER,
        q = (join G H).classOf (Sum.elim b c) ∧ G.classOf b = 0 ∧ H.classOf c = 0 := by
  constructor
  · rintro ⟨d, rfl⟩
    obtain ⟨u, rfl⟩ := (LinearMap.range (shifts G H)).mkQ_surjective d
    refine ⟨0, -H.delta (extendRight u), connectionRaw_rep G H u, map_zero _, ?_⟩
    exact (H.class_eq_zero_iff _).mpr ⟨⟨-extendRight u, map_neg _ _⟩⟩
  · rintro ⟨b, c, rfl, hb, hc⟩
    obtain ⟨x⟩ := (G.class_eq_zero_iff b).mp hb
    obtain ⟨y⟩ := (H.class_eq_zero_iff c).mp hc
    exact ⟨obstruction G H x y, connection_obstruction G H x y⟩

/-- Restriction of edge functions descends when it carries coboundaries to coboundaries. -/
def restrictH1 (A : Graph V E) (B : Graph W D) (f : W → V) (g : D → E)
    (commutes : ∀ x : C0 V, A.delta x ∘ g = B.delta (x ∘ f)) : A.H1 →ₗ[F₂] B.H1 :=
  let pull : C1 E →ₗ[F₂] C1 D :=
    { toFun := fun b => b ∘ g, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  (LinearMap.range A.delta).liftQ (B.classOf.comp pull) (by
    rintro b ⟨x, rfl⟩
    apply LinearMap.mem_ker.mpr
    change B.classOf (A.delta x ∘ g) = 0
    rw [commutes]
    exact (B.class_eq_zero_iff _).mpr ⟨⟨x ∘ f, rfl⟩⟩)

def localClasses : (join G H).H1 →ₗ[F₂] (G.H1 × H.H1) :=
  (restrictH1 (join G H) G leftVertex Sum.inl (delta_join_left G H)).prod
    (restrictH1 (join G H) H rightVertex Sum.inr (delta_join_right G H))

@[simp] theorem localClasses_classOf (b : C1 (EL ⊕ ER)) :
    localClasses G H ((join G H).classOf b) =
      (G.classOf (b ∘ Sum.inl), H.classOf (b ∘ Sum.inr)) := rfl

theorem range_connection_eq_ker :
    LinearMap.range (connection G H) = LinearMap.ker (localClasses G H) := by
  ext q
  rw [connection_range_iff, LinearMap.mem_ker]
  constructor
  · rintro ⟨b, c, rfl, hb, hc⟩
    rw [localClasses_classOf]
    exact Prod.ext hb hc
  · intro h
    obtain ⟨bc, rfl⟩ := (LinearMap.range (join G H).delta).mkQ_surjective q
    change localClasses G H ((join G H).classOf bc) = 0 at h
    rw [localClasses_classOf] at h
    refine ⟨bc ∘ Sum.inl, bc ∘ Sum.inr, ?_, congrArg Prod.fst h, congrArg Prod.snd h⟩
    apply congrArg ((join G H).classOf)
    funext e
    cases e <;> rfl

/-- Interface mismatches modulo homogeneous shifts classify exactly the locally trivial classes. -/
noncomputable def interfaceEquivLocallyTrivial :
    InterfaceObstruction G H ≃ₗ[F₂] LinearMap.ker (localClasses G H) :=
  LinearEquiv.ofBijective
    ((connection G H).codRestrict _ (fun d => range_connection_eq_ker G H ▸ ⟨d, rfl⟩)) (by
      constructor
      · intro a b h
        exact connection_injective G H (congrArg Subtype.val h)
      · intro q
        have hq : q.val ∈ LinearMap.range (connection G H) := by
          rw [range_connection_eq_ker]
          exact q.property
        obtain ⟨d, hd⟩ := hq
        exact ⟨d, Subtype.ext hd⟩)

#print axioms connection_injective
#print axioms connection_range_iff
#print axioms interfaceEquivLocallyTrivial

end
end Incidence.AffineGraph
