module

public import CRT.Algebraic.Affine.Graph
import Mathlib.Tactic.Abel

@[expose] public section

namespace Incidence.AffineGraph

abbrev JoinedVertex (I L R : Type) := I ⊕ (L ⊕ R)

def leftVertex : I ⊕ L → JoinedVertex I L R :=
  Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)

def rightVertex : I ⊕ R → JoinedVertex I L R :=
  Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)

/-- A concrete union along the common vertices. Its edge sets are disjoint. -/
def join (G : Graph (I ⊕ L) EL) (H : Graph (I ⊕ R) ER) :
    Graph (JoinedVertex I L R) (EL ⊕ ER) where
  source := Sum.elim (leftVertex ∘ G.source) (rightVertex ∘ H.source)
  target := Sum.elim (leftVertex ∘ G.target) (rightVertex ∘ H.target)

def mismatch (x : C0 (I ⊕ L)) (y : C0 (I ⊕ R)) : C0 I :=
  fun i => x (.inl i) - y (.inl i)

def glueVertices (x : C0 (I ⊕ L)) (y : C0 (I ⊕ R)) : C0 (JoinedVertex I L R) :=
  Sum.elim (x ∘ Sum.inl) (Sum.elim (x ∘ Sum.inr) (y ∘ Sum.inr))

@[simp] theorem glueVertices_left (x : C0 (I ⊕ L)) (y : C0 (I ⊕ R)) :
    glueVertices x y ∘ leftVertex = x := by
  funext v
  cases v <;> rfl

theorem glueVertices_right (x : C0 (I ⊕ L)) (y : C0 (I ⊕ R))
    (h : mismatch x y = 0) : glueVertices x y ∘ rightVertex = y := by
  funext v
  cases v with
  | inl i => exact sub_eq_zero.mp (congrFun h i)
  | inr _ => rfl

section
variable (G : Graph (I ⊕ L) EL) (H : Graph (I ⊕ R) ER)

theorem delta_join_left (z : C0 (JoinedVertex I L R)) :
    (join G H).delta z ∘ Sum.inl = G.delta (z ∘ leftVertex) := rfl

theorem delta_join_right (z : C0 (JoinedVertex I L R)) :
    (join G H).delta z ∘ Sum.inr = H.delta (z ∘ rightVertex) := rfl

def compatibleSolutions (b : C1 EL) (c : C1 ER) :=
  {p : G.Solution b × H.Solution c // mismatch p.1.val p.2.val = 0}

def joinSolutionEquiv (b : C1 EL) (c : C1 ER) :
    (join G H).Solution (Sum.elim b c) ≃ compatibleSolutions G H b c where
  toFun z := ⟨(⟨z.val ∘ leftVertex, by
    rw [← delta_join_left G H, z.property]; rfl⟩,
    ⟨z.val ∘ rightVertex, by rw [← delta_join_right G H, z.property]; rfl⟩), by
      funext i
      exact sub_self (z.val (.inl i))⟩
  invFun p := ⟨glueVertices p.val.1.val p.val.2.val, by
    funext e
    cases e with
    | inl e =>
      have h := congrFun (delta_join_left G H (glueVertices p.val.1.val p.val.2.val)) e
      simpa only [Function.comp_apply, Sum.elim_inl, glueVertices_left, p.val.1.property] using h
    | inr e =>
      have h := congrFun (delta_join_right G H (glueVertices p.val.1.val p.val.2.val)) e
      rw [glueVertices_right _ _ p.property, p.val.2.property] at h
      exact h⟩
  left_inv z := by
    apply Subtype.ext
    funext v
    rcases v with i | (l | r) <;> rfl
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext (Subtype.ext (glueVertices_left _ _))
      (Subtype.ext (glueVertices_right _ _ p.property))

/-- The allowable changes to a mismatch from shifting the local solutions. -/
def shifts : (LinearMap.ker G.delta × LinearMap.ker H.delta) →ₗ[F₂] C0 I where
  toFun p := mismatch p.1.val p.2.val
  map_add' p q := by
    funext i
    change p.1.val (.inl i) + q.1.val (.inl i) - (p.2.val (.inl i) + q.2.val (.inl i)) =
      (p.1.val (.inl i) - p.2.val (.inl i)) + (q.1.val (.inl i) - q.2.val (.inl i))
    abel
  map_smul' k p := by
    funext i
    change k * p.1.val (.inl i) - k * p.2.val (.inl i) = k * (p.1.val (.inl i) - p.2.val (.inl i))
    rw [mul_sub]

abbrev InterfaceObstruction := C0 I ⧸ LinearMap.range (shifts G H)

def obstruction {b : C1 EL} {c : C1 ER} (x : G.Solution b) (y : H.Solution c) :
    InterfaceObstruction G H :=
  (LinearMap.range (shifts G H)).mkQ (mismatch x.val y.val)

theorem mismatch_sub (x x' : C0 (I ⊕ L)) (y y' : C0 (I ⊕ R)) :
    mismatch x y - mismatch x' y' = mismatch (x - x') (y - y') := by
  funext i
  change x (.inl i) - y (.inl i) - (x' (.inl i) - y' (.inl i)) = _
  unfold mismatch
  change _ = (x _ - x' _) - (y _ - y' _)
  abel

theorem obstruction_independent {b : C1 EL} {c : C1 ER}
    (x x' : G.Solution b) (y y' : H.Solution c) :
    obstruction G H x y = obstruction G H x' y' := by
  apply sub_eq_zero.mp
  rw [obstruction, obstruction, ← map_sub, mismatch_sub, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  let dx := G.solutionEquivKernel x' x
  let dy := H.solutionEquivKernel y' y
  exact ⟨(dx, dy), rfl⟩

theorem obstruction_zero_iff_compatible {b : C1 EL} {c : C1 ER}
    (x : G.Solution b) (y : H.Solution c) :
    obstruction G H x y = 0 ↔ Nonempty (compatibleSolutions G H b c) := by
  constructor
  · intro h
    rw [obstruction, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
    obtain ⟨⟨dx, dy⟩, he⟩ := h
    let x' : G.Solution b := ⟨x.val - dx.val, by
      rw [map_sub, LinearMap.mem_ker.mp dx.property, sub_zero, x.property]⟩
    let y' : H.Solution c := ⟨y.val - dy.val, by
      rw [map_sub, LinearMap.mem_ker.mp dy.property, sub_zero, y.property]⟩
    refine ⟨⟨(x', y'), ?_⟩⟩
    change mismatch (x.val - dx.val) (y.val - dy.val) = 0
    rw [← mismatch_sub]
    exact sub_eq_zero.mpr he.symm
  · rintro ⟨p⟩
    rw [obstruction_independent G H x p.val.1 y p.val.2, obstruction, p.property, map_zero]

theorem obstruction_zero_iff_global {b : C1 EL} {c : C1 ER}
    (x : G.Solution b) (y : H.Solution c) :
    obstruction G H x y = 0 ↔ (join G H).classOf (Sum.elim b c) = 0 := by
  rw [obstruction_zero_iff_compatible, (join G H).class_eq_zero_iff]
  let e := joinSolutionEquiv G H b c
  exact ⟨fun ⟨p⟩ => ⟨e.symm p⟩, fun ⟨z⟩ => ⟨e z⟩⟩

#print axioms joinSolutionEquiv
#print axioms obstruction_independent
#print axioms obstruction_zero_iff_global

end
end Incidence.AffineGraph
