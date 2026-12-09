module

public import CRT.Machines.NativePost.Join
public import CRT.Boolean.Circuits.Representation
public import CRT.Representations.Gluing.Composition
public import CRT.Foundations.Presentations.Cost

@[expose] public section

namespace NativePost.Net

open Incidence Incidence.BooleanCircuit

/-- The existing circuit presentation, with no distinguished output in its incidence diagram. -/
def presentation (N : Net m) : Presentation (signature m) :=
  (N.circuit ⟨0, N.positive⟩).presentation

theorem RowEmbedding.label {P Q : Net m} (e : RowEmbedding P Q) (i : Fin P.rows.size) :
    (Q.boundedRow (e.index i)).label = (P.boundedRow i).label := by
  rw [e.row]
  cases P.boundedRow i <;> rfl

theorem map_ports (row : Node (Fin m) V) (f : V → W) (v : V) (i : Nat)
    (hp : i < row.label.arity) (hq : i < (row.map f).label.arity) :
    f (row.ports v ⟨i, hp⟩) = (row.map f).ports (f v) ⟨i, hq⟩ := by
  have hi : i < 3 := by
    cases row <;> simp [Node.label, Label.arity] at hp <;> omega
  rcases i with _ | _ | _ | i
  · cases row <;> rfl
  · cases row <;> first | rfl | simp [Node.label, Label.arity] at hp
  · cases row <;> first | rfl | simp [Node.label, Label.arity] at hp
  · omega

theorem presentation_port (N : Net m) (r : Label m) (i : Fin r.arity)
    (e : N.presentation.Occurrence r) (h : i.val < (N.boundedRow e.val).label.arity) :
    N.presentation.port r i e = (N.boundedRow e.val).ports e.val ⟨i.val, h⟩ := by
  obtain ⟨v, hv⟩ := e
  change (N.boundedRow v).label = r at hv
  subst r
  rfl

def RowEmbedding.hom {P Q : Net m} (e : RowEmbedding P Q) :
    Hom P.presentation.toDiagram Q.presentation.toDiagram where
  vertex _ := e.index
  occurrence _ v := ⟨e.index v.val, (e.label v.val).trans v.property⟩
  port r i v := by
    let p := P.boundedRow v.val
    let q := Q.boundedRow (e.index v.val)
    have h : q = p.map e.index := e.row v.val
    have hir : i.val < Label.arity r := i.isLt
    have hpl : p.label = r := v.property
    have hql : q.label = r := (e.label v.val).trans v.property
    have hp : i.val < p.label.arity := hpl.symm ▸ hir
    have hq : i.val < q.label.arity := hql.symm ▸ hir
    rw [presentation_port P r i v hp, presentation_port Q r i ⟨e.index v.val, hql⟩ hq]
    change e.index (p.ports v.val ⟨i.val, hp⟩) = q.ports (e.index v.val) ⟨i.val, hq⟩
    have transport (q' : Node (Fin m) (Fin Q.rows.size)) (he : q' = p.map e.index)
        (hq' : i.val < q'.label.arity) :
        e.index (p.ports v.val ⟨i.val, hp⟩) = q'.ports (e.index v.val) ⟨i.val, hq'⟩ := by
      subst q'
      exact map_ports p e.index v.val i.val hp _
    exact transport q h hq


def evaluated (N : Net m) (x : Fin m → Bool) : Assignment N.presentation (model x) :=
  (N.circuit ⟨0, N.positive⟩).toIncidence ((N.circuit ⟨0, N.positive⟩).assignment_equations x)

theorem evaluated_vertex (N : Net m) (x : Fin m → Bool) (s : Unit) (i : Fin N.rows.size) :
    (N.evaluated x).vertex s i = N.assignment x i := by
  rw [N.assignment_correct]
  simp only [evaluated, Circuit.toIncidence, Net.eval, i.isLt, dite_true]
  exact congrArg ((N.circuit ⟨0, N.positive⟩).assignment x) (Fin.ext rfl)

theorem RowEmbedding.evaluated_restrict {P Q : Net m} (e : RowEmbedding P Q)
    (x : Fin m → Bool) : (Q.evaluated x).restrict e.hom = P.evaluated x := by
  let a := (Q.evaluated x).restrict e.hom
  have hv (s : Unit) (i : Fin P.rows.size) :
      a.vertex s i = (P.evaluated x).vertex s i := by
    change (Q.evaluated x).vertex s (e.index i) = _
    rw [evaluated_vertex, evaluated_vertex]
    exact e.eval x i
  apply Hom.ext_components
  · exact funext fun s => funext (hv s)
  · funext r v
    apply Subtype.ext
    funext i
    exact ((a.port r i v).symm.trans (hv _ _)).trans ((P.evaluated x).port r i v)

private theorem quotient_bijective {H A D T : Type}
    (f : H → A) (g : H → D) (a : A → T) (b : D → T)
    (u : Quot (SpanIdentification f g) → T)
    (left : ∀ i, u (Quot.mk _ (.inl i)) = a i)
    (right : ∀ j, u (Quot.mk _ (.inr j)) = b j)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (meet : ∀ i j, a i = b j → ∃ k, f k = i ∧ g k = j)
    (cover : ∀ t, (∃ i, a i = t) ∨ ∃ j, b j = t) :
    Function.Bijective u := by
  have cross (i : A) (j : D) (h : a i = b j) :
      Quot.mk (SpanIdentification f g) (.inl i) = Quot.mk _ (.inr j) := by
    obtain ⟨k, rfl, rfl⟩ := meet i j h
    exact Quot.sound (.glue k)
  constructor
  · intro x y h
    induction x using Quot.inductionOn with
    | _ x =>
      induction y using Quot.inductionOn with
      | _ y =>
        cases x with
        | inl i =>
          cases y with
          | inl j => rw [left, left] at h; rw [ha h]
          | inr j => rw [left, right] at h; exact cross i j h
        | inr i =>
          cases y with
          | inl j => rw [right, left] at h; exact (cross j i h.symm).symm
          | inr j => rw [right, right] at h; rw [hb h]
  · intro t
    obtain ⟨i, hi⟩ | ⟨j, hj⟩ := cover t
    · exact ⟨Quot.mk _ (.inl i), (left i).trans hi⟩
    · exact ⟨Quot.mk _ (.inr j), (right j).trans hj⟩

section Join

variable {B L R : Net m} (hl : B.Prefix L) (hr : B.Prefix R)

abbrev leftHom := (joinLeft B L R hl hr).hom
abbrev rightHom := (joinRight B L R hl hr).hom

theorem join_commutes :
    (leftHom hl hr).comp hl.embedding.hom = (rightHom hl hr).comp hr.embedding.hom := by
  apply Hom.ext_components
  · funext s v
    exact (join_meet B L R hl hr _ _).2 ⟨rfl, v.isLt⟩
  · funext r v
    apply Subtype.ext
    exact (join_meet B L R hl hr _ _).2 ⟨rfl, v.val.isLt⟩

theorem join_occurrence_cover (r : Label m)
    (e : (join B L R hl hr).presentation.Occurrence r) :
    (∃ a, (leftHom hl hr).occurrence r a = e) ∨
      ∃ b, (rightHom hl hr).occurrence r b = e := by
  obtain ⟨i, hi⟩ | ⟨j, hj⟩ := join_cover B L R hl hr e.val
  · have hlabel := (joinLeft B L R hl hr).label i
    rw [hi] at hlabel
    exact Or.inl ⟨⟨i, hlabel.symm.trans e.property⟩, Subtype.ext hi⟩
  · have hlabel := (joinRight B L R hl hr).label j
    rw [hj] at hlabel
    exact Or.inr ⟨⟨j, hlabel.symm.trans e.property⟩, Subtype.ext hj⟩

theorem join_occurrence_meet (r : Label m)
    (a : L.presentation.Occurrence r) (b : R.presentation.Occurrence r)
    (h : (leftHom hl hr).occurrence r a = (rightHom hl hr).occurrence r b) :
    ∃ v : B.presentation.Occurrence r,
      hl.embedding.hom.occurrence r v = a ∧ hr.embedding.hom.occurrence r v = b := by
  obtain ⟨eq, hb⟩ := (join_meet B L R hl hr a.val b.val).mp (congrArg Subtype.val h)
  let i : Fin B.rows.size := ⟨b.val, hb⟩
  have hi : hr.embedding.index i = b.val := Fin.ext rfl
  have hlabel := hr.embedding.label i
  rw [hi] at hlabel
  exact ⟨⟨i, hlabel.symm.trans b.property⟩, Subtype.ext (Fin.ext eq.symm), Subtype.ext hi⟩

/-- The canonical map from the existing quotient pushout to the actual join. -/
def joinComparison :
    Hom (Pushout.presentation hl.embedding.hom hr.embedding.hom).toDiagram
      (join B L R hl hr).presentation.toDiagram :=
  Pushout.glue (leftHom hl hr) (rightHom hl hr) (join_commutes hl hr)

theorem comparison_vertex_bijective (s : Unit) :
    Function.Bijective ((joinComparison hl hr).vertex s) := by
  apply quotient_bijective _ _ ((leftHom hl hr).vertex s) ((rightHom hl hr).vertex s)
    (joinComparison hl hr |>.vertex s) (fun _ => rfl) (fun _ => rfl)
    (joinLeft B L R hl hr).index.injective (joinRight B L R hl hr).index.injective
  · intro i j h
    obtain ⟨eq, hj⟩ := (join_meet B L R hl hr i j).mp h
    exact ⟨⟨j.val, hj⟩, Fin.ext eq.symm, Fin.ext rfl⟩
  · exact join_cover B L R hl hr

theorem comparison_occurrence_bijective (r : Label m) :
    Function.Bijective ((joinComparison hl hr).occurrence r) := by
  apply quotient_bijective _ _ ((leftHom hl hr).occurrence r) ((rightHom hl hr).occurrence r)
    (joinComparison hl hr |>.occurrence r) (fun _ => rfl) (fun _ => rfl)
  · intro a b h
    exact Subtype.ext ((joinLeft B L R hl hr).index.injective (congrArg Subtype.val h))
  · intro a b h
    exact Subtype.ext ((joinRight B L R hl hr).index.injective (congrArg Subtype.val h))
  · exact join_occurrence_meet hl hr r
  · exact join_occurrence_cover hl hr r

/-- Inverting the comparison is proof-side only. The joined array uses no quotient. -/
noncomputable def joinComparisonInv :
    Hom (join B L R hl hr).presentation.toDiagram
      (Pushout.presentation hl.embedding.hom hr.embedding.hom).toDiagram where
  vertex s := (Equiv.ofBijective _ (comparison_vertex_bijective hl hr s)).symm
  occurrence r := (Equiv.ofBijective _ (comparison_occurrence_bijective hl hr r)).symm
  port r i e := by
    apply (comparison_vertex_bijective hl hr _).injective
    rw [(joinComparison hl hr).port]
    change (Equiv.ofBijective _ (comparison_vertex_bijective hl hr _))
      ((Equiv.ofBijective _ (comparison_vertex_bijective hl hr _)).symm _) =
      (join B L R hl hr).presentation.port r i
        ((Equiv.ofBijective _ (comparison_occurrence_bijective hl hr r))
          ((Equiv.ofBijective _ (comparison_occurrence_bijective hl hr r)).symm e))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem joinComparison_right_inv :
    (joinComparison hl hr).comp (joinComparisonInv hl hr) =
      Hom.id (join B L R hl hr).presentation.toDiagram := by
  apply Hom.ext_components
  · funext s v
    exact (Equiv.ofBijective _ (comparison_vertex_bijective hl hr s)).apply_symm_apply v
  · funext r e
    exact (Equiv.ofBijective _ (comparison_occurrence_bijective hl hr r)).apply_symm_apply e

theorem joinComparison_left_inv :
    (joinComparisonInv hl hr).comp (joinComparison hl hr) =
      Hom.id (Pushout.presentation hl.embedding.hom hr.embedding.hom).toDiagram := by
  apply Hom.ext_components
  · funext s v
    exact (Equiv.ofBijective _ (comparison_vertex_bijective hl hr s)).symm_apply_apply v
  · funext r e
    exact (Equiv.ofBijective _ (comparison_occurrence_bijective hl hr r)).symm_apply_apply e

theorem join_hom_ext {X : Diagram (signature m)}
    {p q : Hom (join B L R hl hr).presentation.toDiagram X}
    (hL : p.comp (leftHom hl hr) = q.comp (leftHom hl hr))
    (hR : p.comp (rightHom hl hr) = q.comp (rightHom hl hr)) : p = q := by
  apply Hom.ext_components
  · funext s v
    obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := join_cover B L R hl hr v
    · exact congrArg (fun h => h.vertex s i) hL
    · exact congrArg (fun h => h.vertex s j) hR
  · funext r e
    obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := join_occurrence_cover hl hr r e
    · exact congrArg (fun h => h.occurrence r i) hL
    · exact congrArg (fun h => h.occurrence r j) hR

theorem join_existsUnique_glue {X : Diagram (signature m)}
    (p : Hom L.presentation.toDiagram X) (q : Hom R.presentation.toDiagram X)
    (h : p.comp hl.embedding.hom = q.comp hr.embedding.hom) :
    ∃! k : Hom (join B L R hl hr).presentation.toDiagram X,
      k.comp (leftHom hl hr) = p ∧ k.comp (rightHom hl hr) = q := by
  let u := Pushout.glue p q h
  let v := joinComparisonInv hl hr
  have hL : (joinComparison hl hr).comp (Pushout.left hl.embedding.hom hr.embedding.hom) =
      leftHom hl hr := Pushout.glue_left _ _ _
  have hR : (joinComparison hl hr).comp (Pushout.right hl.embedding.hom hr.embedding.hom) =
      rightHom hl hr := Pushout.glue_right _ _ _
  have left : (u.comp v).comp (leftHom hl hr) = p := by
    rw [← hL, ← Hom.comp_assoc, Hom.comp_assoc u, show v.comp (joinComparison hl hr) = _ from
      joinComparison_left_inv hl hr]
    exact Pushout.glue_left p q h
  have right : (u.comp v).comp (rightHom hl hr) = q := by
    rw [← hR, ← Hom.comp_assoc, Hom.comp_assoc u, show v.comp (joinComparison hl hr) = _ from
      joinComparison_left_inv hl hr]
    exact Pushout.glue_right p q h
  exact ⟨u.comp v, ⟨left, right⟩, fun _ hk =>
    join_hom_ext hl hr (hk.1.trans left.symm) (hk.2.trans right.symm)⟩

/-- The weighted incidence discount follows from the existing pushout cost law. -/
theorem join_incidence_cost (w : Weights (signature m)) :
    storedCost w (join B L R hl hr).presentation + storedCost w B.presentation =
      storedCost w L.presentation + storedCost w R.presentation := by
  have equal : storedCost w (join B L R hl hr).presentation =
      storedCost w (Pushout.presentation hl.embedding.hom hr.embedding.hom) := by
    apply Nat.le_antisymm
    · exact storedCost_le_of_surjective w (joinComparison hl hr)
        ⟨fun s => (comparison_vertex_bijective hl hr s).surjective,
          fun r => (comparison_occurrence_bijective hl hr r).surjective⟩
    · apply storedCost_le_of_surjective w (joinComparisonInv hl hr)
      exact ⟨fun s => (Equiv.ofBijective _ (comparison_vertex_bijective hl hr s)).symm.surjective,
        fun r => (Equiv.ofBijective _ (comparison_occurrence_bijective hl hr r)).symm.surjective⟩
  rw [equal]
  exact Pushout.storedCost_add hl.embedding.hom hr.embedding.hom w
    (fun _ => hr.embedding.index.injective)
    (fun _ _ _ h => Subtype.ext (hr.embedding.index.injective (congrArg Subtype.val h)))

/-- Restrict actual joined assignments to a pair compatible on prefix vertices and occurrences. -/
noncomputable def joinAssignmentEquiv (M : Model (signature m)) :
    Assignment (join B L R hl hr).presentation M ≃
      {pq : Assignment L.presentation M × Assignment R.presentation M //
        pq.1.restrict hl.embedding.hom = pq.2.restrict hr.embedding.hom} :=
  (show Assignment (join B L R hl hr).presentation M ≃
      Assignment (Pushout.presentation hl.embedding.hom hr.embedding.hom) M from
    { toFun := fun a => a.restrict (joinComparison hl hr)
      invFun := fun a => a.restrict (joinComparisonInv hl hr)
      left_inv := fun a => by
        simp only [← Assignment.restrict_comp, joinComparison_right_inv, Assignment.restrict_id]
      right_inv := fun a => by
        simp only [← Assignment.restrict_comp, joinComparison_left_inv, Assignment.restrict_id] }).trans
    (Pushout.assignmentEquiv _ _ M)

theorem joinAssignmentEquiv_restrict (M : Model (signature m))
    (a : Assignment (join B L R hl hr).presentation M) :
    (joinAssignmentEquiv hl hr M a).val =
      (a.restrict (leftHom hl hr), a.restrict (rightHom hl hr)) := by
  change ((a.restrict (joinComparison hl hr)).restrict _, (a.restrict (joinComparison hl hr)).restrict _) = _
  rw [← Assignment.restrict_comp, ← Assignment.restrict_comp]
  simp only [joinComparison, Pushout.glue_left, Pushout.glue_right]

theorem join_evaluated_restrict (x : Fin m → Bool) :
    (joinAssignmentEquiv hl hr (model x) ((join B L R hl hr).evaluated x)).val =
      (L.evaluated x, R.evaluated x) := by
  rw [joinAssignmentEquiv_restrict, (joinLeft B L R hl hr).evaluated_restrict,
    (joinRight B L R hl hr).evaluated_restrict]

#print axioms joinComparison_right_inv
#print axioms joinComparison_left_inv
#print axioms joinAssignmentEquiv_restrict
#print axioms join_existsUnique_glue
#print axioms join_incidence_cost
#print axioms join_evaluated_restrict

end Join
end NativePost.Net
