module

public import CRT.Algebraic.Affine.Family
public import CRT.SAT.Affine.Summaries.Semantics
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Incidence.AffineSummary

open AffineGraph

section Cosets
variable {V W : Type*} [AddCommGroup V] [Module F₂ V] [AddCommGroup W] [Module F₂ W]

/-- Empty relations and translates of linear subspaces. -/
def IsAffine (P : V → Prop) : Prop :=
  (∀ x, ¬P x) ∨ ∃ (a : V) (S : Submodule F₂ V), ∀ x, P x ↔ x - a ∈ S

private theorem coset_rebase {P : V → Prop} (a b : V) (S : Submodule F₂ V)
    (hp : ∀ x, P x ↔ x - a ∈ S) (hb : P b) (x : V) :
    P x ↔ x - b ∈ S := by
  have hb' := (hp b).mp hb
  rw [hp]
  constructor
  · intro hx
    rw [show x - b = (x - a) - (b - a) by abel]
    exact S.sub_mem hx hb'
  · intro hx
    rw [show x - a = (x - b) + (b - a) by abel]
    exact S.add_mem hx hb'

theorem IsAffine.inter {P Q : V → Prop} (hp : IsAffine P) (hq : IsAffine Q) :
    IsAffine (fun x => P x ∧ Q x) := by
  by_cases h : ∃ x, P x ∧ Q x
  · obtain ⟨b, hb, hc⟩ := h
    obtain hn | ⟨a, S, hs⟩ := hp
    · exact False.elim (hn b hb)
    obtain hn | ⟨c, T, ht⟩ := hq
    · exact False.elim (hn b hc)
    exact Or.inr ⟨b, S ⊓ T, fun x =>
      and_congr (coset_rebase a b S hs hb x) (coset_rebase c b T ht hc x)⟩
  · exact Or.inl (fun x hx => h ⟨x, hx⟩)

theorem IsAffine.preimage {P : W → Prop} (hp : IsAffine P) (f : V →ₗ[F₂] W) :
    IsAffine (P ∘ f) := by
  by_cases h : ∃ x, P (f x)
  · obtain ⟨b, hb⟩ := h
    obtain hn | ⟨a, S, hs⟩ := hp
    · exact False.elim (hn _ hb)
    refine Or.inr ⟨b, S.comap f, fun x => ?_⟩
    change P (f x) ↔ f (x - b) ∈ S
    rw [map_sub]
    exact coset_rebase a (f b) S hs hb _
  · exact Or.inl (fun x hx => h ⟨x, hx⟩)

theorem IsAffine.image {P : V → Prop} (hp : IsAffine P) (f : V →ₗ[F₂] W) :
    IsAffine (fun y => ∃ x, P x ∧ f x = y) := by
  obtain hn | ⟨a, S, hs⟩ := hp
  · exact Or.inl (fun _ ⟨x, hx, _⟩ => hn x hx)
  refine Or.inr ⟨f a, S.map f, fun y => ?_⟩
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x - a, (hs x).mp hx, map_sub f x a⟩
  · rintro ⟨d, hd, he⟩
    refine ⟨d + a, (hs _).mpr (by rwa [add_sub_cancel_right]), ?_⟩
    rw [map_add, he, sub_add_cancel]

/-- Conjoin after linear identification maps, then project existentially. -/
theorem IsAffine.compose {A B C D : Type*}
    [AddCommGroup A] [Module F₂ A] [AddCommGroup B] [Module F₂ B]
    [AddCommGroup C] [Module F₂ C] [AddCommGroup D] [Module F₂ D]
    {P : B → Prop} {Q : C → Prop} (hp : IsAffine P) (hq : IsAffine Q)
    (left : A →ₗ[F₂] B) (right : A →ₗ[F₂] C) (retain : A →ₗ[F₂] D) :
    IsAffine (fun x => ∃ z, (P (left z) ∧ Q (right z)) ∧ retain z = x) :=
  ((hp.preimage left).inter (hq.preimage right)).image retain

end Cosets

def pullBoundary (boundary : Fin k → Fin n) : C0 (Fin n) →ₗ[F₂] C0 (Fin k) where
  toFun x := x ∘ boundary
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def affineView (r : GraphRelation k) (x : Fin k → F₂) : Prop :=
  r.val (bitEquiv.symm ∘ x)

theorem graph_relation_affine (r : GraphRelation k) : IsAffine (affineView r) := by
  obtain ⟨n, es, boundary, hr⟩ := r.property
  have law (x : Fin k → F₂) :
      affineView r x ↔ ∃ z : (graph es).Solution (labels es), z.val ∘ boundary = x := by
    unfold affineView
    rw [hr, ← summarize_correct, summarize_graph]
    have eq : bitEquiv ∘ (bitEquiv.symm ∘ x) = x :=
      funext fun i => bitEquiv.apply_symm_apply (x i)
    rw [eq]
  by_cases h : Nonempty ((graph es).Solution (labels es))
  · obtain ⟨a⟩ := h
    let f := pullBoundary boundary
    refine Or.inr ⟨f a.val, (LinearMap.ker (graph es).delta).map f, fun x => ?_⟩
    have eq := summarize_coset es a boundary (bitEquiv.symm ∘ x)
    rw [show bitEquiv ∘ (bitEquiv.symm ∘ x) = x from
      funext fun i => bitEquiv.apply_symm_apply (x i)] at eq
    have reflect : affineView r x ↔ ∃ d : LinearMap.ker (graph es).delta,
        f (d.val + a.val) = x :=
      ((hr _).trans (summarize_correct _ _ _).symm).trans eq
    rw [reflect]
    constructor
    · rintro ⟨d, hd⟩
      refine ⟨d.val, d.property, ?_⟩
      rw [map_add] at hd
      rw [← hd, add_sub_cancel_right]
    · rintro ⟨d, hd, he⟩
      exact ⟨⟨d, hd⟩, by rw [map_add, he, sub_add_cancel]⟩
  · exact Or.inl (fun x hx => h ⟨((law x).mp hx).choose⟩)

private theorem complement_edge (a b : Bool) : ((!a) ^^ (!b)) = (a ^^ b) := by
  cases a <;> cases b <;> decide

theorem graph_complement (r : GraphRelation k) (x : Fin k → Bool) (hx : r.val x) :
    r.val (fun i => !x i) := by
  obtain ⟨n, es, boundary, hr⟩ := r.property
  obtain ⟨z, hz, h⟩ := (hr x).mp hx
  refine (hr _).mpr ⟨fun i => !z i, fun e he => ?_, ?_⟩
  · simpa only [Holds, complement_edge] using hz e he
  · funext i
    exact congrArg Bool.not (congrFun h i)

def even3 (x : Fin 3 → Bool) : Prop := ((x 0 ^^ x 1) ^^ x 2) = false
def even4 (x : Fin 4 → Bool) : Prop := (((x 0 ^^ x 1) ^^ x 2) ^^ x 3) = false
instance (x : Fin 3 → Bool) : Decidable (even3 x) :=
  inferInstanceAs (Decidable (((x 0 ^^ x 1) ^^ x 2) = false))

instance (x : Fin 4 → Bool) : Decidable (even4 x) :=
  inferInstanceAs (Decidable ((((x 0 ^^ x 1) ^^ x 2) ^^ x 3) = false))

theorem bit_xor (a b : Bool) : bitEquiv (a ^^ b) = bitEquiv a + bitEquiv b := by
  cases a <;> cases b <;> decide

def parity3 : (Fin 3 → F₂) →ₗ[F₂] F₂ where
  toFun x := x 0 + x 1 + x 2
  map_add' x y := by
    change (x 0 + y 0) + (x 1 + y 1) + (x 2 + y 2) = _
    abel
  map_smul' c x := by
    change c * x 0 + c * x 1 + c * x 2 = c * _
    simp only [mul_add]

def parity4 : (Fin 4 → F₂) →ₗ[F₂] F₂ where
  toFun x := x 0 + x 1 + x 2 + x 3
  map_add' x y := by
    change (x 0 + y 0) + (x 1 + y 1) + (x 2 + y 2) + (x 3 + y 3) = _
    abel
  map_smul' c x := by
    change c * x 0 + c * x 1 + c * x 2 + c * x 3 = c * _
    simp only [mul_add]

theorem even3_affine : IsAffine (fun y : Fin 3 → F₂ => even3 (bitEquiv.symm ∘ y)) := by
  refine Or.inr ⟨0, LinearMap.ker parity3, fun y => ?_⟩
  rw [sub_zero, LinearMap.mem_ker]
  let x := bitEquiv.symm ∘ y
  have he : bitEquiv ((x 0 ^^ x 1) ^^ x 2) = parity3 y := by
    simp only [bit_xor, x, Function.comp_apply, Equiv.apply_symm_apply]
    rfl
  rw [← he]
  exact ⟨fun h => congrArg bitEquiv h, fun h => bitEquiv.injective h⟩

theorem even4_affine : IsAffine (fun y : Fin 4 → F₂ => even4 (bitEquiv.symm ∘ y)) := by
  refine Or.inr ⟨0, LinearMap.ker parity4, fun y => ?_⟩
  rw [sub_zero, LinearMap.mem_ker]
  let x := bitEquiv.symm ∘ y
  have he : bitEquiv (((x 0 ^^ x 1) ^^ x 2) ^^ x 3) = parity4 y := by
    simp only [bit_xor, x, Function.comp_apply, Equiv.apply_symm_apply]
    rfl
  rw [← he]
  exact ⟨fun h => congrArg bitEquiv h, fun h => bitEquiv.injective h⟩

theorem even3_not_graph (r : GraphRelation 3) : ¬ ∀ x, r.val x ↔ even3 x := by
  intro h
  have hz := (h (fun _ => false)).mpr (by decide)
  have ht := graph_complement r (fun _ => false) hz
  exact (show ¬ even3 (fun _ => true) by decide) ((h _).mp ht)

theorem even4_complement (x : Fin 4 → Bool) : even4 (fun i => !x i) ↔ even4 x := by
  unfold even4
  dsimp only
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> decide

def twoOn (i j : Fin 4) : Fin 4 → Bool := fun q => q == i || q == j

theorem twoOn_even {i j : Fin 4} (h : i ≠ j) : even4 (twoOn i j) := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

theorem even4_pair_varies (i j : Fin 4) (h : i ≠ j) :
    ∃ x y, even4 x ∧ even4 y ∧ (x i ^^ x j) ≠ (y i ^^ y j) := by
  have spare : ∃ z : Fin 4, z ≠ i ∧ z ≠ j := by
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨z, hi, hj⟩ := spare
  refine ⟨fun _ => false, twoOn i z, by decide, twoOn_even (Ne.symm hi), ?_⟩
  simp [twoOn, Ne.symm h, Ne.symm hj]

theorem even4_not_graph (r : GraphRelation 4) : ¬ ∀ x, r.val x ↔ even4 x := by
  intro h
  obtain ⟨s, hS⟩ := relationOfTable_surjective 4 r
  subst r
  cases s with
  | none =>
    have hm := (h (fun _ => false)).mpr (by decide)
    simp [relationOfTable, tableOption, Member] at hm
  | some s =>
    have law (x : Fin 4 → Bool) : s.val.member x ↔ even4 x := by
      simpa [relationOfTable, tableOption, Member] using h x
    have roots (i : Fin 4) : s.val.root i = i := by
      by_contra hc
      obtain ⟨x, y, hx, hy, hn⟩ := even4_pair_varies (s.val.root i) i hc
      have he : s.val.root (s.val.root i) = s.val.root i := (s.val.normalized i).1
      exact hn ((s.val.pair_value he ((law x).mpr hx)).trans
        (s.val.pair_value he ((law y).mpr hy)).symm)
    have all (x : Fin 4 → Bool) : s.val.member x := by
      intro i
      have hn := (s.val.normalized i).2
      change s.val.offset (s.val.root i) = false at hn
      rw [roots i] at hn
      change (x (s.val.root i) ^^ x i) = s.val.offset i
      rw [roots i, hn, Bool.xor_self]
    let odd : Fin 4 → Bool := fun i => i == 0
    exact (show ¬ even4 odd by decide) ((law odd).mp (all odd))

#print axioms graph_relation_affine
#print axioms IsAffine.compose
#print axioms even4_affine
#print axioms even4_not_graph

end Incidence.AffineSummary
