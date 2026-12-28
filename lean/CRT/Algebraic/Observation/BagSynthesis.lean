module

public import CRT.Algebraic.Observation.FormExtension

/-!
# Simultaneous singular chart synthesis

Use one domain and pad bag forms by projection. Running intersection
is expressed on coordinate spans, so the result also handles linear bags.
-/

@[expose] public section
noncomputable section
namespace Incidence.Realization
open Module Submodule LinearMap
variable {V X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]

/-- A symmetric form supported on a projected bag. -/
structure Bag (V : Type) [AddCommGroup V] [Module ℂ V] where
  /-- Visible span. -/
  U : Submodule ℂ V
  /-- Coordinate projection, or any linear retraction. -/
  p : V →ₗ[ℂ] V
  /-- The projection lands inside. -/
  into : ∀ x, p x ∈ U
  /-- Visible vectors are fixed. -/
  fix : ∀ x ∈ U, p x = x
  /-- Padded polar data. -/
  A : LinearMap.BilinForm ℂ V
  /-- Transpose symmetry. -/
  sym : A.IsSymm
  /-- Invisible directions are discarded. -/
  pad : ∀ x y, A (p x) (p y) = A x y

private theorem splice (U W : Submodule ℂ V) (F G : V →ₗ[ℂ] X)
    (e : ∀ v ∈ U ⊓ W, G v = F v) :
    ∃ H : V →ₗ[ℂ] X, (∀ v ∈ U, H v = F v) ∧ ∀ v ∈ W, H v = G v := by
  obtain ⟨H,h⟩ := descend (U.subtype.coprod W.subtype)
    ((F.domRestrict U).coprod (G.domRestrict W)) (by
      rintro ⟨u,w⟩ hw
      change u.val + w.val = 0 at hw
      change F u.val + G w.val = 0
      rw [e w ⟨by rw [eq_neg_of_add_eq_zero_right hw]; exact U.neg_mem u.property,
        w.property⟩,← map_add,hw,map_zero])
  refine ⟨H,fun v hv => ?_,fun v hv => ?_⟩
  · simpa using h (⟨v,hv⟩,0)
  · simpa using h (0,⟨v,hv⟩)

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ X]
  {B : LinearMap.BilinForm ℂ X} {C : ℕ → Bag V}

/-- Every incident overlap tests the same actual kernel of its bag. -/
def States (C : ℕ → Bag V) (n d : ℕ) (K : ℕ → Submodule ℂ V) :=
  (∀ i < n, K i ≤ ker (C i).A ∧ finrank ℂ V + finrank ℂ (ker (C i).A) ≤
    d + 2 * finrank ℂ (K i)) ∧
  ∀ i < n, ∀ j < n, ∀ x ∈ (C i).U ⊓ (C j).U, x ∈ K i ↔ x ∈ K j

/-- A common realization of the visible forms. -/
def Together (C : ℕ → Bag V) (n : ℕ) (B : LinearMap.BilinForm ℂ X) :=
  ∃ F : V →ₗ[ℂ] X, ∀ i < n, ∀ x ∈ (C i).U, ∀ y ∈ (C i).U,
    B (F x) (F y) = (C i).A x y

/-- Running intersection on spans and agreement on ordered pairings. -/
def Coherent (C : ℕ → Bag V) (n : ℕ) :=
  (∀ i < n, 0 < i → ∃ j < i, (⨆ l < i, (C l).U) ⊓ (C i).U ≤ (C j).U) ∧
  ∀ i < n, ∀ j < n, ∀ x ∈ (C i).U ⊓ (C j).U, ∀ y ∈ (C i).U ⊓ (C j).U,
    (C i).A x y = (C j).A x y

/-- The running-intersection kernel criterion, including singular overlaps. -/
theorem tree {n : ℕ} (t : B.IsSymm) (nd : B.Nondegenerate) (h : Coherent C n) :
    Together C n B ↔ ∃ K, States C n (finrank ℂ X) K := by
  constructor
  · rintro ⟨F,f⟩
    refine ⟨fun i => ker (F.comp (C i).p),fun i hi =>
      necessary (C i).sym nd (F := F.comp (C i).p) ⟨?_,fun _ _ => Iff.rfl⟩,?_⟩
    · exact fun x _ y _ => (f i hi _ ((C i).into x) _ ((C i).into y)).trans ((C i).pad x y)
    intro i hi j hj x hx
    simp only [mem_ker,comp_apply,(C i).fix x hx.1,(C j).fix x hx.2]
  rintro ⟨K,k⟩
  suffices ∀ m ≤ n, ∃ F : V →ₗ[ℂ] X, ∀ i < m, Fits (C i).A B (K i) (C i).U F by
    obtain ⟨F,f⟩ := this n le_rfl
    exact ⟨F,fun i hi => (f i hi).1⟩
  intro m
  induction m with
  | zero => exact fun _ => ⟨0,by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨F,f⟩ := ih (by omega)
    let U := ⨆ l < m, (C l).U
    have a : Fits (C m).A B (K m) (U ⊓ (C m).U) F := by
      by_cases z : 0 < m
      · obtain ⟨j,hj,sub⟩ := h.1 m hm z
        have b (x) (hx : x ∈ U ⊓ (C m).U) : x ∈ (C j).U ⊓ (C m).U := ⟨sub hx,hx.2⟩
        exact ⟨fun x hx y hy => ((f j hj).1 x (sub hx) y (sub hy)).trans
          (h.2 j (by omega) m hm x (b x hx) y (b y hy)),
          fun x hx => ((f j hj).2 x (sub hx)).trans (k.2 j (by omega) m hm x (b x hx))⟩
      have zero : U = ⊥ := by simp [U,show m = 0 by omega]
      rw [zero,bot_inf_eq]
      simp [Fits]
    obtain ⟨G,g,e⟩ := grow (C m).sym t nd (k.1 m hm).1 (k.1 m hm).2 a
    obtain ⟨H,u,w⟩ := splice U (C m).U F G e
    refine ⟨H,fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
    · have b : (C i).U ≤ U := le_iSup_of_le i (le_iSup_of_le lt le_rfl)
      exact ⟨fun x hx y hy => by rw [u x (b hx),u y (b hy),(f i lt).1 x hx y hy],
        fun x hx => by rw [u x (b hx),(f i lt).2 x hx]⟩
    exact ⟨fun x hx y hy => by rw [w x hx,w y hy,g.1 x trivial y trivial],
      fun x hx => by rw [w x hx,g.2 x trivial]⟩


/-- Extend a prescribed intersection to a largest subspace of N.
The unused part of N has exactly the forced codimension. -/
theorem completeKernel (N S R : Submodule ℂ V) (h : R ≤ S ⊓ N) :
    ∃ K ≤ N, S ⊓ K = R ∧ finrank ℂ K + finrank ℂ (S ⊓ N : Submodule ℂ V) =
      finrank ℂ N + finrank ℂ R := by
  obtain ⟨W,w⟩ := (S ⊓ N).exists_isCompl
  let L := N ⊓ W
  have a : L ⊔ (S ⊓ N) = N := by
    rw [sup_comm,show L = W ⊓ N from inf_comm N W,← sup_inf_assoc_of_le W (show S ⊓ N ≤ N from inf_le_right),w.sup_eq_top]
    simp
  have b : S ⊓ L = ⊥ := by rw [show L = N ⊓ W from rfl,← inf_assoc,w.inf_eq_bot]
  have c : R ⊓ L = ⊥ := bot_unique ((inf_le_inf_right _ (h.trans inf_le_left)).trans b.le)
  refine ⟨R ⊔ L,sup_le (h.trans inf_le_right) inf_le_left,?_,?_⟩
  · rw [sup_comm R,← inf_sup_assoc_of_le L (h.trans inf_le_left),b,bot_sup_eq]
  have e := finrank_sup_add_finrank_inf_eq R L
  have d := finrank_sup_add_finrank_inf_eq (S ⊓ N) L
  have z : (S ⊓ N) ⊓ L = ⊥ := bot_unique ((inf_le_inf_right _ inf_le_left).trans b.le)
  rw [sup_comm,a,z,finrank_bot] at d
  rw [c,finrank_bot] at e
  omega

/-- A common span with otherwise independent increments. -/
structure Star (C : ℕ → Bag V) (n : ℕ) (S : Submodule ℂ V) : Prop where
  /-- Every bag contains the separator. -/
  inside : ∀ i < n, S ≤ (C i).U
  /-- Different bags share no more than the separator. -/
  apart : ∀ i < n, ∀ j < n, i ≠ j → (C i).U ⊓ (C j).U ≤ S
  /-- No additional dependencies and consistent restrictions. -/
  run : Coherent C n

/-- Separator relations invisible to every bag. -/
def silent (C : ℕ → Bag V) (n : ℕ) (S : Submodule ℂ V) :=
  S ⊓ ⨅ i < n, ker (C i).A

/-- Rank of the joint separator observations, by nullity. -/
def seen (C : ℕ → Bag V) (n : ℕ) (S : Submodule ℂ V) :=
  finrank ℂ S - finrank ℂ (silent C n S)

/-- The sharp dimension formula in local ranks and separator row ranks. -/
theorem starDimension {n : ℕ} {S : Submodule ℂ V}
    (t : B.IsSymm) (nd : B.Nondegenerate) (h : Star C n S) :
    Together C n B ↔ ∀ i < n, finrank ℂ (LinearMap.range (C i).A) +
      2 * seen C n S ≤ finrank ℂ X + 2 * finrank ℂ (S.map (C i).A) := by
  rw [tree t nd h.run]
  have d := Submodule.finrank_mono (show silent C n S ≤ S from inf_le_left)
  unfold seen
  constructor
  · rintro ⟨K,k⟩ i hi
    have b : S ⊓ K i ≤ silent C n S := by
      intro x hx
      exact ⟨hx.1,(mem_iInf _).mpr fun j => (mem_iInf _).mpr fun hj => (k.1 j hj).1
        ((k.2 i hi j hj x ⟨h.inside i hi hx.1,h.inside j hj hx.1⟩).mp hx.2)⟩
    have m := Submodule.finrank_mono b
    have a := Submodule.finrank_mono (show K i ⊔ (S ⊓ ker (C i).A) ≤ ker (C i).A from
      sup_le (k.1 i hi).1 inf_le_right)
    have e := finrank_sup_add_finrank_inf_eq (K i) (S ⊓ ker (C i).A)
    rw [← inf_assoc,inf_comm (K i),inf_assoc,inf_eq_left.mpr (k.1 i hi).1] at e
    have := (k.1 i hi).2
    have l := (C i).A.finrank_range_add_finrank_ker
    have r := imageDim S (C i).A
    omega
  intro price
  have a (i) (hi : i < n) : silent C n S ≤ S ⊓ ker (C i).A :=
    fun _ hx => ⟨hx.1,(mem_iInf _).mp ((mem_iInf _).mp hx.2 i) hi⟩
  choose! K sub eq dim using fun i hi => completeKernel _ _ _ (a i hi)
  refine ⟨K,fun i hi => ⟨sub i hi,?_⟩,?_⟩
  · have l := (C i).A.finrank_range_add_finrank_ker
    have r := imageDim S (C i).A
    have m := price i hi
    have e := dim i hi
    omega
  intro i hi j hj x hx
  by_cases z : i = j
  · subst j; rfl
  have b := h.apart i hi j hj z hx
  have g := congrArg (fun P : Submodule ℂ V => x ∈ P) ((eq i hi).trans (eq j hj).symm)
  simpa only [mem_inf,b,true_and,eq_iff_iff] using g

end Incidence.Realization
