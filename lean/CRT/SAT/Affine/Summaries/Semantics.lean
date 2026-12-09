module

public import CRT.Algebraic.Affine.Boundary

@[expose] public section

namespace Incidence.AffineSummary

open AffineGraph

/-- The executable bit operations represent the two values of the affine field. -/
def bitEquiv : Bool ≃ F₂ where
  toFun b := if b then 1 else 0
  invFun x := x.val == 1
  left_inv b := by cases b <;> decide
  right_inv x := by
    have ht := x.val_lt
    have h : x.val = 0 ∨ x.val = 1 := by omega
    rcases h with h | h
    · apply ZMod.val_injective 2
      simp [h]
    · apply ZMod.val_injective 2
      simp [h]
      rfl

theorem bit_difference (a b : Bool) : bitEquiv b - bitEquiv a = bitEquiv (a ^^ b) := by
  cases a <;> cases b <;> decide

def graph (es : List (Edge n)) : Graph (Fin n) (Fin es.length) where
  source i := es[i.val].source
  target i := es[i.val].target

def labels (es : List (Edge n)) : C1 (Fin es.length) :=
  fun i => bitEquiv es[i.val].label

theorem edge_graph_equations (es : List (Edge n)) (x : Fin n → Bool) :
    (∀ e ∈ es, Holds e x) ↔ (graph es).delta (bitEquiv ∘ x) = labels es := by
  constructor
  · intro h
    funext i
    change bitEquiv (x es[i.val].target) - bitEquiv (x es[i.val].source) = _
    rw [bit_difference, h _ (List.getElem_mem i.isLt)]
    rfl
  · intro h e he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    have eq := congrFun h ⟨i, hi⟩
    change bitEquiv (x es[i].target) - bitEquiv (x es[i].source) = bitEquiv es[i].label at eq
    rw [bit_difference] at eq
    exact bitEquiv.injective eq

theorem summarize_graph (es : List (Edge n)) (boundary : Fin k → Fin n) (x : Fin k → Bool) :
    Member (summarize es boundary) x ↔
      ∃ z : (graph es).Solution (labels es), z.val ∘ boundary = bitEquiv ∘ x := by
  rw [summarize_correct]
  constructor
  · rintro ⟨z, hz, h⟩
    exact ⟨⟨bitEquiv ∘ z, (edge_graph_equations es z).mp hz⟩,
      funext fun i => congrArg bitEquiv (congrFun h i)⟩
  · rintro ⟨z, h⟩
    let z' := bitEquiv.symm ∘ z.val
    have eq : bitEquiv ∘ z' = z.val := funext fun i => bitEquiv.apply_symm_apply (z.val i)
    refine ⟨z', (edge_graph_equations es z').mpr (eq ▸ z.property), funext fun i => ?_⟩
    apply bitEquiv.injective
    exact (congrFun eq (boundary i)).trans (congrFun h i)

theorem summarize_coset (es : List (Edge n)) (base : (graph es).Solution (labels es))
    (boundary : Fin k → Fin n) (x : Fin k → Bool) :
    Member (summarize es boundary) x ↔
      ∃ d : LinearMap.ker (graph es).delta, (d.val + base.val) ∘ boundary = bitEquiv ∘ x := by
  rw [summarize_graph]
  let shift := (graph es).solutionEquivKernel base
  constructor
  · rintro ⟨z, h⟩
    refine ⟨shift z, ?_⟩
    have eq := congrArg Subtype.val (shift.left_inv z)
    change (shift z).val + base.val = z.val at eq
    rw [eq, h]
  · rintro ⟨d, h⟩
    exact ⟨shift.symm d, h⟩

theorem summarize_incidence (es : List (Edge n)) (boundary : Fin k → Fin n) (x : Fin k → Bool) :
    Member (summarize es boundary) x ↔
      ∃ a : Assignment ((graph es).presentation (labels es)) model,
        a.vertex () ∘ boundary = bitEquiv ∘ x := by
  rw [summarize_graph]
  let equiv := (graph es).solutionEquivAssignment (labels es)
  exact ⟨fun ⟨z, h⟩ => ⟨equiv z, h⟩, fun ⟨a, h⟩ => ⟨equiv.symm a, h⟩⟩

def Reach (es : List (Edge n)) (a b : Fin n) : Prop :=
  Relation.EqvGen (fun i j => ∃ e ∈ es, e.source = i ∧ e.target = j) a b

def Homogeneous (es : List (Edge n)) (d : Fin n → Bool) :=
  ∀ e ∈ es, d e.source = d e.target

theorem reachable_constant {es : List (Edge n)} {a b : Fin n} (r : Reach es a b)
    (d : Fin n → Bool) (hd : Homogeneous es d) : d a = d b := by
  induction r with
  | rel a b h =>
    obtain ⟨e, he, rfl, rfl⟩ := h
    exact hd e he
  | refl => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ h₁ h₂ => exact h₁.trans h₂

theorem reachable_iff_constant (es : List (Edge n)) (a b : Fin n) :
    Reach es a b ↔ ∀ d : Fin n → Bool, Homogeneous es d → d a = d b := by
  constructor
  · exact fun r d h => reachable_constant r d h
  · classical
    intro h
    let d : Fin n → Bool := fun i => decide (Reach es a i)
    have he : Homogeneous es d := by
      intro e he
      have r : Reach es e.source e.target := .rel _ _ ⟨e, he, rfl, rfl⟩
      have eq : Reach es a e.source ↔ Reach es a e.target :=
        ⟨fun hr => .trans _ _ _ hr r, fun hr => .trans _ _ _ hr (.symm _ _ r)⟩
      by_cases hr : Reach es a e.source
      · simp [d, hr, eq.mp hr]
      · simp [d, hr, mt eq.mpr hr]
    have ha : d a = true := decide_eq_true (.refl _)
    exact of_decide_eq_true ((h d he).symm.trans ha)

private theorem shift_edge (x y d : Bool) : ((x ^^ d) ^^ (y ^^ d)) = (x ^^ y) := by
  cases x <;> cases y <;> cases d <;> decide

private theorem cancel_offset (s d o : Bool) : ((o ^^ d) = (s ^^ o)) ↔ d = s := by
  cases s <;> cases d <;> cases o <;> decide

/-- The retained partition labels exactly the connected components. -/
theorem solved_roots_iff_reachable (es : List (Edge n)) (s : State n) (hs : (solve es).1 = some s)
    (a b : Fin n) : s[a.val].root = s[b.val].root ↔ Reach es a b := by
  rw [reachable_iff_constant]
  let x : Fin n → Bool := fun v => s[v.val].offset
  have sol : ∀ e ∈ es, Holds e x :=
    (solve_spec es x).mp ⟨s, hs, fun _ => false, fun v => by simp [x]⟩
  constructor
  · intro he d hd
    let z : Fin n → Bool := fun v => x v ^^ d v
    have hz : ∀ e ∈ es, Holds e z := by
      intro e he
      unfold Holds at sol ⊢
      simpa only [z, hd e he, shift_edge] using sol e he
    obtain ⟨t, ht, seed, hf⟩ := (solve_spec es z).mpr hz
    have eq := Option.some.inj (hs.symm.trans ht)
    subst t
    have value (i : Fin n) : d i = seed s[i.val].root := (cancel_offset _ _ _).mp (hf i)
    rw [value a, value b, he]
  · intro h
    let seed : Fin n → Bool := fun r => r == s[a.val].root
    let d : Fin n → Bool := fun v => seed s[v.val].root
    let z : Fin n → Bool := fun v => d v ^^ x v
    have hz : ∀ e ∈ es, Holds e z :=
      (solve_spec es z).mp ⟨s, hs, seed, fun _ => rfl⟩
    have hd : Homogeneous es d := by
      intro e he
      have h₁ := hz e he
      have h₂ := sol e he
      unfold Holds at h₁ h₂
      have ha : ((d e.source ^^ x e.source) ^^ (d e.target ^^ x e.target)) =
        (x e.source ^^ x e.target) := h₁.trans h₂.symm
      generalize d e.source = p at ha ⊢
      generalize d e.target = q at ha ⊢
      generalize x e.source = u at ha
      generalize x e.target = v at ha
      cases p <;> cases q <;> cases u <;> cases v <;> simp_all
    have eq := h d hd
    have he : (s[b.val].root == s[a.val].root) = true := by simpa [d, seed] using eq.symm
    exact (beq_iff_eq.mp he).symm

#print axioms summarize_incidence
#print axioms solved_roots_iff_reachable

end Incidence.AffineSummary
