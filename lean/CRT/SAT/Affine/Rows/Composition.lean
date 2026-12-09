module

public import CRT.SAT.Affine.Rows.Witness

@[expose] public section

namespace Incidence.AffineRows

def constant (k : Nat) (b : Bool) : Row k := ⟨Vector.replicate k false, b⟩

@[simp] theorem eval_constant (b : Bool) (x : Bits k) : (constant k b).eval x = false := by
  let a := Vector.ofFn x
  have ha : a.get = x := funext (get_ofFn x)
  rw [← ha]
  unfold constant
  rw [Row.eval_symm _ _ b false]
  rw [show (Vector.replicate k false).get = fun _ => false by
    funext i
    simp [Vector.get]]
  exact Row.eval_zero _

/-- Substitute variables, including repeated targets. Repeated coefficients
cancel by XOR, as required over the two-element field. -/
def Row.rename : {k : Nat} → Row k → (Fin k → Fin n) → Row n
  | 0, r, _ => constant n r.rhs
  | k + 1, r, place =>
    let q := r.trim.rename (place ∘ Fin.castSucc)
    if r.leading then q.add (pin (place (Fin.last k)) false) else q

@[simp] theorem Row.rename_rhs (r : Row k) (place : Fin k → Fin n) :
    (r.rename place).rhs = r.rhs := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rename]
    split <;> simp [ih, add, pin, trim]

theorem Row.rename_eval (r : Row k) (place : Fin k → Fin n) (z : Bits n) :
    (r.rename place).eval z = r.eval (z ∘ place) := by
  induction k with
  | zero => exact eval_constant _ _
  | succ k ih =>
    simp only [rename, eval_succ]
    by_cases hl : r.leading = true
    · simp only [hl, ite_true, eval_add, eval_pin, ih, Bool.true_and]
      rfl
    · have hf := Bool.eq_false_iff.mpr hl
      simp only [hf, Bool.false_eq_true, ite_false, ih, Bool.false_and, Bool.xor_false]
      rfl

theorem holds_rename (rs : Rows k) (place : Fin k → Fin n) (z : Bits n) :
    Holds (rs.map (·.rename place)) z ↔ Holds rs (z ∘ place) := by
  simp [Holds, Row.Holds, Row.rename_eval]

def equalRow (i j : Fin n) (b : Bool) : Row n := (pin i b).add (pin j false)

theorem equalRow_correct (i j : Fin n) (b : Bool) (z : Bits n) :
    (equalRow i j b).Holds z ↔ (z i ^^ z j) = b := by
  unfold equalRow Row.Holds
  rw [Row.eval_add, eval_pin, eval_pin]
  simp [Row.add, pin]

theorem retain_castAdd (h : Nat) (z : Bits (k + h)) (i : Fin k) :
    retain h z i = z (Fin.castAdd h i) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [retain, ih]
    rfl

/-- Give each retained slot its own column and equate it to the selected input
column. This works for repeated selections and for an empty boundary. -/
def withBoundary (rs : Rows n) (select : Fin q → Fin n) : Rows (q + n) :=
  rs.map (·.rename (Fin.natAdd q)) ++ (List.finRange q).map
    (fun i => equalRow (Fin.castAdd n i) (Fin.natAdd q (select i)) false)

theorem withBoundary_correct (rs : Rows n) (select : Fin q → Fin n) (w : Bits (q + n)) :
    Holds (withBoundary rs select) w ↔
      Holds rs (w ∘ Fin.natAdd q) ∧ retain n w = (w ∘ Fin.natAdd q) ∘ select := by
  have he (a b : Bool) : (a ^^ b) = false ↔ a = b := by
    cases a <;> cases b <;> decide
  change (∀ r ∈ withBoundary rs select, r.Holds w) ↔ _
  rw [withBoundary, List.forall_mem_append]
  change (Holds _ w ∧ _) ↔ _
  rw [holds_rename]
  simp only [List.forall_mem_map, List.mem_finRange, forall_const, equalRow_correct, he]
  exact and_congr_right fun _ =>
    ⟨fun h => funext fun i => (retain_castAdd n w i).trans (h i),
      fun h i => (retain_castAdd n w i).symm.trans (congrFun h i)⟩

def project (rs : Rows n) (select : Fin q → Fin n) :
    Option (Rows q) × Trace q n := summarize n (withBoundary rs select)

theorem project_correct (rs : Rows n) (select : Fin q → Fin n) (x : Bits q) :
    Accepts (project rs select).1 x ↔ ∃ z : Bits n, Holds rs z ∧ z ∘ select = x := by
  rw [project, summarize_correct]
  constructor
  · rintro ⟨w, hw, hx⟩
    obtain ⟨hr, he⟩ := (withBoundary_correct rs select w).mp hw
    exact ⟨w ∘ Fin.natAdd q, hr, he.symm.trans hx⟩
  · rintro ⟨z, hz, rfl⟩
    let w : Bits (q + n) := Fin.addCases (z ∘ select) z
    have hl : retain n w = z ∘ select := by
      funext i
      rw [retain_castAdd]
      simp [w]
    have hr : w ∘ Fin.natAdd q = z := by funext i; simp [w]
    refine ⟨w, (withBoundary_correct rs select w).mpr ?_, hl⟩
    simpa only [hr, hl] using And.intro hz (rfl : z ∘ select = z ∘ select)

theorem project_lift (rs : Rows n) (select : Fin q → Fin n) (x : Bits q)
    (hx : Accepts (project rs select).1 x) :
    let z := (project rs select).2.lift x ∘ Fin.natAdd q
    Holds rs z ∧ z ∘ select = x := by
  obtain ⟨hw, he⟩ := summarize_lift n (withBoundary rs select) x hx
  obtain ⟨hz, h⟩ := (withBoundary_correct rs select _).mp hw
  exact ⟨hz, h.symm.trans he⟩

def compose (a : Option (Rows k)) (b : Option (Rows l))
    (left : Fin k → Fin n) (right : Fin l → Fin n) (select : Fin q → Fin n) :
    Option (Rows q) :=
  match a, b with
  | some rs, some ss => (project (rs.map (·.rename left) ++ ss.map (·.rename right)) select).1
  | _, _ => none

theorem compose_correct (a : Option (Rows k)) (b : Option (Rows l))
    (left : Fin k → Fin n) (right : Fin l → Fin n) (select : Fin q → Fin n) (x : Bits q) :
    Accepts (compose a b left right select) x ↔
      ∃ z : Bits n, Accepts a (z ∘ left) ∧ Accepts b (z ∘ right) ∧ z ∘ select = x := by
  cases a with
  | none => simp [compose, Accepts]
  | some rs =>
    cases b with
    | none => simp [compose, Accepts]
    | some ss =>
      rw [compose, project_correct]
      simp only [Accepts]
      apply exists_congr
      intro z
      have hl : Holds (rs.map (·.rename left) ++ ss.map (·.rename right)) z ↔
          Holds rs (z ∘ left) ∧ Holds ss (z ∘ right) := by
        unfold Holds
        rw [List.forall_mem_append]
        exact and_congr (holds_rename _ _ _) (holds_rename _ _ _)
      rw [hl, and_assoc]

def edgeRows (es : List (AffineSummary.Edge n)) : Rows n :=
  es.map fun e => equalRow e.source e.target e.label

theorem edgeRows_correct (es : List (AffineSummary.Edge n)) (z : Bits n) :
    Holds (edgeRows es) z ↔ ∀ e ∈ es, AffineSummary.Holds e z := by
  simp [Holds, edgeRows, equalRow_correct, AffineSummary.Holds]

theorem project_graph (es : List (AffineSummary.Edge n)) (select : Fin q → Fin n) (x : Bits q) :
    Accepts (project (edgeRows es) select).1 x ↔
    AffineSummary.Member (AffineSummary.summarize es select) x := by
  rw [project_correct, AffineSummary.summarize_correct]
  simp only [edgeRows_correct]

def fromGraph (s : Option (AffineSummary.Summary k)) : Option (Rows k) :=
  s.map fun t => edgeRows (t.constraints id)

theorem fromGraph_correct (s : Option (AffineSummary.Summary k)) (x : Bits k) :
    Accepts (fromGraph s) x ↔ AffineSummary.Member s x := by
  cases s with
  | none => simp [fromGraph, Accepts, AffineSummary.Member]
  | some s =>
    change Holds (edgeRows (s.constraints id)) x ↔ AffineSummary.Member (some s) x
    rw [edgeRows_correct, AffineSummary.Summary.constraints_correct]
    simp [AffineSummary.Member]

theorem compose_graph (a : Option (AffineSummary.Summary k)) (b : Option (AffineSummary.Summary l))
    (left : Fin k → Fin n) (right : Fin l → Fin n) (select : Fin q → Fin n) (x : Bits q) :
    Accepts (compose (fromGraph a) (fromGraph b) left right select) x ↔
      AffineSummary.Member (AffineSummary.compose a b left right select) x := by
  rw [compose_correct, AffineSummary.compose_correct]
  simp only [fromGraph_correct]

/-- Add hidden rows on a disjoint block of columns. -/
def adjoin (rs : Rows k) (ss : Rows h) : Rows (k + h) :=
  rs.map (·.rename (Fin.castAdd h)) ++ ss.map (·.rename (Fin.natAdd k))

theorem adjoin_correct (rs : Rows k) (ss : Rows h) (z : Bits (k + h)) :
    Holds (adjoin rs ss) z ↔
      Holds rs (z ∘ Fin.castAdd h) ∧ Holds ss (z ∘ Fin.natAdd k) := by
  unfold Holds adjoin
  rw [List.forall_mem_append]
  exact and_congr (holds_rename _ _ _) (holds_rename _ _ _)

/-- For every accepted boundary row, the extensions of the disjoint
presentation are exactly the solutions of the added hidden system. -/
def adjoin_fiber (rs : Rows k) (ss : Rows h) (x : Bits k) (hx : Holds rs x) :
    {z : Bits (k + h) // Holds (adjoin rs ss) z ∧ retain h z = x} ≃
      {y : Bits h // Holds ss y} where
  toFun z := ⟨z.val ∘ Fin.natAdd k, ((adjoin_correct rs ss _).mp z.property.1).2⟩
  invFun y :=
    let z : Bits (k + h) := Fin.addCases x y.val
    have left : z ∘ Fin.castAdd h = x := by funext i; simp [z]
    have right : z ∘ Fin.natAdd k = y.val := by funext i; simp [z]
    ⟨z, (adjoin_correct rs ss z).mpr ⟨left.symm ▸ hx, right.symm ▸ y.property⟩,
      funext fun i => (retain_castAdd h z i).trans (congrFun left i)⟩
  left_inv z := by
    apply Subtype.ext
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.addCases_left]
      exact (congrFun z.property.2 j).symm.trans (retain_castAdd h z.val j)
    · change Fin.addCases x (z.val ∘ Fin.natAdd k) (Fin.natAdd k j) = z.val (Fin.natAdd k j)
      simp
  right_inv y := by
    apply Subtype.ext
    funext i
    change Fin.addCases x y.val (Fin.natAdd k i) = y.val i
    simp

theorem adjoin_projection (rs : Rows k) (ss : Rows h) (hs : ∃ y, Holds ss y) (x : Bits k) :
    Accepts (summarize h (adjoin rs ss)).1 x ↔ Holds rs x := by
  rw [summarize_correct]
  constructor
  · rintro ⟨z, hz, hr⟩
    have ht := (adjoin_correct rs ss z).mp hz
    have he : z ∘ Fin.castAdd h = x :=
      funext fun i => (retain_castAdd h z i).symm.trans (congrFun hr i)
    exact he ▸ ht.1
  · intro hx
    obtain ⟨y, hy⟩ := hs
    let z := (adjoin_fiber rs ss x hx).symm ⟨y, hy⟩
    exact ⟨z.val, z.property⟩

theorem adjoin_free_fiber_card (rs : Rows k) (h : Nat) (x : Bits k) (hx : Holds rs x) :
    Nat.card {z : Bits (k + h) // Holds (adjoin rs ([] : Rows h)) z ∧ retain h z = x} =
      2 ^ h := by
  rw [Nat.card_congr (adjoin_fiber rs ([] : Rows h) x hx), free_fiber_card]

theorem adjoin_pinned_fiber_card (rs : Rows k) (y : Bits h) (x : Bits k) (hx : Holds rs x) :
    Nat.card {z : Bits (k + h) // Holds (adjoin rs (pinRows y)) z ∧ retain h z = x} =
      1 := by
  rw [Nat.card_congr (adjoin_fiber rs (pinRows y) x hx), pinned_fiber_card]

#print axioms project_lift
#print axioms compose_correct
#print axioms project_graph
#print axioms compose_graph
#print axioms adjoin_projection
#print axioms adjoin_fiber
#print axioms adjoin_free_fiber_card
#print axioms adjoin_pinned_fiber_card

end Incidence.AffineRows
