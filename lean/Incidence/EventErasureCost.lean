module

public import Incidence.EventErasure

@[expose] public section

namespace Incidence.Instrumentation.EventErasure

/-- Source-level charges. A test is one call to the shared next interface.
A transition counts only the successful successor branch. -/
structure Cost where
  tests : Nat := 0
  transitions : Nat := 0
  selection : Nat := 0
  payload : Nat := 0
  updates : Nat := 0
  packets : Nat := 0
  deriving Repr, DecidableEq

def Cost.add (a b : Cost) : Cost :=
  ⟨a.tests + b.tests, a.transitions + b.transitions, a.selection + b.selection,
   a.payload + b.payload, a.updates + b.updates, a.packets + b.packets⟩

/-- Unit tariff for control, transitions, update invocations and packets.
Producer weights already express the caller's corresponding work units. -/
def Cost.total (c : Cost) : Nat :=
  c.tests + c.transitions + c.selection + c.payload + c.updates + c.packets

def Cost.overhead (c : Cost) : Nat :=
  c.tests + c.transitions + c.selection + c.updates + c.packets

theorem Cost.total_lt_of_savings (full reduced : Cost)
    (h : reduced.overhead + reduced.payload < full.overhead + full.payload) :
    reduced.total < full.total := by
  simp only [Cost.overhead, Cost.total] at *
  omega

structure Weights (S : Type) (n : Nat) where
  first : Fin n → S → S → Nat
  second : Fin n → S → S → Nat

def Mask.payload (m : Mask) (first second : Nat) : Nat :=
  if m.occurrence then (if m.first then first else 0) + (if m.second then second else 0) else 0

/-- After a successful successor: one tag dispatch, one mask lookup, one
occurrence test, one optional observer dispatch and, only when retained, two field tests. One packet and one
observer invocation are charged for a retained occurrence. -/
def Mask.charge (m : Mask) (first second : Nat) : Cost :=
  if m.occurrence then
    { selection := 6, payload := m.payload first second, updates := 1, packets := 1 }
  else { selection := 4 }

theorem Mask.charge_payload (m : Mask) (x y : Nat) :
    (m.charge x y).payload = m.payload x y := by
  simp [charge, payload]
  split <;> simp_all

theorem Mask.omitted_charge (m : Mask) (h : m.occurrence = false) (x y : Nat) :
    m.charge x y = { selection := 4 } := by simp [charge, h]

theorem Mask.omitted_first (m : Mask) (h : m.first = false) (x y : Nat) :
    m.charge x y = m.charge 0 y := by simp [charge, payload, h]

theorem Mask.omitted_second (m : Mask) (h : m.second = false) (x y : Nat) :
    m.charge x y = m.charge x 0 := by simp [charge, payload, h]

/-- Additional per-component work after the shared packet has been emitted:
one mask lookup, one occurrence test and one optional update dispatch; when
retained, also two field tests, one projected packet and one observer call. -/
def Mask.projectionCharge (m : Mask) : Cost :=
  if m.occurrence then { selection := 5, packets := 1, updates := 1 }
  else { selection := 3 }

theorem Mask.projectionCharge_bound (m : Mask) : m.projectionCharge.total ≤ 7 := by
  cases h : m.occurrence <;> simp [projectionCharge, Cost.total, h]

variable {n : Nat} {A B : Fin n → Type}

theorem Support.payload_mono {large small : Support n} (h : large.Includes small)
    (k : Fin n) (x y : Nat) : (small k).payload x y ≤ (large k).payload x y := by
  obtain ⟨ho, hf, hs⟩ := h k
  by_cases hocc : (small k).occurrence = true
  · simp only [Mask.payload, hocc, ho hocc, ite_true]
    apply Nat.add_le_add
    · by_cases hb : (small k).first = true
      · simp [hb, hf hocc hb]
      · simp [hb]
    · by_cases hb : (small k).second = true
      · simp [hb, hs hocc hb]
      · simp [hb]
  · simp [Mask.payload, hocc]

theorem Support.union_payload_le (a b : Support n) (k : Fin n) (x y : Nat) :
    ((a.union b) k).payload x y ≤ (a k).payload x y + (b k).payload x y := by
  cases ha : a k with | mk ao af ag =>
  cases hb : b k with | mk bo bf bg =>
  cases ao <;> cases bo <;> cases af <;> cases bf <;> cases ag <;> cases bg <;>
    simp [Support.union, Mask.payload, ha, hb] <;> omega

/-- Product interpretation for a nonempty union. The component projections
inspect the shared packet and invoke no payload producer. -/
def Mask.productCharge (m a b : Mask) (x y : Nat) : Cost :=
  if m.occurrence then (m.charge x y).add (a.projectionCharge.add b.projectionCharge)
  else m.charge x y

theorem Mask.productCharge_bound (m a b : Mask) (x y : Nat) :
    (m.productCharge a b x y).total ≤ (m.charge x y).total + 14 * (m.charge x y).packets := by
  have la := a.projectionCharge_bound
  have lb := b.projectionCharge_bound
  cases h : m.occurrence <;>
    simp [Mask.productCharge, Mask.charge, Cost.add, Cost.total, h] at *
  omega

namespace Program

/-- Call-branch recurrence for the same successor and fuel boundary as
runObserved and runErased. There is one unsuccessful test at an early halt
and no endpoint probe at zero fuel. Charges are diagnostic and run separately. -/
def executionCost (next : S → Option S) (charge : S → S → Cost) :
    Nat → S → Cost
  | 0, _ => {}
  | fuel + 1, s =>
    match next s with
    | none => { tests := 1 }
    | some t => ({ tests := 1, transitions := 1 } : Cost).add
        ((charge s t).add (executionCost next charge fuel t))

def specialisedCost (p : Program S A B) (need : Support n) (w : Weights S n) :
    Nat → S → Cost :=
  executionCost p.next fun s t =>
    let k := p.kind s t
    (need k).charge (w.first k s t) (w.second k s t)

/-- Cost before any downstream projection of the fully constructed packet. -/
def fullCost (p : Program S A B) (w : Weights S n) : Nat → S → Cost :=
  executionCost p.next fun s t =>
    let k := p.kind s t
    { selection := 1, payload := w.first k s t + w.second k s t, updates := 1, packets := 1 }

def erasedCost (p : Program S A B) : Nat → S → Cost :=
  executionCost p.next fun _ _ => {}

theorem erased_instrumentation (p : Program S A B) (fuel : Nat) (s : S) :
    (p.erasedCost fuel s).selection = 0 ∧ (p.erasedCost fuel s).payload = 0 ∧
    (p.erasedCost fuel s).updates = 0 ∧ (p.erasedCost fuel s).packets = 0 := by
  induction fuel generalizing s with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ fuel ih =>
    cases h : p.next s <;> simp_all [erasedCost, executionCost, Cost.add]

theorem specialised_payload_mono (p : Program S A B) {large small : Support n}
    (h : large.Includes small) (w : Weights S n) (fuel : Nat) (s : S) :
    (p.specialisedCost small w fuel s).payload ≤ (p.specialisedCost large w fuel s).payload := by
  induction fuel generalizing s with
  | zero => exact Nat.le_refl 0
  | succ fuel ih =>
    cases hnext : p.next s with
    | none => simp [specialisedCost, executionCost, hnext]
    | some t =>
      simp only [specialisedCost, executionCost, hnext, Cost.add, Nat.zero_add,
        Mask.charge_payload]
      exact Nat.add_le_add (Support.payload_mono h _ _ _) (ih t)

/-- The shared producer charges are bounded by the sum of separate runs. -/
theorem product_payload_le (p : Program S A B) (a b : Support n)
    (w : Weights S n) (fuel : Nat) (s : S) :
    (p.specialisedCost (a.union b) w fuel s).payload ≤
      (p.specialisedCost a w fuel s).payload + (p.specialisedCost b w fuel s).payload := by
  induction fuel generalizing s with
  | zero => exact Nat.le_refl 0
  | succ fuel ih =>
    cases hnext : p.next s with
    | none => simp [specialisedCost, executionCost, hnext]
    | some t =>
      simp only [specialisedCost, executionCost, hnext, Cost.add, Nat.zero_add,
        Mask.charge_payload]
      have step := Support.union_payload_le a b (p.kind s t)
        (w.first (p.kind s t) s t) (w.second (p.kind s t) s t)
      have rest := ih t
      change _ ≤ _ + _ at rest
      simp only [specialisedCost] at rest
      omega

def productCost (p : Program S A B) (a b : Support n) (w : Weights S n) :
    Nat → S → Cost :=
  executionCost p.next fun s t =>
    let k := p.kind s t
    (a.union b k).productCharge (a k) (b k) (w.first k s t) (w.second k s t)

theorem product_cost_bound (p : Program S A B) (a b : Support n)
    (w : Weights S n) (fuel : Nat) (s : S) :
    (p.productCost a b w fuel s).total ≤ (p.specialisedCost (a.union b) w fuel s).total +
      14 * (p.specialisedCost (a.union b) w fuel s).packets := by
  induction fuel generalizing s with
  | zero => exact Nat.le_refl 0
  | succ fuel ih =>
    cases hnext : p.next s with
    | none => simp [productCost, specialisedCost, executionCost, hnext, Cost.total]
    | some t =>
      have rest := ih t
      have step := Mask.productCharge_bound (a.union b (p.kind s t)) (a (p.kind s t))
        (b (p.kind s t)) (w.first (p.kind s t) s t) (w.second (p.kind s t) s t)
      simp only [productCost, specialisedCost] at rest
      simp only [productCost, specialisedCost, executionCost, hnext, Cost.add, Cost.total,
        Nat.zero_add] at step rest ⊢
      omega

end Program
end Incidence.Instrumentation.EventErasure
