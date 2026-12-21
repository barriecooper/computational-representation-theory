module

public import CRT.Execution.Observers.EventErasure

/-!
# Accounting for selective event construction

Separate producer work from dispatch and observer invocation. The source
tariff counts explicit operations and makes no wall-clock prediction.
-/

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

/-- Combine component charges across consecutive operations. -/
def Cost.add (a b : Cost) : Cost :=
  ⟨a.tests + b.tests, a.transitions + b.transitions, a.selection + b.selection,
   a.payload + b.payload, a.updates + b.updates, a.packets + b.packets⟩

/-- Unit tariff for control, transitions, update invocations and packets.
Producer weights already express the caller's corresponding work units. -/
def Cost.total (c : Cost) : Nat :=
  c.tests + c.transitions + c.selection + c.payload + c.updates + c.packets

/-- Total charge excluding payload production. -/
def Cost.overhead (c : Cost) : Nat :=
  c.tests + c.transitions + c.selection + c.updates + c.packets

/-- Compare implementations after accounting for selection work. -/
theorem Cost.total_lt_of_savings (full reduced : Cost)
    (h : reduced.overhead + reduced.payload < full.overhead + full.payload) :
    reduced.total < full.total := by
  simp only [Cost.overhead, Cost.total] at *
  omega

/-- Producer costs indexed by kind and both endpoints. -/
structure Weights (S : Type) (n : Nat) where
  first : Fin n → S → S → Nat
  second : Fin n → S → S → Nat

/-- Charge only fields actually requested at a retained occurrence. -/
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

@[simp] theorem Cost.add_zero (c : Cost) : c.add {} = c := by
  cases c <;> rfl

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

/-- Execution profile for the selected producers and dispatches. -/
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


/-- Evaluate each field and its producer charge together in the selected branch.
The tariff includes the optional update dispatch of the consuming runner. -/
def emitCosted (p : Program S A B) (need : Support n) (w : Weights S n)
    (s t : S) : Option (Packet A B) × Cost :=
  let k := p.kind s t
  let m := need k
  if m.occurrence then
    let first := if m.first then (some (p.first k s t), w.first k s t) else (none, 0)
    let second := if m.second then (some (p.second k s t), w.second k s t) else (none, 0)
    (some ⟨k, first.1, second.1⟩,
      { selection := 6, payload := first.2 + second.2, updates := 1, packets := 1 })
  else (none, { selection := 4 })

/-- One success exposes exactly the selected packet and the existing tariff. -/
theorem emitCosted_eq (p : Program S A B) (need : Support n) (w : Weights S n)
    (s t : S) :
    p.emitCosted need w s t = (p.emit need s t,
      (need (p.kind s t)).charge (w.first (p.kind s t) s t) (w.second (p.kind s t) s t)) := by
  unfold emitCosted emit packet Mask.charge Mask.payload
  repeat' split <;> simp_all

/-- Operational execution with an optional event and its local charge.
An update can add work after inspecting a retained packet. -/
def runCosted (next : S → Option S) (emit : S → S → Option E × Cost)
    (update : X → E → X × Cost) : Nat → S → X → (S × X) × Cost
  | 0, s, x => ((s, x), {})
  | fuel + 1, s, x =>
    match next s with
    | none => ((s, x), { tests := 1 })
    | some t =>
      let (packet, charge) := emit s t
      let (y, extra) := match packet with
        | none => (x, ({} : Cost))
        | some event => update x event
      let (result, rest) := runCosted next emit update fuel t y
      (result, ({ tests := 1, transitions := 1 } : Cost).add ((charge.add extra).add rest))

theorem runCosted_result (next : S → Option S) (emit : S → S → Option E × Cost)
    (update : X → E → X × Cost) (initial : X) (fuel : Nat) (s : S) (x : X) :
    (runCosted next emit update fuel s x).1 =
      runObserved (fun s => (next s).map fun t => (t, (emit s t).1))
        ((⟨X, initial, fun x e => (update x e).1⟩ : EventObserver E).project id) fuel s x := by
  induction fuel generalizing s x with
  | zero => rfl
  | succ fuel ih =>
    cases h : next s with
    | none => simp [runCosted, runObserved, h]
    | some t =>
      cases he : (emit s t).1 with
      | none => simpa [runCosted, runObserved, EventObserver.project, h, he] using ih t x
      | some e => simpa [runCosted, runObserved, EventObserver.project, h, he] using ih t (update x e).1

theorem runCosted_charge (next : S → Option S) (emit : S → S → Option E × Cost)
    (update : X → E → X × Cost) (extra : E → Cost)
    (hupdate : ∀ x e, (update x e).2 = extra e) (fuel : Nat) (s : S) (x : X) :
    (runCosted next emit update fuel s x).2 =
      executionCost next (fun s t => (emit s t).2.add (((emit s t).1.map extra).getD {})) fuel s := by
  induction fuel generalizing s x with
  | zero => rfl
  | succ fuel ih =>
    cases h : next s with
    | none => simp [runCosted, executionCost, h]
    | some t =>
      cases he : (emit s t).1 with
      | none => simp [runCosted, executionCost, h, he, ih]
      | some e => simp [runCosted, executionCost, h, he, hupdate, ih]

/-- Execution tariff selected by the actual compiled dispatch. -/
def compiledCost (p : Program S A B) (need : Support n) (w : Weights S n) : Nat → S → Cost :=
  if need.isEmpty then p.erasedCost else p.specialisedCost need w

def compiledProductCost (p : Program S A B) (a b : Support n) (w : Weights S n) :
    Nat → S → Cost :=
  if (a.union b).isEmpty then p.erasedCost else p.productCost a b w

/-- The empty path incurs no execution instrumentation. Setup is excluded. -/
theorem compiledCost_empty (p : Program S A B) (need : Support n)
    (w : Weights S n) (h : need.isEmpty = true) :
    p.compiledCost need w = p.erasedCost := by simp [compiledCost, h]

theorem compiledProductCost_empty (p : Program S A B) (a b : Support n)
    (w : Weights S n) (h : (a.union b).isEmpty = true) :
    p.compiledProductCost a b w = p.erasedCost := by simp [compiledProductCost, h]

theorem compiledCost_nonempty (p : Program S A B) (need : Support n)
    (w : Weights S n) (h : need.isEmpty = false) :
    p.compiledCost need w = p.specialisedCost need w := by simp [compiledCost, h]

theorem compiledProductCost_nonempty (p : Program S A B) (a b : Support n)
    (w : Weights S n) (h : (a.union b).isEmpty = false) :
    p.compiledProductCost a b w = p.productCost a b w := by simp [compiledProductCost, h]

/-- The erased operational interpreter visits each successor once and carries
only its mathematical state and the core charge. -/
def runErasedCosted (next : S → Option S) : Nat → S → S × Cost
  | 0, s => (s, {})
  | fuel + 1, s =>
    match next s with
    | none => (s, { tests := 1 })
    | some t =>
      let (result, rest) := runErasedCosted next fuel t
      (result, ({ tests := 1, transitions := 1 } : Cost).add rest)

theorem runErasedCosted_eq (next : S → Option S) (fuel : Nat) (s : S) :
    runErasedCosted next fuel s =
      (StagedStep.runErased next fuel s, executionCost next (fun _ _ => {}) fuel s) := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    cases h : next s <;> simp [runErasedCosted, StagedStep.runErased, executionCost, Cost.add, h, ih]

def compileCostedWith (p : Program S A B) (need : Support n) (w : Weights S n)
    (o : EventObserver (Packet A B)) (extra : Packet A B → Cost)
    (fuel : Nat) (s : S) (x : o.State) : (S × o.State) × Cost :=
  if need.isEmpty then
    let (result, cost) := runErasedCosted p.next fuel s
    ((result, x), cost)
  else
    let table := Vector.ofFn need
    runCosted p.next (p.emitCosted (Support.lookup table) w)
      (fun x e => (o.observe x e, extra e)) fuel s x

theorem compileCostedWith_result (p : Program S A B) (need : Support n) (w : Weights S n)
    (o : EventObserver (Packet A B)) (extra : Packet A B → Cost)
    (fuel : Nat) (s : S) (x : o.State) :
    (p.compileCostedWith need w o extra fuel s x).1 = p.compile need o fuel s x := by
  by_cases h : need.isEmpty = true
  · simp [compileCostedWith, compile, h, runErasedCosted_eq]
  · simp [compileCostedWith, compile, h, Support.lookup_ofFn]
    simpa only [emitCosted_eq, run] using
      (runCosted_result p.next (p.emitCosted need w) (fun x e => (o.observe x e, extra e))
        o.initial fuel s x)

def compileCosted (p : Program S A B) (need : Support n) (w : Weights S n)
    (o : EventObserver (Packet A B)) (fuel : Nat) (s : S) (x : o.State) :
    (S × o.State) × Cost :=
  p.compileCostedWith need w o (fun _ => {}) fuel s x

theorem compileCosted_eq (p : Program S A B) (need : Support n) (w : Weights S n)
    (o : EventObserver (Packet A B)) (fuel : Nat) (s : S) (x : o.State) :
    p.compileCosted need w o fuel s x = (p.compile need o fuel s x, p.compiledCost need w fuel s) := by
  refine Prod.ext (p.compileCostedWith_result need w o (fun _ => {}) fuel s x) ?_
  by_cases h : need.isEmpty = true
  · simp [compileCosted, compileCostedWith, compiledCost, h, runErasedCosted_eq, erasedCost]
  · have hz (e : Option (Packet A B)) : (e.map (fun _ => ({} : Cost))).getD {} = {} := by
      cases e <;> rfl
    simp [compileCosted, compileCostedWith, compiledCost, h, Support.lookup_ofFn]
    simpa [emitCosted_eq, specialisedCost, hz] using
      (runCosted_charge p.next (p.emitCosted need w) (fun x e => (o.observe x e, {}))
        (fun _ => {}) (fun _ _ => rfl) fuel s x)

def productCosted (p : Program S A B) (a b : Support n) (w : Weights S n)
    (o q : EventObserver (Packet A B)) (fuel : Nat) (s : S) (x : o.State) (y : q.State) :
    (S × (o.State × q.State)) × Cost :=
  p.compileCostedWith (a.union b) w
    ((o.project (Packet.project a)).product (q.project (Packet.project b)))
    (fun e => (a e.kind).projectionCharge.add (b e.kind).projectionCharge) fuel s (x, y)

theorem productCosted_eq (p : Program S A B) (a b : Support n) (w : Weights S n)
    (o q : EventObserver (Packet A B)) (fuel : Nat) (s : S) (x : o.State) (y : q.State) :
    p.productCosted a b w o q fuel s x y =
      (p.runProduct a b o q fuel s x y, p.compiledProductCost a b w fuel s) := by
  let observer := (o.project (Packet.project a)).product (q.project (Packet.project b))
  let extra := fun e : Packet A B => (a e.kind).projectionCharge.add (b e.kind).projectionCharge
  apply Prod.ext
  · rw [runProduct_eq_compile]
    exact p.compileCostedWith_result (a.union b) w observer extra fuel s (x, y)
  · change (p.compileCostedWith (a.union b) w observer extra fuel s (x, y)).2 = _
    by_cases h : (a.union b).isEmpty = true
    · simp [compileCostedWith, compiledProductCost, h, runErasedCosted_eq, erasedCost]
    · have localCharge (s t : S) :
          (p.emitCosted (a.union b) w s t).2.add
            (((p.emitCosted (a.union b) w s t).1.map extra).getD {}) =
          let k := p.kind s t
          (a.union b k).productCharge (a k) (b k) (w.first k s t) (w.second k s t) := by
        rw [emitCosted_eq]
        by_cases he : (a.union b (p.kind s t)).occurrence = true <;>
          simp [emit, he, Mask.productCharge, packet, extra]
      simp [compileCostedWith, compiledProductCost, h, Support.lookup_ofFn]
      simpa only [localCharge, productCost] using
        (runCosted_charge p.next (p.emitCosted (a.union b) w)
          (fun z e => (observer.observe z e, extra e)) extra (fun _ _ => rfl) fuel s (x, y))

private theorem zeroInstrument_of_erased (p : Program S A B) (fuel : Nat) (s : S) :
    let c := p.erasedCost fuel s
    c.selection + c.payload + c.updates + c.packets = 0 := by
  obtain ⟨hs, hp, hu, hc⟩ := p.erased_instrumentation fuel s
  simp [hs, hp, hu, hc]

theorem compiled_zero_instrumentation (p : Program S A B) (need : Support n) (w : Weights S n)
    (h : need.isEmpty = true) (fuel : Nat) (s : S) :
    let c := p.compiledCost need w fuel s
    c.selection + c.payload + c.updates + c.packets = 0 := by
  rw [compiledCost_empty p need w h]
  exact zeroInstrument_of_erased p fuel s

theorem compiledProduct_zero_instrumentation (p : Program S A B) (a b : Support n)
    (w : Weights S n) (h : (a.union b).isEmpty = true) (fuel : Nat) (s : S) :
    let c := p.compiledProductCost a b w fuel s
    c.selection + c.payload + c.updates + c.packets = 0 := by
  rw [compiledProductCost_empty p a b w h]
  exact zeroInstrument_of_erased p fuel s

end Program
end Incidence.Instrumentation.EventErasure
