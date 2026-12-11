module

public import CRT.Execution.Atlases.Composition
public import CRT.Machines.NativePost.Bits

@[expose] public section

namespace Incidence.AtlasDispatch.Dyadic

open NativePost.Bits Set

/-- A request consists of a precision, an input word width and two
nonnegative words. The admissible ratios satisfy 0 ≤ numerator/denominator < 1. -/
structure Request where
  precision : ℕ
  width : ℕ
  numerator : ℕ
  denominator : ℕ
  deriving DecidableEq, Repr

def Fits (w : ℕ) (x : ℕ × ℕ) : Prop := x.1 < 2 ^ w ∧ x.2 < 2 ^ w
instance (w : ℕ) (x : ℕ × ℕ) : Decidable (Fits w x) :=
  inferInstanceAs (Decidable (x.1 < 2 ^ w ∧ x.2 < 2 ^ w))

def domain (w : ℕ) : Set (ℕ × ℕ) := {x | Fits w x ∧ x.1 < x.2}

def Request.encode (r : Request) : List Bool :=
  header r.precision ++ header r.width ++ binary r.width r.numerator ++ binary r.width r.denominator

def decodeRequest (bits : List Bool) : Option Request :=
  match readHeader bits 0 with
  | none => none
  | some (p, rest) =>
    match readHeader rest 0 with
    | none => none
    | some (w, payload) =>
      if payload.length = w + w then
        some ⟨p, w, value (payload.take w), value (payload.drop w)⟩
      else none

theorem Request.decode_encode (r : Request) (h : Fits r.width (r.numerator, r.denominator)) :
    decodeRequest r.encode = some r := by
  rcases r with ⟨p, w, a, b⟩
  have ha : a < 2 ^ w := h.1
  have hb : b < 2 ^ w := h.2
  simp only [Request.encode, List.append_assoc, decodeRequest, read_header,
    List.length_append, binary_length, ite_true]
  rw [List.take_left' (binary_length w a), List.drop_left' (binary_length w a),
    value_binary, value_binary, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem Request.encode_size (r : Request) :
    r.encode.length = ((r.precision + 1).log2 * 2 + 1) +
      ((r.width + 1).log2 * 2 + 1) + 2 * r.width := by
  simp [Request.encode, header]
  omega

def code (p : ℕ) (x : ℕ × ℕ) : ℕ := (x.1 * 2 ^ p) / x.2

def packet (p : ℕ) (x : ℕ × ℕ) : List Bool := binary p (code p x)

def interpret (bits : List Bool) : ℚ := (value bits : ℚ) / (2 : ℚ) ^ bits.length

def ratio (x : ℕ × ℕ) : ℚ := (x.1 : ℚ) / (x.2 : ℚ)

theorem code_lt (p : ℕ) {x : ℕ × ℕ} (hx : x.1 < x.2) : code p x < 2 ^ p := by
  exact (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt hx)).mpr
    (by simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right hx (by positivity : 0 < 2 ^ p))

theorem packet_exact (p : ℕ) {x : ℕ × ℕ} (hx : x.1 < x.2) :
    (packet p x).length = p ∧ value (packet p x) = code p x := by
  exact ⟨binary_length .., (value_binary ..).trans (Nat.mod_eq_of_lt (code_lt p hx))⟩

theorem floor_error_formula (p : ℕ) {x : ℕ × ℕ} (hx : x.1 < x.2) :
    ratio x - interpret (packet p x) =
      ((((x.1 * 2 ^ p) % x.2 : ℕ) : ℚ)) / ((x.2 : ℚ) * (2 : ℚ) ^ p) := by
  have hb : (0 : ℚ) < (x.2 : ℚ) := by exact_mod_cast Nat.zero_lt_of_lt hx
  have hp : (0 : ℚ) < (2 : ℚ) ^ p := by positivity
  have he : (code p x : ℚ) * (x.2 : ℚ) + (((x.1 * 2 ^ p) % x.2 : ℕ) : ℚ) =
      (x.1 : ℚ) * (2 : ℚ) ^ p := by exact_mod_cast Nat.div_add_mod' (x.1 * 2 ^ p) x.2
  obtain ⟨hlen, hval⟩ := packet_exact p hx
  rw [ratio, interpret, hlen, hval]
  field_simp
  linarith

/-- Exact floor error, including width zero and ties on representable ratios. -/
theorem floor_error (p : ℕ) {x : ℕ × ℕ} (hx : x.1 < x.2) :
    0 ≤ ratio x - interpret (packet p x) ∧
      ratio x - interpret (packet p x) < (1 : ℚ) / 2 ^ p := by
  have hb : (0 : ℚ) < (x.2 : ℚ) := by exact_mod_cast Nat.zero_lt_of_lt hx
  have hp : (0 : ℚ) < (2 : ℚ) ^ p := by positivity
  have hr : ((((x.1 * 2 ^ p) % x.2 : ℕ) : ℚ)) < (x.2 : ℚ) :=
    by exact_mod_cast Nat.mod_lt _ (Nat.zero_lt_of_lt hx)
  rw [floor_error_formula p hx]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_div_iff₀ (mul_pos hb hp) hp]
  exact (mul_lt_mul_of_pos_right hr hp).trans_eq (one_mul _).symm

theorem scaled_fits {w p : ℕ} {x : ℕ × ℕ} (hx : x ∈ domain w) :
    x.1 * 2 ^ p < 2 ^ (w + p) ∧ x.2 < 2 ^ (w + p) := by
  have h : Fits w x := hx.1
  refine ⟨?_, h.2.trans_le (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2)
    (Nat.le_add_right w p))⟩
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_right h.1 (by positivity)

/-- Explicit width tariff for one scaled-product, one quotient and writing
the payload. This is a source model of records, with no division runtime claim. -/
def evaluationCharge (p w : ℕ) : ℕ := 2 * (w + p + 1) + p

def testCharge (w : ℕ) : ℕ := 4 * (w + 1)

def chart (p w : ℕ) : Chart (ℕ × ℕ) (List Bool) :=
  ⟨fun x => decide (Fits w x ∧ x.1 < x.2), packet p, testCharge w,
    evaluationCharge p w, (header w).length, (header p).length⟩

def run (p w : ℕ) (x : ℕ × ℕ) := dispatch x [chart p w]

theorem run_hit (p w : ℕ) {x : ℕ × ℕ} (h : x ∈ domain w) :
    run p w x = (some (packet p x), [.tested true (testCharge w), .evaluated (evaluationCharge p w)]) := by
  have hh : Fits w x ∧ x.1 < x.2 := h
  simp [run, dispatch, chart, hh]

theorem run_miss (p w : ℕ) {x : ℕ × ℕ} (h : x ∉ domain w) :
    run p w x = (none, [.tested false (testCharge w)]) := by
  have hh : ¬ (Fits w x ∧ x.1 < x.2) := h
  have ht : decide (Fits w x ∧ x.1 < x.2) = false := decide_eq_false hh
  simp only [run, dispatch, chart, ht]

theorem run_cost (p w : ℕ) {x : ℕ × ℕ} (h : x ∈ domain w) :
    cost (run p w x) = testCharge w + evaluationCharge p w := by
  rw [run_hit p w h]
  simp [cost, Event.charge]

/-- Single executable entry point for the encoded request, with syntax
failure separate from an inadmissible ratio. -/
def runEncoded (bits : List Bool) : Option (Option (List Bool) × List Event) :=
  (decodeRequest bits).map fun r => run r.precision r.width (r.numerator, r.denominator)

theorem runEncoded_eq (r : Request) (h : Fits r.width (r.numerator, r.denominator)) :
    runEncoded r.encode = some (run r.precision r.width (r.numerator, r.denominator)) := by
  simp [runEncoded, r.decode_encode h]

inductive DigitEvent
  | doubled
  | compared
  | subtracted
  | emitted (bit : Bool)
  deriving DecidableEq, Repr

structure DigitState where
  quotient : ℕ
  remainder : ℕ
  trace : List DigitEvent

/-- Binary long division with one decision per digit. The trace records
arithmetic on the evolving remainder and the emitted fractional digit. -/
def digitLoop (a b : ℕ) : ℕ → DigitState
  | 0 => ⟨0, a, []⟩
  | p + 1 =>
    let s := digitLoop a b p
    let r := 2 * s.remainder
    if b ≤ r then
      ⟨2 * s.quotient + 1, r - b,
        s.trace ++ [.doubled, .compared, .subtracted, .emitted true]⟩
    else
      ⟨2 * s.quotient, r, s.trace ++ [.doubled, .compared, .emitted false]⟩

theorem digitLoop_invariant {a b : ℕ} (hab : a < b) (p : ℕ) :
    (digitLoop a b p).quotient * b + (digitLoop a b p).remainder = a * 2 ^ p ∧
      (digitLoop a b p).remainder < b ∧ (digitLoop a b p).trace.length ≤ 4 * p := by
  induction p with
  | zero => exact ⟨by simp [digitLoop], hab, le_rfl⟩
  | succ p ih =>
    obtain ⟨he, hr, hcost⟩ := ih
    have heq : a * 2 ^ (p + 1) =
        2 * ((digitLoop a b p).quotient * b + (digitLoop a b p).remainder) := by
      rw [pow_succ, ← Nat.mul_assoc, ← he, Nat.mul_comm]
    by_cases h : b ≤ 2 * (digitLoop a b p).remainder
    · simp only [digitLoop, ite_eq_left h]
      refine ⟨?_, by omega, ?_⟩
      · rw [heq, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        omega
      · simp only [List.length_append, List.length_cons, List.length_nil]
        omega
    · simp only [digitLoop, ite_eq_right h]
      refine ⟨?_, by omega, ?_⟩
      · rw [heq, Nat.mul_assoc]
        omega
      · simp only [List.length_append, List.length_cons, List.length_nil]
        omega

theorem digitLoop_code {a b : ℕ} (hab : a < b) (p : ℕ) :
    (digitLoop a b p).quotient = code p (a, b) := by
  obtain ⟨he, hr, _⟩ := digitLoop_invariant hab p
  symm
  change (a * 2 ^ p) / b = (digitLoop a b p).quotient
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.add_mul, Nat.one_mul]
    omega

def DigitEvent.bit : DigitEvent → Option Bool
  | .emitted b => some b
  | _ => none

private theorem value_append_bit (bits : List Bool) (b : Bool) :
    value (bits ++ [b]) = 2 * value bits + b.toNat := by
  induction bits with
  | nil =>
    cases b <;> rfl
  | cons x xs ih =>
    simp only [value, List.cons_append, BitVec.ofBoolListBE, BitVec.toNat_cons',
      Nat.shiftLeft_eq, List.length_append, List.length_singleton] at ih ⊢
    rw [ih, pow_succ]
    ring

private theorem binary_value (bits : List Bool) : binary bits.length (value bits) = bits := by
  apply List.ext_getElem (binary_length ..)
  intro i _ hi
  have h : BitVec.ofNat bits.length (value bits) = BitVec.ofBoolListBE bits := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, value, Nat.mod_eq_of_lt (BitVec.ofBoolListBE bits).isLt]
  simp only [binary, List.getElem_ofFn, h, BitVec.getMsbD_ofBoolListBE,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem digitLoop_emissions (a b p : ℕ) :
    let bs := (digitLoop a b p).trace.filterMap DigitEvent.bit
    bs.length = p ∧ value bs = (digitLoop a b p).quotient := by
  induction p with
  | zero => exact ⟨rfl, rfl⟩
  | succ p ih =>
    obtain ⟨hlen, hval⟩ := ih
    by_cases h : b ≤ 2 * (digitLoop a b p).remainder
    · simp [digitLoop, h, List.filterMap_cons, DigitEvent.bit, hlen, value_append_bit, hval]
    · simp [digitLoop, h, List.filterMap_cons, DigitEvent.bit, hlen, value_append_bit, hval]

/-- Long division reads the same admissible request and returns the same
binary payload as the quotient implementation. Its arithmetic trace is
separate from the comparison trace of the enclosing chart. -/
def runDigits (p w : ℕ) (x : ℕ × ℕ) : Option (List Bool × List DigitEvent) :=
  if Fits w x ∧ x.1 < x.2 then
    let s := digitLoop x.1 x.2 p
    some (s.trace.filterMap DigitEvent.bit, s.trace)
  else none

theorem runDigits_output (p w : ℕ) (x : ℕ × ℕ) :
    (runDigits p w x).map Prod.fst = (run p w x).1 := by
  have ht : x ∈ domain w ↔ Fits w x ∧ x.1 < x.2 := Iff.rfl
  by_cases h : x ∈ domain w
  · rw [run_hit p w h]
    unfold runDigits
    rw [ite_eq_left (ht.mp h)]
    let s := digitLoop x.1 x.2 p
    have hs : (s.trace.filterMap DigitEvent.bit).length = p ∧
        value (s.trace.filterMap DigitEvent.bit) = s.quotient := digitLoop_emissions _ _ _
    have hbits := binary_value (s.trace.filterMap DigitEvent.bit)
    rw [hs.1, hs.2, show s.quotient = code p x from digitLoop_code (ht.mp h).2 p] at hbits
    exact congrArg some hbits.symm
  · rw [run_miss p w h]
    unfold runDigits
    rw [ite_eq_right (fun he => h (ht.mpr he))]
    rfl

theorem runDigits_records (p w : ℕ) {x : ℕ × ℕ} {bits : List Bool} {tr : List DigitEvent}
    (h : runDigits p w x = some (bits, tr)) : bits.length = p ∧ tr.length ≤ 4 * p := by
  unfold runDigits at h
  split at h
  · rename_i hx
    have hh := Option.some.inj h
    exact ⟨(congrArg (fun q : List Bool × List DigitEvent => q.1.length) hh).symm.trans
      (digitLoop_emissions x.1 x.2 p).1, (congrArg (fun q : List Bool × List DigitEvent => q.2.length) hh) ▸
      (digitLoop_invariant hx.2 p).2.2⟩
  · contradiction

theorem doubled_remainder_fits (p w : ℕ) {x : ℕ × ℕ} (h : x ∈ domain w) :
    2 * (digitLoop x.1 x.2 p).remainder < 2 ^ (w + 1) := by
  obtain ⟨_, hr, _⟩ := digitLoop_invariant h.2 p
  rw [pow_succ, Nat.mul_comm]
  exact Nat.mul_lt_mul_of_pos_right (hr.trans h.1.2) (by decide)

def DigitEvent.units (width : ℕ) : DigitEvent → ℕ
  | .emitted _ => 1
  | _ => width + 1

abbrev digitObserver (width : ℕ) : Instrumentation.EventObserver DigitEvent :=
  ⟨ℕ, 0, fun acc e => acc + e.units width⟩

theorem digitObserver_bound (width : ℕ) (tr : List DigitEvent) (acc : ℕ) :
    tr.foldl (digitObserver width).observe acc ≤ acc + tr.length * (width + 1) := by
  induction tr generalizing acc with
  | nil => simp
  | cons e tr ih =>
    simp only [List.foldl_cons, List.length_cons]
    refine (ih (acc + e.units width)).trans ?_
    have h : e.units width ≤ width + 1 := by cases e <;> simp [DigitEvent.units]
    rw [Nat.add_mul, Nat.one_mul]
    calc
      _ ≤ acc + (width + 1) + tr.length * (width + 1) :=
        Nat.add_le_add_right (Nat.add_le_add_left h acc) _
      _ = _ := by ac_rfl

theorem runDigits_charge (p w : ℕ) {x : ℕ × ℕ} {bits : List Bool} {tr : List DigitEvent}
    (h : runDigits p w x = some (bits, tr)) :
    testCharge w + tr.foldl (digitObserver w).observe 0 ≤ testCharge w + 4 * p * (w + 1) := by
  have hlen := (runDigits_records p w h).2
  exact Nat.add_le_add_left
    ((digitObserver_bound w tr 0).trans (by simpa using Nat.mul_le_mul_right (w + 1) hlen)) _

theorem concrete :
    (run 3 2 (1, 3)).1 = some [false, true, false] ∧
    (run 4 2 (1, 3)).1 = some [false, true, false, true] ∧
    (run 0 2 (1, 3)).1 = some [] ∧
    (run 3 2 (3, 3)).1 = none ∧
    (run 3 2 (0, 0)).1 = none := by decide +kernel

end Incidence.AtlasDispatch.Dyadic
