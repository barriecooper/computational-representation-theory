module

public import CRT.Transformations.Reciprocal.Schedule

@[expose] public section

namespace Incidence.ReciprocalSchedule

variable {R : Type*} [CommRing R]

/-- Separate namespaces prevent aliasing between immutable inputs, saved
prefixes, backward accumulators, and ordered outputs. -/
inductive ProductRegister
  | input (index : ℕ)
  | prefixProduct (index : ℕ)
  | backward (index : ℕ)
  | output (index : ℕ)
  deriving DecidableEq

/-- Complementary products start the backward pass at one. Batch inversion
starts it with the inverse of the total product. -/
inductive ProductMode
  | complement
  | batch

open ProductRegister

def forwardStep (i : ℕ) : Instruction ProductRegister R :=
  .mul (.prefixProduct (i + 1)) (.register (.prefixProduct i)) (.register (.input i))

def backwardSteps (i : ℕ) : List (Instruction ProductRegister R) :=
  [.mul (.backward i) (.register (.input i)) (.register (.backward (i + 1))),
   .mul (.output i) (.register (.prefixProduct i)) (.register (.backward (i + 1)))]

/-- In complement mode the terminal backward register is initialized to one
by the caller. In batch mode the only inverse overwrites that register. -/
def productCode (mode : ProductMode) (i : ℕ) : ℕ → List (Instruction ProductRegister R)
  | 0 => match mode with
    | .complement => []
    | .batch => [.inv (.backward i) (.register (.prefixProduct i))]
  | n + 1 => forwardStep i :: (productCode mode (i + 1) n ++ backwardSteps i)

def readRegisters (f : ℕ → R) (i : ℕ) : ℕ → List R
  | 0 => []
  | n + 1 => f i :: readRegisters f (i + 1) n

omit [CommRing R] in
private theorem readRegisters_congr {f g : ℕ → R} (i n : ℕ) (h : ∀ j ≥ i, f j = g j) :
    readRegisters f i n = readRegisters g i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [readRegisters, h i le_rfl, List.cons.injEq, true_and]
    exact ih (i + 1) fun j hj => h j (by omega)

def inputState (xs : List R) (acc : R) : ProductRegister → R
  | .input i => xs[i]?.getD 0
  | .prefixProduct 0 => acc
  | .backward _ => 1
  | _ => 0

private theorem readRegisters_inputs (xs : List R) (acc : R) :
    readRegisters (inputState xs acc ∘ ProductRegister.input) 0 xs.length = xs := by
  have aux (i n : ℕ) (hn : i + n = xs.length) :
      readRegisters (inputState xs acc ∘ ProductRegister.input) i n = xs.drop i := by
    induction n generalizing i with
    | zero =>
      have hi : i = xs.length := by omega
      simp [readRegisters, hi]
    | succ n ih =>
      rw [readRegisters, ih (i + 1) (by omega)]
      have hi : i < xs.length := by omega
      rw [← List.getElem_cons_drop hi]
      simp [inputState, List.getElem?_eq_getElem hi]
  exact (aux 0 xs.length (by simp)).trans List.drop_zero

def terminal (mode : ProductMode) (inverse : R → Option R) (p : R) : Option R :=
  match mode with
  | .complement => some 1
  | .batch => inverse p

/-- A shared specification for the two backward passes. -/
def productSpec (mode : ProductMode) (inverse : R → Option R) (acc : R) :
    List R → Option (R × List R)
  | [] => (terminal mode inverse acc).map fun q => (q, [])
  | x :: xs => (productSpec mode inverse (acc * x) xs).map fun (q, out) =>
      (x * q, (acc * q) :: out)

/-- The subprogram can write later prefixes and current or later accumulator
and output registers. The other registers are protected. -/
def Protected (i : ℕ) : ProductRegister → Prop
  | .input _ => True
  | .prefixProduct j => j ≤ i
  | .backward j | .output j => j < i

private def forwardState (state : ProductRegister → R) (i : ℕ) : ProductRegister → R :=
  Function.update state (.prefixProduct (i + 1)) (state (.prefixProduct i) * state (.input i))

private def backwardState (state : ProductRegister → R) (i : ℕ) : ProductRegister → R :=
  Function.update
    (Function.update state (.backward i) (state (.input i) * state (.backward (i + 1))))
    (.output i) (state (.prefixProduct i) * state (.backward (i + 1)))

private theorem run_backwardSteps (inverse : R → Option R) (state : ProductRegister → R) (i : ℕ) :
    run inverse state (backwardSteps i) = some (backwardState state i) := by
  simp [backwardSteps, backwardState, run, Instruction.run, Operand.read, Function.update]

private theorem forwardState_protected (state : ProductRegister → R) (i : ℕ) {r : ProductRegister}
    (h : Protected i r) : forwardState state i r = state r := by
  cases r with
  | input j => simp [forwardState, Function.update]
  | prefixProduct j =>
    have hj : j ≠ i + 1 := by
      change j ≤ i at h
      omega
    simp [forwardState, Function.update, hj]
  | backward j => simp [forwardState, Function.update]
  | output j => simp [forwardState, Function.update]

private theorem backwardState_protected (state : ProductRegister → R) (i : ℕ) {r : ProductRegister}
    (h : Protected i r) : backwardState state i r = state r := by
  cases r with
  | input j => simp [backwardState, Function.update]
  | prefixProduct j => simp [backwardState, Function.update]
  | backward j =>
    have hj : j ≠ i := by
      change j < i at h
      omega
    simp [backwardState, Function.update, hj]
  | output j =>
    have hj : j ≠ i := by
      change j < i at h
      omega
    simp [backwardState, Function.update, hj]

def ProductResult (i n : ℕ) (state : ProductRegister → R) (q : R) (out : List R)
    (next : ProductRegister → R) : Prop :=
  next (.backward i) = q ∧ readRegisters (next ∘ ProductRegister.output) i n = out ∧
    ∀ r, Protected i r → next r = state r

/-- Agreement covers both failure and the full ordered output from the
existing instruction interpreter. -/
theorem run_productCode (mode : ProductMode) (inverse : R → Option R)
    (state : ProductRegister → R) (i n : ℕ)
    (seed : state (.backward (i + n)) = 1) :
    match productSpec mode inverse (state (.prefixProduct i))
        (readRegisters (state ∘ ProductRegister.input) i n) with
    | none => run inverse state (productCode mode i n) = none
    | some (q, out) => ∃ next, run inverse state (productCode mode i n) = some next ∧
        ProductResult i n state q out next := by
  induction n generalizing i state with
  | zero =>
    cases mode with
    | complement =>
      exact ⟨state, rfl, by simpa using seed, rfl, fun _ _ => rfl⟩
    | batch =>
      simp only [readRegisters, productSpec, terminal, productCode]
      cases h : inverse (state (.prefixProduct i)) with
      | none => simp [run, Instruction.run, Operand.read, h]
      | some q =>
        refine ⟨Function.update state (.backward i) q, ?_, ?_, rfl, ?_⟩
        · simp [run, Instruction.run, Operand.read, h]
        · simp
        · intro r hr
          have hne : r ≠ .backward i := by
            intro he
            subst r
            exact (Nat.lt_irrefl i) hr
          exact Function.update_of_ne hne _ _
  | succ n ih =>
    let mid := forwardState state i
    have hm : mid (.prefixProduct (i + 1)) = state (.prefixProduct i) * state (.input i) := by
      simp [mid, forwardState]
    have hs : mid (.backward (i + 1 + n)) = 1 := by
      simpa [mid, forwardState, Function.update, show i + 1 + n = i + (n + 1) by omega] using seed
    have hi : readRegisters (mid ∘ ProductRegister.input) (i + 1) n =
        readRegisters (state ∘ ProductRegister.input) (i + 1) n :=
      readRegisters_congr _ _ fun j _ => forwardState_protected state i (r := .input j) trivial
    have recursion := ih mid (i + 1) hs
    rw [hm, hi] at recursion
    simp only [readRegisters, productSpec, Function.comp_apply]
    cases h : productSpec mode inverse (state (.prefixProduct i) * state (.input i))
        (readRegisters (state ∘ ProductRegister.input) (i + 1) n) with
    | none =>
      rw [h] at recursion
      change run inverse mid (productCode mode (i + 1) n ++ backwardSteps i) = none
      rw [run_append, recursion]
      rfl
    | some result =>
      obtain ⟨q, out⟩ := result
      rw [h] at recursion
      obtain ⟨next, hrun, hq, hout, keep⟩ := recursion
      refine ⟨backwardState next i, ?_, ?_, ?_, ?_⟩
      · change run inverse mid (productCode mode (i + 1) n ++ backwardSteps i) = _
        rw [run_append, hrun]
        exact run_backwardSteps inverse next i
      · have hin := keep (.input i) trivial
        have hsame := forwardState_protected state i (r := .input i) trivial
        simp [backwardState, Function.update, hq, hin, show mid (.input i) = _ from hsame]
      · have hp := keep (.prefixProduct i) (by change i ≤ i + 1; omega)
        have hp' : mid (.prefixProduct i) = state (.prefixProduct i) :=
          forwardState_protected state i (r := .prefixProduct i) le_rfl
        have htail : readRegisters (backwardState next i ∘ ProductRegister.output) (i + 1) n =
            readRegisters (next ∘ ProductRegister.output) (i + 1) n := by
          apply readRegisters_congr
          intro j hj
          have hne : j ≠ i := by omega
          simp [backwardState, Function.update, hne]
        simp only [readRegisters, Function.comp_apply]
        rw [htail, hout]
        simp [backwardState, Function.update, hq, hp, hp']
      · intro r hr
        have hstep : Protected (i + 1) r := by
          cases r <;> simp only [Protected] at hr ⊢ <;> omega
        rw [backwardState_protected next i hr, keep r hstep]
        exact forwardState_protected state i hr

omit [CommRing R] in
theorem productCode_cost (mode : ProductMode) (i n : ℕ) :
    cost (productCode (R := R) mode i n) =
      (0, 3 * n, match mode with | .complement => 0 | .batch => 1) := by
  induction n generalizing i with
  | zero => cases mode <;> rfl
  | succ n ih =>
    change cost ([forwardStep i] ++ (productCode mode (i + 1) n ++ backwardSteps i)) = _
    have hf : cost ([forwardStep (R := R) i]) = (0, 1, 0) := by rfl
    have hb : cost (backwardSteps (R := R) i) = (0, 2, 0) := by rfl
    rw [cost_append, cost_append, ih, hf, hb]
    simp
    omega

/-- Execute code against a list of supplied inputs and decode the output
registers in the same order. The code is compiled from the arity alone. -/
def runProduct (mode : ProductMode) (inverse : R → Option R) (acc : R) (xs : List R) :
    Option (List R) :=
  (run inverse (inputState xs acc) (productCode mode 0 xs.length)).map
    (fun state => readRegisters (state ∘ ProductRegister.output) 0 xs.length)

theorem runProduct_spec (mode : ProductMode) (inverse : R → Option R) (acc : R) (xs : List R) :
    runProduct mode inverse acc xs = (productSpec mode inverse acc xs).map Prod.snd := by
  have hr := run_productCode mode inverse (inputState xs acc) 0 xs.length rfl
  rw [readRegisters_inputs] at hr
  change (match productSpec mode inverse acc xs with
    | none => _
    | some (q, out) => ∃ next, _ ∧ ProductResult 0 xs.length (inputState xs acc) q out next) at hr
  unfold runProduct
  cases h : productSpec mode inverse acc xs with
  | none => rw [h] at hr; rw [hr]; rfl
  | some result =>
    obtain ⟨q, out⟩ := result
    rw [h] at hr
    obtain ⟨next, hn, _, ho, _⟩ := hr
    rw [hn]
    exact congrArg some ho

theorem productSpec_complements (inverse : R → Option R) (acc : R) (xs : List R) :
    productSpec .complement inverse acc xs = some ((complements acc xs).1, (complements acc xs).2.1) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [productSpec, ih, Option.map_some, complements]

theorem productSpec_batchAux (inverse : R → Option R) (acc : R) (xs : List R) :
    productSpec .batch inverse acc xs =
      (batchAux inverse acc xs).map fun (q, out, _) => (q, out) := by
  induction xs generalizing acc with
  | nil => simp [productSpec, terminal, batchAux, Option.map_map, Function.comp_def]
  | cons x xs ih =>
    simp [productSpec, batchAux, ih, Option.map_map, Function.comp_def]

/-- Reverse reconstruction from supplied determinants and a supplied group
reciprocal. The return value is read from the ordered output registers. -/
def runComplementCode (s : R) (xs : List R) : Option (List R) :=
  runProduct .complement (fun _ => none) s xs

theorem runComplementCode_eq (s : R) (xs : List R) :
    runComplementCode s xs = some (reconstruct s xs).1 := by
  rw [runComplementCode, runProduct_spec, productSpec_complements]
  rfl

theorem reconstruct_length (s : R) (xs : List R) : (reconstruct s xs).1.length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    change ((s * (complements (s * x) xs).1) :: (reconstruct (s * x) xs).1).length = _
    simp [ih]

/-- Empty batches have no instructions and need no inverse. -/
def batchCode (n : ℕ) : List (Instruction ProductRegister R) :=
  match n with
  | 0 => []
  | n + 1 => productCode .batch 0 (n + 1)

omit [CommRing R] in
theorem batchCode_cost (n : ℕ) :
    cost (batchCode (R := R) n) = (0, 3 * n, if n = 0 then 0 else 1) := by
  cases n with
  | zero => rfl
  | succ n => simp [batchCode, productCode_cost]

def runBatchCode (inverse : R → Option R) (xs : List R) : Option (List R × (ℕ × ℕ × ℕ)) :=
  (run inverse (inputState xs 1) (batchCode xs.length)).map
    (fun state => (readRegisters (state ∘ ProductRegister.output) 0 xs.length,
      cost (batchCode (R := R) xs.length)))

private theorem batchAux_length_cost (inverse : R → Option R) (acc : R) (xs : List R)
    (q : R) (out : List R) (muls : ℕ) (h : batchAux inverse acc xs = some (q, out, muls)) :
    muls = 3 * xs.length := by
  induction xs generalizing acc q out muls with
  | nil =>
    cases hi : inverse acc <;> simp [batchAux, hi] at h
    exact h.2.2.symm
  | cons x xs ih =>
    cases hi : batchAux inverse (acc * x) xs with
    | none => simp [batchAux, hi] at h
    | some result =>
      obtain ⟨q', out', m⟩ := result
      simp [batchAux, hi] at h
      rw [← h.2.2, ih _ _ _ _ hi]
      simp [Nat.mul_succ]

theorem runBatchCode_eq (inverse : R → Option R) (xs : List R) :
    runBatchCode inverse xs = batch inverse xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have hr : runBatchCode inverse (x :: xs) = (runProduct .batch inverse 1 (x :: xs)).map
        (fun out => (out, cost (batchCode (R := R) (x :: xs).length))) := by
      simp only [runBatchCode, runProduct, List.length_cons, batchCode, Option.map_map, Function.comp_def]
    rw [hr, runProduct_spec, productSpec_batchAux, batchCode_cost]
    cases h : batchAux inverse 1 (x :: xs) with
    | none => simp [batch, h]
    | some result =>
      obtain ⟨q, out, muls⟩ := result
      have hm := batchAux_length_cost inverse 1 (x :: xs) q out muls h
      simp [batch, h, hm]

theorem runBatchCode_nonempty_none_iff (inverse : R → Option R) (x : R) (xs : List R) :
    runBatchCode inverse (x :: xs) = none ↔ inverse ((x :: xs).prod) = none := by
  rw [runBatchCode_eq, batch_nonempty_none_iff]

/-- A supplied successful oracle answer at the total product guarantees
execution succeeds. Soundness is needed separately for inverse correctness. -/
theorem runBatchCode_succeeds (inverse : R → Option R) (xs : List R)
    (h : inverse xs.prod ≠ none) : ∃ result, runBatchCode inverse xs = some result := by
  cases xs with
  | nil => exact ⟨([], (0, 0, 0)), rfl⟩
  | cons x xs =>
    cases hr : runBatchCode inverse (x :: xs) with
    | none => exact False.elim (h ((runBatchCode_nonempty_none_iff inverse x xs).mp hr))
    | some result => exact ⟨result, rfl⟩

end Incidence.ReciprocalSchedule
