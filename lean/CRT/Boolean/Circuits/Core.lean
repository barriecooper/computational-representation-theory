module

public import Mathlib.Basic.Finite.Prod

@[expose] public section

namespace Incidence.BooleanCircuit

/-- Operands are ports, so the two indices of a binary instruction may coincide. -/
inductive Node (I V : Type) where
  | input (i : I)
  | constant (b : Bool)
  | and (a b : V)
  | or (a b : V)
  | not (a : V)

def Node.operands : Node I V → List V
  | .input _ | .constant _ => []
  | .and a b | .or a b => [a, b]
  | .not a => [a]

def Node.eval (x : I → Bool) (s : V → Bool) : Node I V → Bool
  | .input i => x i
  | .constant b => b
  | .and a b => s a && s b
  | .or a b => s a || s b
  | .not a => !s a

def Node.isGate : Node I V → Bool
  | .input _ | .constant _ => false
  | _ => true

theorem Node.eval_congr (row : Node I V) (x : I → Bool) (s t : V → Bool)
    (h : ∀ u ∈ row.operands, s u = t u) : row.eval x s = row.eval x t := by
  cases row <;> simp_all [operands, eval]

/-- Storage indices and topological ranks are independent. Equal ranks are allowed. -/
structure Circuit (m n : Nat) where
  row : Fin n → Node (Fin m) (Fin n)
  output : Fin n
  rank : Fin n → Nat
  rankBound : Nat
  rank_lt (v : Fin n) : rank v < rankBound
  earlier (v u : Fin n) : u ∈ (row v).operands → rank u < rank v

namespace Circuit

variable (C : Circuit m n)

def Equations (x : Fin m → Bool) (s : Fin n → Bool) : Prop :=
  ∀ v, s v = (C.row v).eval x s

/-- A rank bucket contains every stored instruction of this rank, with operands intact. -/
def bucket (k : Nat) : List (Fin n) :=
  (List.finRange n).filter fun v => C.rank v == k

@[simp] theorem mem_bucket (k : Nat) (v : Fin n) : v ∈ C.bucket k ↔ C.rank v = k := by
  simp [bucket]

def step (x : Fin m → Bool) (s : Fin n → Bool) (v : Fin n) : Fin n → Bool :=
  let b := (C.row v).eval x s
  fun u => if u = v then b else s u

theorem fold_bucket (x : Fin m → Bool) (k : Nat) (s : Fin n → Bool)
    (vs : List (Fin n)) (hr : ∀ v ∈ vs, C.rank v = k) (u : Fin n) :
    vs.foldl (C.step x) s u =
      if u ∈ vs then (C.row u).eval x s else s u := by
  induction vs generalizing s with
  | nil => simp
  | cons v vs ih =>
    have hv := hr v (by simp)
    have htail : ∀ w ∈ vs, C.rank w = k := fun w hw => hr w (by simp [hw])
    rw [List.foldl_cons, ih _ htail]
    by_cases hu : u ∈ vs
    · have hru := htail u hu
      have he : (C.row u).eval x (C.step x s v) = (C.row u).eval x s := by
        apply Node.eval_congr
        intro w hw
        have h := C.earlier u w hw
        have hne : w ≠ v := by rintro rfl; omega
        simp [step, hne]
      simp [hu, he]
    · by_cases huv : u = v
      · subst u
        simp [hu, step]
      · simp [hu, huv, step]

/-- Run the rank buckets in increasing order. The state is a persistent table of updates. -/
def run (x : Fin m → Bool) : Nat → Fin n → Bool
  | 0 => fun _ => false
  | k + 1 => (C.bucket k).foldl (C.step x) (run x k)

theorem run_succ (x : Fin m → Bool) (k : Nat) (v : Fin n) :
    C.run x (k + 1) v =
      if C.rank v = k then (C.row v).eval x (C.run x k) else C.run x k v := by
  simp [run, C.fold_bucket x k _ _ (fun u hu => (C.mem_bucket k u).mp hu)]

theorem run_equations (x : Fin m → Bool) (k : Nat) (v : Fin n) (hv : C.rank v < k) :
    C.run x k v = (C.row v).eval x (C.run x k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have he : (C.row v).eval x (C.run x (k + 1)) = (C.row v).eval x (C.run x k) := by
      apply Node.eval_congr
      intro u hu
      have ht := C.earlier v u hu
      rw [C.run_succ]
      split
      · omega
      · rfl
    rw [he, C.run_succ]
    split
    · rfl
    · apply ih
      omega

def assignment (x : Fin m → Bool) : Fin n → Bool := C.run x C.rankBound

def outputValue (x : Fin m → Bool) : Bool := C.assignment x C.output

theorem assignment_equations (x : Fin m → Bool) : C.Equations x (C.assignment x) :=
  fun v => C.run_equations x _ v (C.rank_lt v)

theorem equations_unique {x : Fin m → Bool} {s t : Fin n → Bool}
    (hs : C.Equations x s) (ht : C.Equations x t) : s = t := by
  funext v
  induction h : C.rank v using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    rw [hs v, ht v]
    apply Node.eval_congr
    intro u hu
    exact ih (C.rank u) (h ▸ C.earlier v u hu) u rfl

theorem existsUnique_equations (x : Fin m → Bool) : ∃! s, C.Equations x s :=
  ⟨C.assignment x, C.assignment_equations x, fun _ h => C.equations_unique h (C.assignment_equations x)⟩

end Circuit

namespace Circuit

variable (C : Circuit m n)

def order : Nat → List (Fin n)
  | 0 => []
  | k + 1 => order k ++ C.bucket k

@[simp] theorem mem_order (k : Nat) (v : Fin n) : v ∈ C.order k ↔ C.rank v < k := by
  induction k with
  | zero => simp [order]
  | succ k ih =>
    simp only [order, List.mem_append, ih, mem_bucket]
    omega

theorem order_nodup (k : Nat) : (C.order k).Nodup := by
  induction k with
  | zero => simp [order]
  | succ k ih =>
    rw [order, List.nodup_append]
    exact ⟨ih, (List.nodup_finRange n).filter _, by
      intro v hv w hw he
      subst w
      have h₁ := (C.mem_order k v).mp hv
      have h₂ := (C.mem_bucket k v).mp hw
      omega⟩

theorem order_perm : (C.order C.rankBound).Perm (List.finRange n) :=
  List.perm_of_nodup_nodup_toFinset_eq (C.order_nodup _) (List.nodup_finRange n)
    (by ext v; simp [C.rank_lt])

def schedule : List (Fin n × Node (Fin m) (Fin n)) :=
  (C.order C.rankBound).map fun v => (v, C.row v)

def execute (C : Circuit m n) (x : Fin m → Bool) : Fin n → Bool :=
  C.schedule.foldl (fun s (v, row) =>
    let b := row.eval x s
    fun u => if u = v then b else s u)
    (fun _ => false)

theorem fold_order (x : Fin m → Bool) (k : Nat) :
    (C.order k).foldl (C.step x) (fun _ => false) = C.run x k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [order, List.foldl_append, ih, run]

theorem execute_correct (x : Fin m → Bool) : C.execute x = C.assignment x := by
  simp only [execute, schedule, List.foldl_map, assignment]
  exact C.fold_order x C.rankBound

def gateCount : Nat := (List.finRange n).countP fun v => (C.row v).isGate

theorem charged_execution_count :
    C.schedule.countP (fun r => r.2.isGate) = C.gateCount := by
  simp only [schedule, List.countP_map, gateCount]
  exact C.order_perm.countP_eq _

end Circuit

/-- Reindexing a ranked graph preserves all rows and ports. The enumeration is supplied
explicitly so an executable enumeration can be used. -/
def Node.map (f : V → W) : Node I V → Node I W
  | .input i => .input i
  | .constant b => .constant b
  | .and a b => .and (f a) (f b)
  | .or a b => .or (f a) (f b)
  | .not a => .not (f a)

@[simp] theorem Node.operands_map (f : V → W) (row : Node I V) :
    (row.map f).operands = row.operands.map f := by
  cases row <;> rfl

@[simp] theorem Node.eval_map (f : V → W) (row : Node I V) (x : I → Bool) (s : W → Bool) :
    (row.map f).eval x s = row.eval x (s ∘ f) := by
  cases row <;> rfl

def Circuit.reindex (e : V ≃ Fin n) (row : V → Node (Fin m) V)
    (output : V) (rank : V → Nat) (bound : Nat) (hr : ∀ v, rank v < bound)
    (he : ∀ v u, u ∈ (row v).operands → rank u < rank v) : Circuit m n where
  row v := (row (e.symm v)).map e
  output := e output
  rank v := rank (e.symm v)
  rankBound := bound
  rank_lt v := hr (e.symm v)
  earlier v u hu := by
    simp only [Node.operands_map, List.mem_map] at hu
    obtain ⟨w, hw, rfl⟩ := hu
    simpa using he (e.symm v) w hw

end Incidence.BooleanCircuit
