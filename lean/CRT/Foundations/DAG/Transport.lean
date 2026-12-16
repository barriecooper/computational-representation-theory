module

public import CRT.Foundations.DAG.Multigraph

/-! # Ordered substitutions, invertible renamings and deterministic semantics -/

@[expose] public section

namespace Incidence.RootedPorts

variable {V W X L A : Type*} {P : RootedPorts V} {Q : RootedPorts W} {R : RootedPorts X}

/-- Output and port positions are fixed. Vertices may be identified. -/
structure Substitution (P : RootedPorts V) (Q : RootedPorts W) where
  vertex : V → W
  arity : ∀ v, P.arity v = Q.arity (vertex v)
  operand : ∀ v i, Q.operand (vertex v) (Fin.cast (arity v) i) = vertex (P.operand v i)
  count : P.outputCount = Q.outputCount
  output : ∀ j, Q.output (Fin.cast count j) = vertex (P.output j)

namespace Substitution

def id (P : RootedPorts V) : Substitution P P :=
  ⟨fun v => v, fun _ => rfl, fun _ _ => rfl, rfl, fun _ => rfl⟩

def comp (g : Substitution Q R) (f : Substitution P Q) : Substitution P R where
  vertex := g.vertex ∘ f.vertex
  arity v := (f.arity v).trans (g.arity _)
  operand v i := (g.operand _ _).trans (congrArg g.vertex (f.operand v i))
  count := f.count.trans g.count
  output j := (g.output _).trans (congrArg g.vertex (f.output j))

def graphMap (f : Substitution P Q) : P.toOperandPorts.graph.Map Q.toOperandPorts.graph where
  vertex := f.vertex
  edge e := ⟨_, Fin.cast (f.arity e.1) e.2⟩
  source e := f.operand e.1 e.2
  target _ := rfl

theorem graphMap_comp (g : Substitution Q R) (f : Substitution P Q) :
    (g.comp f).graphMap = g.graphMap.comp f.graphMap := rfl

/-- Track the endpoint equality explicitly so that the inverse does not have
to compare dependent casts along an entire path. -/
def send (f : Substitution P Q) {v : V} (p : P.Path v) {w : W}
    (h : f.vertex v = w) : Q.Path w :=
  match p with
  | .root j => .root ⟨Fin.cast f.count j.val,
      (f.output _).trans ((congrArg f.vertex j.property).trans h)⟩
  | .step q i => .step (send f q rfl) ⟨Fin.cast (f.arity _) i.val,
      (f.operand _ _).trans ((congrArg f.vertex i.property).trans h)⟩

private theorem send_step (g : Substitution Q P) {u v : W} (p : Q.Path u)
    (i : {i // Q.operand u i = v}) {a b : V} (ha : g.vertex u = a) (hb : g.vertex v = b)
    (j : {j // P.operand a j = b}) (e : i.val.val = j.val.val) :
    g.send (.step p i) hb = .step (g.send p ha) j := by
  subst a b
  rw [send]
  exact congrArg (Path.step _) (Subtype.ext (Fin.ext e))

theorem send_back (f : Substitution P Q) (g : Substitution Q P)
    (left : Function.LeftInverse g.vertex f.vertex) {v : V} (p : P.Path v)
    {w : W} (h : f.vertex v = w) :
    g.send (f.send p h) ((congrArg g.vertex h.symm).trans (left v)) = p := by
  induction p generalizing w with
  | root j => subst w; rfl
  | @step u v p i ih =>
    subst w
    rw [send, send_step g _ _ (left u) _ i rfl, ih]

end Substitution

/-- A two-sided inverse on vertices suffices since each finite port is
already preserved position by position. -/
structure Renaming (P : RootedPorts V) (Q : RootedPorts W) where
  forward : Substitution P Q
  backward : Substitution Q P
  left : Function.LeftInverse backward.vertex forward.vertex
  right : Function.RightInverse backward.vertex forward.vertex

namespace Renaming

def vertices (e : Renaming P Q) : V ≃ W :=
  ⟨e.forward.vertex,e.backward.vertex,e.left,e.right⟩

def trans (e : Renaming P Q) (d : Renaming Q R) : Renaming P R :=
  ⟨d.forward.comp e.forward, e.backward.comp d.backward,
   fun v => (congrArg e.backward.vertex (d.left _)).trans (e.left v),
   fun v => (congrArg d.forward.vertex (e.right _)).trans (d.right v)⟩

def paths (e : Renaming P Q) (v : V) : P.Path v ≃ Q.Path (e.forward.vertex v) where
  toFun p := e.forward.send p rfl
  invFun p := e.backward.send p (e.left v)
  left_inv p := e.forward.send_back e.backward e.left p rfl
  right_inv p := e.backward.send_back e.forward e.right p (e.left v)

theorem reachable (e : Renaming P Q) (v : V) :
    P.Reachable v ↔ Q.Reachable (e.forward.vertex v) := (e.paths v).nonempty_congr

theorem finite_paths (e : Renaming P Q) (v : V) [Finite (P.Path v)] :
    Finite (Q.Path (e.forward.vertex v)) := Finite.of_equiv _ (e.paths v)

end Renaming

/-- Labels are decoration of a fixed rooted shape. The interpretation receives
the arity explicitly, including zero for constants and nullary operations. -/
structure Decorated (P : RootedPorts V) (L : Type*) where
  label : V → L

namespace Decorated

variable {D : Decorated P L} {E : Decorated Q L} {T : Decorated R L}

/-- A semantic substitution keeps the local operation at every vertex. -/
structure Map (D : Decorated P L) (E : Decorated Q L) extends Substitution P Q where
  label : ∀ v, E.label (vertex v) = D.label v

def Map.comp (g : Map E T) (f : Map D E) : Map D T where
  toSubstitution := g.toSubstitution.comp f.toSubstitution
  label v := (g.label _).trans (f.label v)

variable (op : L → (n : Nat) → (Fin n → A) → A)

/-- Simultaneous equations make sense whether or not a schedule exists. -/
def Solves (D : Decorated P L) (x : V → A) :=
  ∀ v, x v = op (D.label v) (P.arity v) (fun i => x (P.operand v i))

theorem Map.pull (f : Map D E) {x : W → A} (h : E.Solves op x) :
    D.Solves op (x ∘ f.vertex) := by
  intro v
  change x (f.vertex v) = _
  rw [h, f.label]
  have castArgs {m n : Nat} (a : Fin m → A) (b : Fin n → A) (e : m = n)
      (k : ∀ i, b (Fin.cast e i) = a i) : op (D.label v) n b = op (D.label v) m a := by
    subst n
    rw [show b = a from funext k]
  exact castArgs _ _ (f.arity v) (fun i => congrArg x (f.operand v i))

/-- Recursion uses only a proof of well-foundedness. -/
def evaluate (D : Decorated P L) (wf : WellFounded P.toOperandPorts.Depends) : V → A :=
  wf.fix fun v rec => op (D.label v) (P.arity v) (fun i => rec _ ⟨i,rfl⟩)

theorem evaluate_solves (D : Decorated P L) (wf : WellFounded P.toOperandPorts.Depends) :
    D.Solves op (D.evaluate op wf) := by
  intro v
  unfold evaluate
  rw [WellFounded.fix_eq]

theorem unique (wf : WellFounded P.toOperandPorts.Depends) {x y : V → A}
    (a : D.Solves op x) (b : D.Solves op y) : x = y := by
  funext v
  induction v using wf.induction with
  | h v ih =>
    rw [a, b]
    exact congrArg _ (funext fun i => ih _ ⟨i,rfl⟩)

theorem Map.evaluation (f : Map D E) (p : WellFounded P.toOperandPorts.Depends)
    (q : WellFounded Q.toOperandPorts.Depends) :
    E.evaluate op q ∘ f.vertex = D.evaluate op p :=
  unique op p (f.pull op (E.evaluate_solves op q)) (D.evaluate_solves op p)

/-- Compare output occurrences position by position, even when selections repeat. -/
theorem Map.readout (f : Map D E) (p : WellFounded P.toOperandPorts.Depends)
    (q : WellFounded Q.toOperandPorts.Depends) (j : Fin P.outputCount) :
    E.evaluate op q (Q.output (Fin.cast f.count j)) = D.evaluate op p (P.output j) := by
  rw [f.output]
  exact congrFun (f.evaluation op p q) _

/-- Renaming transports even cyclic solutions without assuming uniqueness. -/
def solutions (e : Renaming P Q) (labels : ∀ v, E.label (e.forward.vertex v) = D.label v) :
    {x // E.Solves op x} ≃ {x // D.Solves op x} where
  toFun x := ⟨_, Map.pull op ⟨e.forward,labels⟩ x.property⟩
  invFun x := ⟨_, Map.pull op (D := E) (E := D) ⟨e.backward, fun w =>
    (labels _).symm.trans (congrArg E.label (e.right w))⟩ x.property⟩
  left_inv x := Subtype.ext (funext fun w => congrArg x.val (e.right w))
  right_inv x := Subtype.ext (funext fun v => congrArg x.val (e.left v))

end Decorated
end Incidence.RootedPorts

namespace Incidence.OperandDAG

variable {V W I S L A : Type*} [Fintype V] [Fintype W]
  (D : OperandDAG V I S L) (E : OperandDAG W I S L)

def decorated : D.ports.Decorated (OperandNode I S L) := ⟨D.node⟩

theorem evaluate_withRanking (r : D.ports.toOperandPorts.Ranking)
    (op : OperandNode I S L → (n : Nat) → (Fin n → A) → A) :
    (D.withRanking r).decorated.evaluate op r.wf = D.decorated.evaluate op D.ranking.wf := rfl

def renamedPaths (e : RootedPorts.Renaming D.ports E.ports) (v : V) :
    D.Path v ≃ E.Path (e.forward.vertex v) :=
  (D.intrinsicPath v).trans ((e.paths v).trans (E.intrinsicPath _).symm)

theorem renamedMultiplicity (e : RootedPorts.Renaming D.ports E.ports) (v : V) :
    D.multiplicity v = E.multiplicity (e.forward.vertex v) :=
  Nat.card_congr (D.renamedPaths E e v)

/-- Transport the actual gate subtypes and their path fibres across vertex types. -/
theorem renamedCounts (e : RootedPorts.Renaming D.ports E.ports)
    (mask : ∀ v, D.gateMask v = E.gateMask (e.forward.vertex v)) :
    D.storedGateCount = E.storedGateCount ∧ D.reachableGateCount = E.reachableGateCount ∧
    D.unfoldedGateCount = E.unfoldedGateCount := by
  let gate : D.Gate ≃ E.Gate := e.vertices.subtypeEquiv (fun v => iff_of_eq
    (congrArg (· = true) (mask v)))
  refine ⟨Nat.card_congr gate, Nat.card_congr (e.vertices.subtypeEquiv ?_),
    Nat.card_congr (Equiv.sigmaCongr gate fun g => D.renamedPaths E e g.val)⟩
  intro v
  exact and_congr (iff_of_eq (congrArg (· = true) (mask v)))
    (D.renamedPaths E e v).nonempty_congr

end Incidence.OperandDAG
