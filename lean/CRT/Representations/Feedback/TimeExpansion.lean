module

public import CRT.Foundations.Presentations.Cost

/-!
# Static path space of a finite slice

For n ticks, store n local frames and n+1 state banks. The two state ports
at tick k read positions k and k+1. Use `Slice.assignmentEquiv` to pass
between this sequence interpretation and copied syntax. At zero ticks the
only data are a bank, which can still carry a storage charge.
-/

@[expose] public section

namespace Incidence.TimeExpansion

universe u v w

/-- A template with separate local wires and two copies of each state wire.
A false side is the previous state and a true side is the next state.
No quotient of the local wires or occurrences is imposed across slices. -/
structure Slice (S : Signature.{u}) where
  Local : S.VSort → Type v
  StateWire : S.VSort → Type v
  Occurrence : S.Label → Type v
  port : (r : S.Label) → (i : Fin (S.arity r)) → Occurrence r →
    Local (S.sort r i) ⊕ (Bool × StateWire (S.sort r i))
  finiteLocal : ∀ s, Finite (Local s)
  finiteState : ∀ s, Finite (StateWire s)
  finiteOccurrence : ∀ r, Finite (Occurrence r)

variable {S : Signature.{u}} (B : Slice.{u,v} S)

/-- Expose both state boundaries of one tick as separate vertices. -/
def Slice.openPresentation : Presentation.{u,v} S where
  Vertex s := B.Local s ⊕ (Bool × B.StateWire s)
  Occurrence := B.Occurrence
  port := B.port
  finiteVertex s := by
    let := B.finiteLocal s
    let := B.finiteState s
    infer_instance
  finiteOccurrence := B.finiteOccurrence

/-- Place local wires at the tick and shift next-state wires forward by one. -/
def Slice.atTime {n : Nat} {s : S.VSort} (k : Fin n) :
    B.Local s ⊕ (Bool × B.StateWire s) →
      (Fin n × B.Local s) ⊕ (Fin (n + 1) × B.StateWire s)
  | .inl v => .inl (k, v)
  | .inr (false, v) => .inr (k.castSucc, v)
  | .inr (true, v) => .inr (k.succ, v)

/-- The boundary between adjacent copies is represented by a single bank
of wires. There are n+1 banks even when there are zero occurrences. -/
def Slice.expand (n : Nat) : Presentation.{u,v} S where
  Vertex s := (Fin n × B.Local s) ⊕ (Fin (n + 1) × B.StateWire s)
  Occurrence r := Fin n × B.Occurrence r
  port r i e := B.atTime e.1 (B.port r i e.2)
  finiteVertex s := by
    let := B.finiteLocal s
    let := B.finiteState s
    infer_instance
  finiteOccurrence r := by
    let := B.finiteOccurrence r
    infer_instance

/-- Embed a single tick, including its occurrences, into the expansion. -/
def Slice.include {n : Nat} (k : Fin n) :
    Hom B.openPresentation.toDiagram (B.expand n).toDiagram :=
  ⟨fun _ => B.atTime k, fun _ e => (k, e), fun _ _ _ => rfl⟩

/-- A trajectory is the shared state assignment at every boundary together
with an actual assignment in each copy of the open block. -/
structure Slice.Schedule (n : Nat) (M : Model.{u,w} S) where
  state : (s : S.VSort) → Fin (n + 1) → B.StateWire s → M.Vertex s
  frame : Fin n → Assignment B.openPresentation M
  previous : ∀ k s w, (frame k).vertex s (.inr (false, w)) = state s k.castSucc w
  next : ∀ k s w, (frame k).vertex s (.inr (true, w)) = state s k.succ w

/-- A schedule is determined by its state banks and complete frame assignments. -/
@[ext] theorem Slice.Schedule.ext {n : Nat} {M : Model.{u,w} S}
    {p q : B.Schedule n M} (hs : p.state = q.state) (hf : p.frame = q.frame) : p = q := by
  cases p
  cases q
  cases hs
  cases hf
  rfl

/-- Restrict an assignment to its banks and complete frames in time order. -/
def Slice.toSchedule {n : Nat} {M : Model.{u,w} S}
    (p : Assignment (B.expand n) M) : B.Schedule n M where
  state s k w := p.vertex s (.inr (k, w))
  frame k := p.restrict (B.include k)
  previous _ _ _ := rfl
  next _ _ _ := rfl

/-- Read a local wire from its frame or a state wire from its shared bank. -/
def Slice.Schedule.read {n : Nat} {M : Model.{u,w} S} (p : B.Schedule n M)
    (s : S.VSort) : (Fin n × B.Local s) ⊕ (Fin (n + 1) × B.StateWire s) → M.Vertex s
  | .inl (k, wire) => (p.frame k).vertex s (.inl wire)
  | .inr (k, wire) => p.state s k wire

/-- Both adjacent bank reads agree with their corresponding frame ports. -/
theorem Slice.Schedule.read_atTime {n : Nat} {M : Model.{u,w} S}
    (p : B.Schedule n M) (k : Fin n) (s : S.VSort) (v : B.openPresentation.Vertex s) :
    p.read B s (B.atTime k v) = (p.frame k).vertex s v := by
  rcases v with v | ⟨side, v⟩
  · rfl
  · cases side
    · exact (p.previous k s v).symm
    · exact (p.next k s v).symm

/-- Reconstruct an expansion from consistent frames without choosing new tags. -/
def Slice.fromSchedule {n : Nat} {M : Model.{u,w} S} (p : B.Schedule n M) :
    Assignment (B.expand n) M where
  vertex := p.read B
  occurrence r e := (p.frame e.1).occurrence r e.2
  port r i e :=
    (p.read_atTime B e.1 (S.sort r i) (B.port r i e.2)).trans
      ((p.frame e.1).port r i e.2)

/-- The comparison is a bijection of witnesses, including every occurrence
assignment, rather than an equality of possible endpoints. -/
def Slice.assignmentEquiv (n : Nat) (M : Model.{u,w} S) :
    Assignment (B.expand n) M ≃ B.Schedule n M where
  toFun := B.toSchedule
  invFun := B.fromSchedule
  left_inv p := by
    apply Hom.ext_components
    · funext s e
      cases e <;> rfl
    · rfl
  right_inv p := by
    obtain ⟨state, frame, hp, hn⟩ := p
    have he : (B.toSchedule (B.fromSchedule (Slice.Schedule.mk state frame hp hn))).frame = frame := by
      funext k
      apply Hom.ext_components
      · funext s v
        rcases v with v | ⟨side, v⟩
        · rfl
        · cases side
          · exact (hp k s v).symm
          · exact (hn k s v).symm
      · rfl
    exact Slice.Schedule.ext B rfl he

/-- Count local copies per tick and state wires at every boundary. -/
theorem Slice.vertex_count (n : Nat) (s : S.VSort) :
    Nat.card ((B.expand n).Vertex s) =
      n * Nat.card (B.Local s) + (n + 1) * Nat.card (B.StateWire s) := by
  let := B.finiteLocal s
  let := B.finiteState s
  change Nat.card ((Fin n × B.Local s) ⊕ (Fin (n + 1) × B.StateWire s)) = _
  rw [Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin]

/-- Each tick contributes one copy of every gate of this label. -/
theorem Slice.occurrence_count (n : Nat) (r : S.Label) :
    Nat.card ((B.expand n).Occurrence r) = n * Nat.card (B.Occurrence r) := by
  change Nat.card (Fin n × B.Occurrence r) = _
  rw [Nat.card_prod, Nat.card_fin]

/-- Embed earlier local and boundary addresses without shifting time. -/
def Slice.prefixVertex {m n : Nat} (h : m ≤ n) (s : S.VSort) :
    (B.expand m).Vertex s → (B.expand n).Vertex s
  | .inl (k, w) => .inl (Fin.castLE h k, w)
  | .inr (k, w) => .inr (Fin.castLE (Nat.succ_le_succ h) k, w)

/-- Addressing a port before or after extending the horizon gives the same wire. -/
theorem Slice.prefixVertex_atTime {m n : Nat} (h : m ≤ n) (k : Fin m)
    (s : S.VSort) (v : B.openPresentation.Vertex s) :
    B.prefixVertex h s (B.atTime k v) = B.atTime (Fin.castLE h k) v := by
  rcases v with w | ⟨side, w⟩
  · rfl
  · cases side <;> rfl

/-- Include the first m ticks and their m+1 banks in a longer expansion. -/
def Slice.prefix {m n : Nat} (h : m ≤ n) :
    Hom (B.expand m).toDiagram (B.expand n).toDiagram where
  vertex := B.prefixVertex h
  occurrence _ p := (Fin.castLE h p.1, p.2)
  port r i e := B.prefixVertex_atTime h e.1 (S.sort r i) (B.port r i e.2)

/-- An earlier frame embeds identically through the short expansion. -/
theorem Slice.prefix_include {m n : Nat} (h : m ≤ n) (k : Fin m) :
    (B.prefix h).comp (B.include k) = B.include (Fin.castLE h k) := by
  apply Hom.ext_components
  · funext s v
    exact B.prefixVertex_atTime h k s v
  · rfl

/-- Prefix restriction retains every choice in each earlier frame. -/
theorem Slice.prefix_frame {m n : Nat} (h : m ≤ n) {M : Model.{u,w} S} (p : Assignment (B.expand n) M)
    (k : Fin m) :
    (B.toSchedule (p.restrict (B.prefix h))).frame k =
      (B.toSchedule p).frame (Fin.castLE h k) := by
  change (p.restrict (B.prefix h)).restrict (B.include k) = p.restrict (B.include (Fin.castLE h k))
  rw [← Assignment.restrict_comp, B.prefix_include]

/-- Prefix restriction retains the earlier banks, including the last shared state. -/
theorem Slice.prefix_state {m n : Nat} (h : m ≤ n) {M : Model.{u,w} S} (p : Assignment (B.expand n) M)
    (s : S.VSort) (k : Fin (m + 1)) (w : B.StateWire s) :
    (B.toSchedule (p.restrict (B.prefix h))).state s k w =
      (B.toSchedule p).state s (Fin.castLE (Nat.succ_le_succ h) k) w := rfl

/-- Weighted cost of the expanded incidence syntax. The initial bank is present
even at zero ticks. Horizon encodings and semantic model values are outside
the stored presentation charge. -/
theorem Slice.expanded_cost (n : Nat) (weights : Weights S) :
    storedCost weights (B.expand n) =
      letI := S.finiteSort
      letI := S.finiteLabel
      letI := Fintype.ofFinite S.VSort
      letI := Fintype.ofFinite S.Label
      (∑ s, weights.vertex s *
        (n * Nat.card (B.Local s) + (n + 1) * Nat.card (B.StateWire s))) +
      ∑ r, weights.occurrence r * (n * Nat.card (B.Occurrence r)) := by
  unfold storedCost
  simp only [B.vertex_count, B.occurrence_count]

end Incidence.TimeExpansion
