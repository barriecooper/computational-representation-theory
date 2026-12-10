module

public import CRT.Representations.Feedback.TimeExpansion
public import CRT.Foundations.DAG.InterfacePaths

@[expose] public section

namespace Incidence.TimeExpansion

variable {S : Signature} (B : Slice S)

/-- A signal vertex includes its type. Inputs from the preceding bank have
phase zero, local wires have phase one, and writes to the next bank have
phase two. The edge relation is supplied by the gate's direction convention. -/
def Slice.phase : (Σ s, B.openPresentation.Vertex s) → Nat
  | ⟨_, .inl _⟩ => 1
  | ⟨_, .inr (false, _)⟩ => 0
  | ⟨_, .inr (true, _)⟩ => 2

def Slice.signalAtTime {n : Nat} (k : Fin n) (v : Σ s, B.openPresentation.Vertex s) :
    Σ s, (B.expand n).Vertex s :=
  ⟨v.1, B.atTime k v.2⟩

def Slice.signalTime {n : Nat} : (Σ s, (B.expand n).Vertex s) → Nat
  | ⟨_, .inl (k, _)⟩ => 2 * k.val + 1
  | ⟨_, .inr (k, _)⟩ => 2 * k.val

def Slice.expandedSignal (n : Nat)
    (edge : (Σ s, B.openPresentation.Vertex s) → (Σ s, B.openPresentation.Vertex s) → Prop)
    (a b : Σ s, (B.expand n).Vertex s) : Prop :=
  ∃ k : Fin n, ∃ x y, B.signalAtTime k x = a ∧ B.signalAtTime k y = b ∧ edge x y

theorem Slice.signalTime_atTime {n : Nat} (k : Fin n) (v : Σ s, B.openPresentation.Vertex s) :
    B.signalTime (B.signalAtTime k v) = 2 * k.val + B.phase v := by
  obtain ⟨s, v | ⟨side, v⟩⟩ := v
  · rfl
  · cases side
    · exact Nat.add_zero _ |>.symm
    · change 2 * (k.val + 1) = 2 * k.val + 2
      omega

/-- Edges may go from a previous bank or locally within the tick, and may
write the next bank. This convention excludes bank-to-same-bank edges.
A checked local rank suffices for the only equal-time edges. -/
theorem Slice.expandedSignal_acyclic (n : Nat)
    (edge : (Σ s, B.openPresentation.Vertex s) → (Σ s, B.openPresentation.Vertex s) → Prop)
    (localRank : ∀ s, B.Local s → Nat)
    (orientation : ∀ {x y}, edge x y → B.phase x < B.phase y ∨
      ∃ (s t : S.VSort) (v : B.Local s) (w : B.Local t),
        x = ⟨s, .inl v⟩ ∧ y = ⟨t, .inl w⟩ ∧ localRank s v < localRank t w) :
    InterfacePaths.Acyclic (B.expandedSignal n edge) := by
  let rank : (Σ s, (B.expand n).Vertex s) → Nat
    | ⟨s, .inl (_, v)⟩ => localRank s v
    | ⟨_, .inr _⟩ => 0
  apply InterfacePaths.acyclic_of_time_rank _ B.signalTime rank
  rintro _ _ ⟨k, x, y, rfl, rfl, h⟩
  rcases orientation h with forward | ⟨s, t, v, w, rfl, rfl, ordered⟩
  · rw [B.signalTime_atTime, B.signalTime_atTime]
    exact Or.inl (Nat.add_lt_add_left forward _)
  · exact Or.inr ⟨rfl, ordered⟩

end Incidence.TimeExpansion
