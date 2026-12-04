module

public import Incidence.NativePost.PostEval

@[expose] public section

namespace NativePost.Net

open Incidence.BooleanCircuit

/-- Move the right suffix beyond the left extension, fixing the shared prefix. -/
def joinIndex (base left i : Nat) : Nat :=
  if i < base then i else left + (i - base)

theorem joinIndex_lt_of_lt {base left i j : Nat} (h : base ≤ left) (hij : i < j) :
    joinIndex base left i < joinIndex base left j := by
  unfold joinIndex
  split <;> split <;> omega

def joinRows (B L R : Net m) (_hr : B.Prefix R) : Array (Node (Fin m) Nat) :=
  L.rows ++ Array.ofFn (fun i : Fin (R.rows.size - B.rows.size) =>
    R.rows[B.rows.size + i.val]'(by have := i.isLt; omega)
      |>.map (joinIndex B.rows.size L.rows.size))

@[simp] theorem joinRows_size (B L R : Net m) (hr : B.Prefix R) :
    (joinRows B L R hr).size = L.rows.size + (R.rows.size - B.rows.size) := by
  simp [joinRows]

theorem joinRows_left (B L R : Net m) (hr : B.Prefix R) (i : Nat) (hi : i < L.rows.size) :
    (joinRows B L R hr)[i]'(by simp; omega) = L.rows[i] := by
  simp [joinRows, hi]

theorem joinRows_suffix (B L R : Net m) (hr : B.Prefix R) (i : Nat)
    (hb : B.rows.size ≤ i) (hi : i < R.rows.size) :
    (joinRows B L R hr)[L.rows.size + (i - B.rows.size)]'(by simp; omega) =
      R.rows[i].map (joinIndex B.rows.size L.rows.size) := by
  simp only [joinRows, Array.getElem_append, show ¬ L.rows.size + (i - B.rows.size) <
    L.rows.size by omega, dite_false, Array.getElem_ofFn]
  congr 2
  omega

/-- Materialize the left rows followed by the remapped right suffix. -/
def join (B L R : Net m) (hl : B.Prefix L) (hr : B.Prefix R) : Net m where
  rows := joinRows B L R hr
  positive := by simp; have := L.positive; omega
  earlier := by
    intro i j hj
    change j ∈ (joinRows B L R hr)[i.val].operands at hj
    have hi := i.isLt
    simp only [joinRows_size] at hi
    by_cases h : i.val < L.rows.size
    · rw [joinRows_left B L R hr i h] at hj
      exact L.earlier ⟨i, h⟩ j hj
    · let k := B.rows.size + (i.val - L.rows.size)
      have hb : B.rows.size ≤ k := by dsimp [k]; omega
      have hk : k < R.rows.size := by dsimp [k]; omega
      have he : L.rows.size + (k - B.rows.size) = i.val := by dsimp [k]; omega
      have eq := joinRows_suffix B L R hr k hb hk
      simp only [he] at eq
      rw [eq, map_operands] at hj
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj
      have ht := joinIndex_lt_of_lt hl.size_le (R.earlier ⟨k, hk⟩ a ha)
      simpa only [joinIndex, show ¬ k < B.rows.size by omega, ite_false, he] using ht

@[simp] theorem join_size (B L R : Net m) (hl : B.Prefix L) (hr : B.Prefix R) :
    (join B L R hl hr).rows.size = L.rows.size + (R.rows.size - B.rows.size) :=
  joinRows_size B L R hr

theorem join_left_prefix (B L R : Net m) (hl : B.Prefix L) (hr : B.Prefix R) :
    L.Prefix (join B L R hl hr) :=
  ⟨by simp, fun i hi => joinRows_left B L R hr i hi⟩

theorem join_right_row (B L R : Net m) (hl : B.Prefix L) (hr : B.Prefix R)
    (i : Nat) (hi : i < R.rows.size) :
    (join B L R hl hr).rows[joinIndex B.rows.size L.rows.size i]'(by
      simp only [join_size, joinIndex]
      have := hl.size_le
      split <;> omega) = R.rows[i].map (joinIndex B.rows.size L.rows.size) := by
  by_cases hb : i < B.rows.size
  · simp only [joinIndex, hb, ite_true]
    rw [show (join B L R hl hr).rows[i]'(by simp; have := hl.size_le; omega) = B.rows[i] from
      (prefix_trans hl (join_left_prefix B L R hl hr)).row_eq i hb, hr.row_eq i hb]
    cases eq : B.rows[i] <;> simp_all [Node.map]
    all_goals
      have earlier a (ha : a ∈ B.rows[i].operands) := B.earlier ⟨i, hb⟩ a ha
      simp_all [joinIndex, Node.operands]
      omega
  · simpa only [join, joinIndex, hb, ite_false] using
      joinRows_suffix B L R hr i (by omega) hi

theorem eq_of_rows_eq {P Q : Net m} (h : P.rows = Q.rows) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

theorem join_empty_right (B L : Net m) (hl : B.Prefix L) :
    join B L B hl B.prefix_refl = L := by
  apply eq_of_rows_eq
  simp [join, joinRows]

theorem join_empty_left (B R : Net m) (hr : B.Prefix R) :
    join B B R B.prefix_refl hr = R := by
  apply eq_of_rows_eq
  apply Array.ext
  · have := hr.size_le
    simp only [join_size]
    omega
  · intro i hi hj
    have same : ∀ j, joinIndex B.rows.size B.rows.size j = j := by
      intro j
      unfold joinIndex
      split <;> omega
    have h := join_right_row B B R B.prefix_refl hr i hj
    have hid (r : Node (Fin m) Nat) : r.map (joinIndex B.rows.size B.rows.size) = r := by
      cases r <;> simp [Node.map, same]
    simpa only [same, hid] using h

/-- An injective row renaming preserving input labels and every ordered operand. -/
structure RowEmbedding (P Q : Net m) where
  index : Fin P.rows.size ↪ Fin Q.rows.size
  row (i : Fin P.rows.size) : Q.boundedRow (index i) = (P.boundedRow i).map index

def RowEmbedding.comp {P Q S : Net m} (g : RowEmbedding Q S) (f : RowEmbedding P Q) :
    RowEmbedding P S where
  index := f.index.trans g.index
  row i := by
    change S.boundedRow (g.index (f.index i)) = (P.boundedRow i).map _
    rw [g.row, f.row]
    cases P.boundedRow i <;> rfl

theorem boundedRow_eq_of_raw {P Q : Net m} {i : Fin P.rows.size}
    (f : Nat → Nat) (g : Fin P.rows.size → Fin Q.rows.size)
    (hv : ∀ j, (g j).val = f j.val)
    (h : Q.rows[(g i).val] = P.rows[i.val].map f) :
    Q.boundedRow (g i) = (P.boundedRow i).map g := by
  have eq : (Q.boundedRow (g i)).map Fin.val = ((P.boundedRow i).map g).map Fin.val := by
    rw [Q.boundedRow_raw]
    change Q.rows[(g i).val] = _
    rw [h]
    change P.rows[i].map f = _
    rw [← P.boundedRow_raw]
    cases P.boundedRow i <;> simp [Node.map, hv]
  generalize Q.boundedRow (g i) = p at eq ⊢
  generalize (P.boundedRow i).map g = q at eq ⊢
  cases p <;> cases q <;> simp_all [Node.map, Fin.ext_iff]

def Prefix.embedding {P Q : Net m} (h : P.Prefix Q) : RowEmbedding P Q where
  index := ⟨Fin.castLE h.size_le, fun _ _ he => Fin.ext (congrArg (fun j : Fin Q.rows.size => j.val) he)⟩
  row i := boundedRow_eq_of_raw id (Fin.castLE h.size_le) (fun _ => rfl)
    (by change Q.rows[i.val]'(i.isLt.trans_le h.size_le) = _
        simpa only [show ∀ r : Node (Fin m) Nat, r.map id = r from fun r => by cases r <;> rfl]
        using h.row_eq i i.isLt)

def joinLeft (B L R : Net m) (hl : B.Prefix L) (hr : B.Prefix R) :
    RowEmbedding L (join B L R hl hr) :=
  (join_left_prefix B L R hl hr).embedding

def joinRightIndex (B L R : Net m) (hl : B.Prefix L) (hr : B.Prefix R)
    (i : Fin R.rows.size) : Fin (join B L R hl hr).rows.size :=
  ⟨joinIndex B.rows.size L.rows.size i, by
    have := i.isLt
    have := hl.size_le
    simp only [join_size, joinIndex]
    split <;> omega⟩

def joinRight (B L R : Net m) (hl : B.Prefix L) (hr : B.Prefix R) :
    RowEmbedding R (join B L R hl hr) where
  index := ⟨joinRightIndex B L R hl hr,
    (show StrictMono (joinRightIndex B L R hl hr) from
      fun _ _ h => joinIndex_lt_of_lt hl.size_le h).injective⟩
  row i := boundedRow_eq_of_raw _ _ (fun _ => rfl) (join_right_row B L R hl hr i i.isLt)

theorem join_meet (B L R : Net m) (hl : B.Prefix L) (hr : B.Prefix R)
    (i : Fin L.rows.size) (j : Fin R.rows.size) :
    (joinLeft B L R hl hr).index i = (joinRight B L R hl hr).index j ↔
      i.val = j.val ∧ j.val < B.rows.size := by
  rw [Fin.ext_iff]
  change i.val = joinIndex B.rows.size L.rows.size j ↔ _
  have := i.isLt
  unfold joinIndex
  split <;> omega

theorem join_cover (B L R : Net m) (hl : B.Prefix L) (hr : B.Prefix R)
    (v : Fin (join B L R hl hr).rows.size) :
    (∃ i, (joinLeft B L R hl hr).index i = v) ∨
      ∃ j, (joinRight B L R hl hr).index j = v := by
  have hv := v.isLt
  simp only [join_size] at hv
  by_cases h : v.val < L.rows.size
  · exact Or.inl ⟨⟨v, h⟩, Fin.ext rfl⟩
  · right
    let j := B.rows.size + (v.val - L.rows.size)
    refine ⟨⟨j, by dsimp [j]; omega⟩, Fin.ext ?_⟩
    change joinIndex B.rows.size L.rows.size j = v.val
    unfold joinIndex
    dsimp [j]
    split <;> omega

/-- Keep both output families, so repeated output references are preserved. -/
def Block.join {B : Net m} (A : B.Block k) (D : B.Block l) : B.Block (k + l) where
  net := Net.join B A.net D.net A.extension D.extension
  extension := prefix_trans A.extension (join_left_prefix _ _ _ _ _)
  output := Fin.addCases
    (fun i => (joinLeft B A.net D.net A.extension D.extension).index (A.output i))
    (fun j => (joinRight B A.net D.net A.extension D.extension).index (D.output j))

theorem RowEmbedding.eval {P Q : Net m} (e : RowEmbedding P Q) (x : Fin m → Bool)
    (i : Fin P.rows.size) : Q.assignment x (e.index i) = P.assignment x i := by
  let Cp := P.circuit ⟨0, P.positive⟩
  let Cq := Q.circuit ⟨0, Q.positive⟩
  have hp : Cp.Equations x (fun j => Cq.assignment x (e.index j)) := by
    intro j
    have h := Cq.assignment_equations x (e.index j)
    change _ = (Q.boundedRow (e.index j)).eval x _ at h
    rw [e.row] at h
    change _ = (P.boundedRow j).eval x _
    cases he : P.boundedRow j <;> simpa only [he, Node.map, Node.eval] using h
  have hq := Cp.equations_unique hp (Cp.assignment_equations x)
  rw [Q.assignment_correct, P.assignment_correct]
  change Q.eval x (e.index i).val = P.eval x i.val
  simp only [Net.eval, (e.index i).isLt, i.isLt, dite_true]
  exact congrFun hq i

theorem Block.join_assignment_left {B : Net m} (A : B.Block k) (D : B.Block l)
    (x : Fin m → Bool) (i : Fin k) :
    (A.join D).net.assignment x ((A.join D).output (Fin.castAdd l i)) =
      A.net.assignment x (A.output i) := by
  simp only [Block.join, Fin.addCases_left]
  exact (joinLeft B A.net D.net A.extension D.extension).eval x (A.output i)

theorem Block.join_assignment_right {B : Net m} (A : B.Block k) (D : B.Block l)
    (x : Fin m → Bool) (i : Fin l) :
    (A.join D).net.assignment x ((A.join D).output (Fin.natAdd k i)) =
      D.net.assignment x (D.output i) := by
  simp only [Block.join, Fin.addCases_right]
  exact (joinRight B A.net D.net A.extension D.extension).eval x (D.output i)

#print axioms join_meet
#print axioms Block.join_assignment_left
#print axioms Block.join_assignment_right

end NativePost.Net
