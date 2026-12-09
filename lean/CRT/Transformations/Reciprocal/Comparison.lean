module

public import CRT.Transformations.Reciprocal.Differential

@[expose] public section

namespace Incidence.PresentationContraction

open Matrix

variable {R A B C : Type*} [CommRing R]
variable [Fintype A] [Fintype B] [Fintype C]
variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- A map of evaluated two-term complexes. -/
structure ChainMap (X : Matrix A A R) (Y : Matrix B B R) where
  degreeZero : Matrix B A R
  degreeOne : Matrix B A R
  chain : Y * degreeZero = degreeOne * X

/-- Both directional chain maps and their endpoint homotopies. -/
structure Comparison (X : Matrix A A R) (Y : Matrix B B R) where
  forward : ChainMap X Y
  reverse : ChainMap Y X
  sourceHomotopy : Matrix A A R
  targetHomotopy : Matrix B B R
  sourceZero : reverse.degreeZero * forward.degreeZero + sourceHomotopy * X = 1
  sourceOne : reverse.degreeOne * forward.degreeOne + X * sourceHomotopy = 1
  targetZero : forward.degreeZero * reverse.degreeZero + targetHomotopy * Y = 1
  targetOne : forward.degreeOne * reverse.degreeOne + Y * targetHomotopy = 1

/-- Comparisons through a common base retain the two original contractions
as endpoint homotopies. -/
def Contraction.compare {X : Matrix A A R} {Y : Matrix B B R} {J : Matrix C C R}
    (s : Contraction X J) (t : Contraction Y J) : Comparison X Y where
  forward := ⟨t.i₀ * s.p₀, t.i₁ * s.p₁, by
    rw [← Matrix.mul_assoc, t.i_chain, Matrix.mul_assoc, ← s.p_chain, ← Matrix.mul_assoc]⟩
  reverse := ⟨s.i₀ * t.p₀, s.i₁ * t.p₁, by
    rw [← Matrix.mul_assoc, s.i_chain, Matrix.mul_assoc, ← t.p_chain, ← Matrix.mul_assoc]⟩
  sourceHomotopy := s.h
  targetHomotopy := t.h
  sourceZero := by
    dsimp
    rw [Matrix.mul_assoc s.i₀, ← Matrix.mul_assoc t.p₀, t.split₀, Matrix.one_mul, s.hom₀]
  sourceOne := by
    dsimp
    rw [Matrix.mul_assoc s.i₁, ← Matrix.mul_assoc t.p₁, t.split₁, Matrix.one_mul, s.hom₁]
  targetZero := by
    dsimp
    rw [Matrix.mul_assoc t.i₀, ← Matrix.mul_assoc s.p₀, s.split₀, Matrix.one_mul, t.hom₀]
  targetOne := by
    dsimp
    rw [Matrix.mul_assoc t.i₁, ← Matrix.mul_assoc s.p₁, s.split₁, Matrix.one_mul, t.hom₁]

namespace ChainMap

def identity (X : Matrix A A R) : ChainMap X X := ⟨1, 1, by simp⟩

def thenMap {X : Matrix A A R} {Y : Matrix B B R} {Z : Matrix C C R}
    (f : ChainMap X Y) (g : ChainMap Y Z) : ChainMap X Z :=
  ⟨g.degreeZero * f.degreeZero, g.degreeOne * f.degreeOne, by
    rw [← Matrix.mul_assoc, g.chain, Matrix.mul_assoc, f.chain, ← Matrix.mul_assoc]⟩

def map {S : Type*} [CommRing S] {X : Matrix A A R} {Y : Matrix B B R}
    (f : ChainMap X Y) (φ : R →+* S) : ChainMap (X.map φ) (Y.map φ) :=
  ⟨f.degreeZero.map φ, f.degreeOne.map φ, by
    simpa only [Matrix.map_mul] using congrArg (fun M => M.map φ) f.chain⟩

end ChainMap

namespace Comparison

def identity (X : Matrix A A R) : Comparison X X where
  forward := ChainMap.identity X
  reverse := ChainMap.identity X
  sourceHomotopy := 0
  targetHomotopy := 0
  sourceZero := by simp [ChainMap.identity]
  sourceOne := by simp [ChainMap.identity]
  targetZero := by simp [ChainMap.identity]
  targetOne := by simp [ChainMap.identity]

omit [DecidableEq C] in
theorem pasteZero {X : Matrix A A R} {Y : Matrix B B R} {Z : Matrix C C R}
    (f : ChainMap X Y) (g : ChainMap Y X) (u : ChainMap Y Z) (v : ChainMap Z Y)
    (h : Matrix A A R) (k : Matrix B B R)
    (h₁ : g.degreeZero * f.degreeZero + h * X = 1)
    (h₂ : v.degreeZero * u.degreeZero + k * Y = 1) :
    (g.degreeZero * v.degreeZero) * (u.degreeZero * f.degreeZero) +
        (h + g.degreeZero * k * f.degreeOne) * X = 1 := by
  have hx : g.degreeZero * (v.degreeZero * u.degreeZero + k * Y) * f.degreeZero + h * X = 1 := by
    rw [h₂, Matrix.mul_one, h₁]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc] at hx ⊢
  rw [← f.chain]
  simpa only [add_assoc, add_left_comm, add_comm] using hx

omit [DecidableEq C] in
theorem pasteOne {X : Matrix A A R} {Y : Matrix B B R} {Z : Matrix C C R}
    (f : ChainMap X Y) (g : ChainMap Y X) (u : ChainMap Y Z) (v : ChainMap Z Y)
    (h : Matrix A A R) (k : Matrix B B R)
    (h₁ : g.degreeOne * f.degreeOne + X * h = 1)
    (h₂ : v.degreeOne * u.degreeOne + Y * k = 1) :
    (g.degreeOne * v.degreeOne) * (u.degreeOne * f.degreeOne) +
        X * (h + g.degreeZero * k * f.degreeOne) = 1 := by
  have hx : g.degreeOne * (v.degreeOne * u.degreeOne + Y * k) * f.degreeOne + X * h = 1 := by
    rw [h₂, Matrix.mul_one, h₁]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc] at hx ⊢
  rw [← Matrix.mul_assoc X g.degreeZero, g.chain, Matrix.mul_assoc]
  simpa only [add_assoc, add_left_comm, add_comm] using hx

def trans {X : Matrix A A R} {Y : Matrix B B R} {Z : Matrix C C R}
    (p : Comparison X Y) (q : Comparison Y Z) : Comparison X Z where
  forward := p.forward.thenMap q.forward
  reverse := q.reverse.thenMap p.reverse
  sourceHomotopy := p.sourceHomotopy + p.reverse.degreeZero * q.sourceHomotopy * p.forward.degreeOne
  targetHomotopy := q.targetHomotopy + q.forward.degreeZero * p.targetHomotopy * q.reverse.degreeOne
  sourceZero := pasteZero p.forward p.reverse q.forward q.reverse _ _ p.sourceZero q.sourceZero
  sourceOne := pasteOne p.forward p.reverse q.forward q.reverse _ _ p.sourceOne q.sourceOne
  targetZero := pasteZero q.reverse q.forward p.reverse p.forward _ _ q.targetZero p.targetZero
  targetOne := pasteOne q.reverse q.forward p.reverse p.forward _ _ q.targetOne p.targetOne

theorem ext_data {X : Matrix A A R} {Y : Matrix B B R} {p q : Comparison X Y}
    (f₀ : p.forward.degreeZero = q.forward.degreeZero)
    (f₁ : p.forward.degreeOne = q.forward.degreeOne)
    (g₀ : p.reverse.degreeZero = q.reverse.degreeZero)
    (g₁ : p.reverse.degreeOne = q.reverse.degreeOne)
    (h : p.sourceHomotopy = q.sourceHomotopy) (k : p.targetHomotopy = q.targetHomotopy) : p = q := by
  cases p with
  | mk f g hp kp =>
    cases q with
    | mk f' g' hq kq =>
      cases f
      cases f'
      cases g
      cases g'
      cases f₀; cases f₁; cases g₀; cases g₁; cases h; cases k
      rfl

theorem identity_trans {X : Matrix A A R} {Y : Matrix B B R} (p : Comparison X Y) :
    (identity X).trans p = p := by
  apply ext_data <;> simp [trans, identity, ChainMap.identity, ChainMap.thenMap]

theorem trans_identity {X : Matrix A A R} {Y : Matrix B B R} (p : Comparison X Y) :
    p.trans (identity Y) = p := by
  apply ext_data <;> simp [trans, identity, ChainMap.identity, ChainMap.thenMap]

theorem trans_assoc {D : Type*} [Fintype D] [DecidableEq D]
    {X : Matrix A A R} {Y : Matrix B B R} {Z : Matrix C C R} {W : Matrix D D R}
    (p : Comparison X Y) (q : Comparison Y Z) (r : Comparison Z W) :
    (p.trans q).trans r = p.trans (q.trans r) := by
  apply ext_data <;>
    simp [trans, ChainMap.thenMap, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, add_assoc]

/-- Entrywise base change of both maps and homotopies. -/
def map {S : Type*} [CommRing S] {X : Matrix A A R} {Y : Matrix B B R}
    (p : Comparison X Y) (φ : R →+* S) : Comparison (X.map φ) (Y.map φ) where
  forward := p.forward.map φ
  reverse := p.reverse.map φ
  sourceHomotopy := p.sourceHomotopy.map φ
  targetHomotopy := p.targetHomotopy.map φ
  sourceZero := by
    simpa only [ChainMap.map, Matrix.map_mul, Matrix.map_add φ (map_add φ),
      Matrix.map_one _ (map_zero φ) (map_one φ)] using
      congrArg (fun M => M.map φ) p.sourceZero
  sourceOne := by
    simpa only [ChainMap.map, Matrix.map_mul, Matrix.map_add φ (map_add φ),
      Matrix.map_one _ (map_zero φ) (map_one φ)] using
      congrArg (fun M => M.map φ) p.sourceOne
  targetZero := by
    simpa only [ChainMap.map, Matrix.map_mul, Matrix.map_add φ (map_add φ),
      Matrix.map_one _ (map_zero φ) (map_one φ)] using
      congrArg (fun M => M.map φ) p.targetZero
  targetOne := by
    simpa only [ChainMap.map, Matrix.map_mul, Matrix.map_add φ (map_add φ),
      Matrix.map_one _ (map_zero φ) (map_one φ)] using
      congrArg (fun M => M.map φ) p.targetOne

theorem map_trans {S : Type*} [CommRing S]
    {X : Matrix A A R} {Y : Matrix B B R} {Z : Matrix C C R}
    (p : Comparison X Y) (q : Comparison Y Z) (φ : R →+* S) :
    (p.trans q).map φ = (p.map φ).trans (q.map φ) := by
  apply ext_data <;> simp [map, trans, ChainMap.map, ChainMap.thenMap, Matrix.map_mul,
    Matrix.map_add φ (map_add φ)]

end Comparison

end Incidence.PresentationContraction

namespace Incidence.ReciprocalPartition

open Matrix PresentationContraction

variable {R B E F : Type*} [CommRing R]
variable [Fintype B] [Fintype E] [Fintype F]
variable [DecidableEq B] [DecidableEq E] [DecidableEq F]

/-- The rows of the evaluated graph Jacobian consist of the original
Jacobian and the added block `(-L D, L)`. -/
def graphJacobian (J : Matrix B B R) (D : Matrix E B R) (pivot : E → R) :
    Matrix (B ⊕ E) (B ⊕ E) R :=
  fromBlocks (1 : Matrix B B R) 0 0 (diagonal pivot) *
    fromBlocks J 0 (-D) (1 : Matrix E E R)

theorem graphJacobian_blocks (J : Matrix B B R) (D : Matrix E B R) (pivot : E → R) :
    graphJacobian J D pivot = fromBlocks J 0 (-(diagonal pivot * D)) (diagonal pivot) := by
  simp [graphJacobian, fromBlocks_multiply, Matrix.mul_neg]

theorem graphJacobian_velocity (J : Matrix B B R) (D : Matrix E B R) (pivot : E → R)
    (w : B → R) (z : E → R) :
    graphJacobian J D pivot *ᵥ Sum.elim w z =
      Sum.elim (J *ᵥ w) (fun j => pivot j * (z j - (D *ᵥ w) j)) := by
  rw [graphJacobian_blocks, fromBlocks_mulVec]
  ext (i | i)
  · simp [Function.comp_def]
  · simp [Function.comp_def, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal,
      mul_add, sub_eq_add_neg]
    exact add_comm _ _

def diagonalGraphContraction (J : Matrix B B R) (D : Matrix E B R) (pivot inverse : E → R)
    (h : ∀ i, pivot i * inverse i = 1) : Contraction (graphJacobian J D pivot) J := by
  have hright : diagonal pivot * diagonal inverse = (1 : Matrix E E R) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr
    funext i
    exact h i
  have hleft : diagonal inverse * diagonal pivot = (1 : Matrix E E R) := by
    simp only [diagonal_mul_diagonal, mul_comm (inverse _) (pivot _), h, diagonal_one]
  exact graphContraction J D (diagonal pivot) (diagonal inverse) hleft hright

def compareDiagonalGraphs (J : Matrix B B R) (DS : Matrix E B R) (DG : Matrix F B R)
    (p r : E → R) (q s : F → R) (hp : ∀ i, p i * r i = 1) (hq : ∀ i, q i * s i = 1) :
    Comparison (graphJacobian J DS p) (graphJacobian J DG q) :=
  (diagonalGraphContraction J DS p r hp).compare (diagonalGraphContraction J DG q s hq)

theorem compareDiagonalGraphs_forward_zero (J : Matrix B B R)
    (DS : Matrix E B R) (DG : Matrix F B R)
    (p r : E → R) (q s : F → R) (hp : ∀ i, p i * r i = 1) (hq : ∀ i, q i * s i = 1)
    (z : B ⊕ E → R) :
    (compareDiagonalGraphs J DS DG p r q s hp hq).forward.degreeZero *ᵥ z =
      Sum.elim (z ∘ Sum.inl) (DG *ᵥ (z ∘ Sum.inl)) := by
  simp only [compareDiagonalGraphs, Contraction.compare, ← Matrix.mulVec_mulVec,
    diagonalGraphContraction, graphContraction_p₀_mulVec, graphContraction_i₀_mulVec]

theorem compareDiagonalGraphs_reverse_zero (J : Matrix B B R)
    (DS : Matrix E B R) (DG : Matrix F B R)
    (p r : E → R) (q s : F → R) (hp : ∀ i, p i * r i = 1) (hq : ∀ i, q i * s i = 1)
    (z : B ⊕ F → R) :
    (compareDiagonalGraphs J DS DG p r q s hp hq).reverse.degreeZero *ᵥ z =
      Sum.elim (z ∘ Sum.inl) (DS *ᵥ (z ∘ Sum.inl)) := by
  simp only [compareDiagonalGraphs, Contraction.compare, ← Matrix.mulVec_mulVec,
    diagonalGraphContraction, graphContraction_p₀_mulVec, graphContraction_i₀_mulVec]

theorem compareDiagonalGraphs_degree_one (J : Matrix B B R)
    (DS : Matrix E B R) (DG : Matrix F B R)
    (p r : E → R) (q s : F → R) (hp : ∀ i, p i * r i = 1) (hq : ∀ i, q i * s i = 1)
    (a : B ⊕ E → R) (b : B ⊕ F → R) :
    let c := compareDiagonalGraphs J DS DG p r q s hp hq
    c.forward.degreeOne *ᵥ a = Sum.elim (a ∘ Sum.inl) 0 ∧
    c.reverse.degreeOne *ᵥ b = Sum.elim (b ∘ Sum.inl) 0 := by
  simp only [compareDiagonalGraphs, Contraction.compare, ← Matrix.mulVec_mulVec,
    diagonalGraphContraction, graphContraction_p₁_mulVec, graphContraction_i₁_mulVec, and_self]

theorem compareDiagonalGraphs_homotopies (J : Matrix B B R)
    (DS : Matrix E B R) (DG : Matrix F B R)
    (p r : E → R) (q s : F → R) (hp : ∀ i, p i * r i = 1) (hq : ∀ i, q i * s i = 1) :
    let c := compareDiagonalGraphs J DS DG p r q s hp hq
    c.sourceHomotopy = fromBlocks 0 0 0 (diagonal r) ∧
    c.targetHomotopy = fromBlocks 0 0 0 (diagonal s) := by
  simp only [compareDiagonalGraphs, Contraction.compare, diagonalGraphContraction,
    graphContraction_h, and_self]

end Incidence.ReciprocalPartition
