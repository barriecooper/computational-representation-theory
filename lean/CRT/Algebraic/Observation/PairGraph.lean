module

public import CRT.Algebraic.Observation.PairCompletion

/-!
# The price of jointly observing coordinate pairs

For the identity polar data, cliques force rank and colors supply rank.
At one product the two-color condition is necessary on every graph.
-/

@[expose] public section
noncomputable section
namespace Incidence.Radial
open MvPolynomial ProductWitnessTangent
variable {n k c : ℕ} {E : Fin n → Fin n → Prop}

/-- Axes and edge sums receive the values of half the sum of squares. -/
def Fits (E : Fin n → Fin n → Prop) (k : ℕ) :=
  Scalar (direction E) (values E 1) k

/-- Clique obstruction for arbitrary programs. -/
theorem clique (h : Fits E k) (s : Fin c → Fin n) (inj : Function.Injective s)
    (edges : ∀ i j, i ≠ j → E (s i) (s j)) : c ≤ 2*k := by
  obtain ⟨M,_,d,e,r⟩ := (completion E 1).mp h
  have sub : M.submatrix s s = 1 := by
    ext i j
    by_cases a : i = j
    · subst j; simp [d]
    · simp [e _ _ (edges i j a),a,inj.ne a]
  have b := (M.rank_submatrix_le s s).trans r
  rwa [sub,Matrix.rank_one,Fintype.card_fin] at b

/-- A complex orthogonal representation buys two dimensions per product.
Use the symmetric bilinear pairing, without complex conjugation. -/
theorem code (B : Matrix (Fin n) (Fin c) ℂ)
    (unit : ∀ i, (B * B.transpose) i i = 1)
    (cross : ∀ i j, E i j → i ≠ j → (B * B.transpose) i j = 0)
    (size : c ≤ 2*k) : Fits E k := by
  apply (completion E 1).mpr
  refine ⟨B*B.transpose,Matrix.isSymm_mul_transpose_self B,
    fun i => by simp [unit],?_,?_⟩
  · intro i j a
    by_cases e : i = j
    · subst j; simp [unit]
    · rw [cross i j a e,Matrix.one_apply_ne e]
  · exact (Matrix.rank_mul_le_left _ _).trans (B.rank_le_card_width.trans (by simpa))

/-- The color incidence matrix supplies a symmetric completion. -/
theorem coloring (f : Fin n → Fin c) (proper : ∀ i j, E i j → f i ≠ f j)
    (size : c ≤ 2*k) : Fits E k := by
  let B : Matrix (Fin n) (Fin c) ℂ := fun i j => if f i = j then 1 else 0
  have entry (i j) : (B * B.transpose) i j = if f i = f j then 1 else 0 := by
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    simp [B,eq_comm]
  apply code B (fun i => by simp [entry]) _ size
  intro i j a _
  simp [entry,proper i j a]

/-- A matching clique and coloring settle every budget. -/
theorem sandwich (s : Fin c → Fin n) (inj : Function.Injective s)
    (edges : ∀ i j, i ≠ j → E (s i) (s j))
    (f : Fin n → Fin c) (proper : ∀ i j, E i j → f i ≠ f j) :
    Fits E k ↔ c ≤ 2*k :=
  ⟨fun h => clique h s inj edges,coloring f proper⟩

private def side (z : ℂ) : Fin 2 :=
  if 0 < z.re ∨ (z.re = 0 ∧ 0 < z.im) then 1 else 0

private theorem antipodal {x : ℂ} (hx : x ≠ 0) : side x ≠ side (-x) := by
  have h : x.re ≠ 0 ∨ x.im ≠ 0 := by
    by_contra! a
    exact hx (Complex.ext a.1 a.2)
  simp only [side,Complex.neg_re,Complex.neg_im]
  split <;> split <;> first | decide | grind

/-- A rank-two completion forces a two-coloring by the ratios of the
two linear factors. Thus the graph test detects long odd cycles too. -/
theorem twoColors (loopless : ∀ i, ¬E i i) :
    Fits E 1 ↔ ∃ f : Fin n → Fin 2, ∀ i j, E i j → f i ≠ f j := by
  refine ⟨?_,fun ⟨f,h⟩ => coloring f h le_rfl⟩
  intro h
  obtain ⟨M,sy,d,e,r⟩ := (completion E 1).mp h
  let p := matrixQuadratic M
  have hp : p.IsHomogeneous 2 := matrixHom M
  obtain ⟨a,b,ha,hb,ab⟩ := (homogeneous_quadratic_factor_iff_rank hp).mpr (by
    rw [quadraticPolarization,homogeneousComponent_eq_self hp,polar_matrix M sy]
    exact r)
  let A := fun i => eval (Pi.single i 1) a
  let B := fun i => eval (Pi.single i 1) b
  have entry (i j) : M i j = A i * B j + B i * A j := by
    have pm : polarization (a*b) = M := ab ▸ polar_matrix M sy
    exact (congrArg (fun N => N i j) pm.symm).trans (polarization_mul_linear ha hb i j)
  have nz (i) : A i ≠ 0 ∧ B i ≠ 0 := by
    have a := d i
    rw [entry,Matrix.one_apply_eq] at a
    constructor <;> intro z <;> simp [z] at a
  refine ⟨fun i => side (A i / B i),?_⟩
  intro i j hij
  by_cases a : i = j
  · subst j
    exact False.elim (loopless i hij)
  have q := e i j hij
  rw [entry,Matrix.one_apply_ne a] at q
  have t : A j / B j = -(A i / B i) := by
    field_simp [(nz i).2,(nz j).2]
    linear_combination q
  change side (A i / B i) ≠ side (A j / B j)
  rw [t]
  exact antipodal (div_ne_zero (nz i).1 (nz i).2)

end Incidence.Radial
