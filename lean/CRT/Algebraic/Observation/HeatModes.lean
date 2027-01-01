module

public import CRT.Algebraic.Observation.SplitHeat

/-!
# Which half-time state can be discarded?

Take a symmetric mesh on the unit interval with two interior nodes.
`physical` relates the two-coefficient stencil to the physical Euler step.
`transfer` justifies computing only the requested mean after the interface.
-/

@[expose] public section
noncomputable section
namespace Incidence.HeatAtlas

/-- Outer edge length a, middle length 1−2a, equal lumped masses. -/
structure Mesh where
  a : ℝ
  lo : 1/6 ≤ a
  hi : a ≤ 1/4

/-- Even decay rate times 1/64. -/
def Mesh.x (m : Mesh) := 1 / (32 * m.a * (1-m.a))

/-- Odd decay rate times 1/64. -/
def Mesh.y (m : Mesh) := m.x / (1-2*m.a)

/-- Nodal field in terms of its mean and signed half difference. -/
def nodes (u v : ℝ) : ℝ × ℝ := (u+v,u-v)

/-- The requested final observable. -/
def mean (z : ℝ × ℝ) := (z.1+z.2)/2

/-- Per-step amplification for k steps per half horizon. -/
def gain (r : ℝ) (k : ℕ) := 1 - (2 / (k : ℝ)) * r

/-- One simultaneous nodal stencil, with coefficients assembled once. -/
def move (m : Mesh) (k : ℕ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let s := gain m.x k
  let q := gain m.y k
  let d := (s+q)/2
  let c := (s-q)/2
  (d*z.1+c*z.2, c*z.1+d*z.2)

/-- Bounds sufficient for every allowed schedule. -/
theorem rates (m : Mesh) : 0 < m.x ∧ m.x ≤ 1/4 ∧ m.x ≤ m.y ∧ m.y ≤ 2*m.x := by
  have h := m.lo
  have g := m.hi
  have ha : 0 < m.a := by linarith
  have hb : 0 < 1-2*m.a := by linarith
  have hc : 0 < 1-m.a := by linarith
  have px : 0 < m.x := by unfold Mesh.x; positivity
  refine ⟨px, ?_, ?_, ?_⟩
  · unfold Mesh.x
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g)]
  · rw [Mesh.y, le_div_iff₀ hb]
    nlinarith
  · rw [Mesh.y, div_le_iff₀ hb]
    nlinarith [mul_le_mul_of_nonneg_left g px.le]

/-- Both nodal weights are nonnegative. Their sum is at most one. -/
theorem weights (m : Mesh) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ (gain m.x k + gain m.y k)/2 ∧
    0 ≤ (gain m.x k - gain m.y k)/2 ∧ gain m.x k ≤ 1 := by
  obtain ⟨hx, h, g, y⟩ := rates m
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have p : 0 ≤ 2 / (k:ℝ) := by positivity
  have q : 2 / (k:ℝ) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  unfold gain
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left (show m.x + m.y ≤ 3/4 by linarith) p]
  · nlinarith [mul_le_mul_of_nonneg_left g p]
  · nlinarith

/-- The two stored weights use the physical lengths, with the original
Dirichlet boundaries and total time 1/16 over both halves. -/
theorem physical (m : Mesh) (k : ℕ) (z : ℝ × ℝ) :
    move m k z = SplitHeat.pair m.a (1-2*m.a) m.a ((2/(k : ℝ))/64) z := by
  have ha : 0 < m.a := by linarith [m.lo]
  have hb : 0 < 1-2*m.a := by linarith [m.hi]
  have hc : 0 < 1-m.a := by linarith [m.hi]
  simp only [move, gain, Mesh.x, Mesh.y, SplitHeat.pair, Dirichlet.Path.row,
    show m.a+(1-2*m.a) = 1-m.a by ring, show 1-2*m.a+m.a = 1-m.a by ring,
    Prod.mk.injEq]
  constructor <;> field_simp <;> ring

/-- Diagonalisation in physical coordinates. -/
theorem modes (m : Mesh) (k : ℕ) (u v : ℝ) :
    move m k (nodes u v) = nodes (gain m.x k*u) (gain m.y k*v) := by
  simp only [move, nodes, Prod.mk.injEq]
  constructor <;> ring

/-- The mean chart can be advanced for any number of steps without
the odd mode. The same statement for a vertex fails. -/
theorem transfer (m : Mesh) (k j : ℕ) (z : ℝ × ℝ) :
    mean ((move m k)^[j] z) = (fun u => gain m.x k*u)^[j] (mean z) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (fun u => _ * u), ← ih]
    simp only [move, mean]
    ring

/-- Output at the interface and the end. Nodal steps precede the transfer,
then only scalar updates are performed. -/
def solve (m : Mesh) (k : ℕ) (z : ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  let w := (move m k)^[k] z
  (w, (fun u => gain m.x k*u)^[k] (mean w))

/-- Full nodal evolution with no elimination. -/
def full (m : Mesh) (k : ℕ) (z : ℝ × ℝ) :=
  ((move m k)^[k] z, mean ((move m k)^[k+k] z))

/-- Even after discarding the odd mode the two reports are exact for
the selected schedule. -/
theorem faithful (m : Mesh) (k : ℕ) (z : ℝ × ℝ) : solve m k z = full m k z := by
  simp only [full, solve, Function.iterate_add_apply, transfer m k k]

end Incidence.HeatAtlas
