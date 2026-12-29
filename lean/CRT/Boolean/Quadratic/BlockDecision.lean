module

public import CRT.Boolean.Quadratic.PencilPrice
public import CRT.Boolean.Quadratic.PencilFibre
public import CRT.Boolean.Quadratic.PairBlocks

/-! # Three ANDs per column for every width

The binary turn sends each pair (a,b) to (b,a+b), simultaneously on
both halves of every column. Its action on the input dual relates the
two polar forms. The lower bound therefore applies to all ordered ANDs.
-/

@[expose] public section
namespace Incidence.BooleanQuadratic.Pairs.Blocks
open Module Submodule
variable {j k : ℕ}

/-- Multiplication by a cube root in binary coordinates on both halves. -/
def turn (j : ℕ) : Input j →ₗ[F] Input j where
  toFun x := ![x 1,x 0+x 1,x 3,x 2+x 3]
  map_add' x y := by funext i; fin_cases i <;> simp <;> abel
  map_smul' c x := by funext i; fin_cases i <;> simp [smul_add]

private theorem relation (x : Input j) : turn j (turn j x) = x+turn j x := by
  funext i
  fin_cases i <;> simp [turn,← add_assoc]

private theorem link (x y : Input j) :
    pol (first j) x (turn j y) = pol (second j) x y := by
  simp only [first,second,common,left,right,bank,map_add,map_sum,pol_mul,
    Pi.add_apply,Finset.sum_apply,wedge,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [row,turn]
  ring_nf
  simp [show (2:F) = 0 by decide]

/-- The pencil hypotheses hold uniformly, including empty columns. -/
theorem pencil (j : ℕ) :
    Pencil (quadratic j).1 (quadratic j).2 (turn j).dualMap := by
  refine ⟨?_,fun x => LinearMap.ext (link x),?_⟩
  · intro q
    ext x
    simp [relation]
  have d := (form (quadratic j).2).finrank_range_add_finrank_ker
  have e := (scalar (quadratic j).2).1
  rw [(prices j).2.1] at e
  unfold polarRank at e
  have size : finrank F (Input j) = 4*j := by rw [finrank_pi_fintype]; simp
  exact LinearMap.ker_eq_bot.mp (finrank_eq_zero.mp (by omega))

/-- A third compulsory gate beyond the scalar minimum, for every j ≥ 3. -/
theorem lower (n : 3 ≤ j) (t : Computes false (pair (first j) (second j)) k) :
    2*j+3 ≤ k := by
  obtain ⟨a,b,c⟩ := prices j
  exact (pencil j).lower (r := 2*j) (by rw [finrank_pi_fintype]; simp; omega)
    (by omega) a.ge b.ge c.ge t

/-- The twelve-bit pair has unrestricted minimum nine. -/
theorem nine : IsLeast {k | Computes false (pair (first 3) (second 3)) k} 9 := by
  obtain ⟨S,t,h⟩ := upper 3
  exact ⟨⟨S,forget_parallel t,h⟩,fun _ e => lower le_rfl e⟩

/-- The unrestricted optimum matches the parallel construction at every
width. Nonlinear use of an earlier gate cannot buy another column. -/
theorem optimum (j : ℕ) : IsLeast {k | Computes false (pair (first j) (second j)) k} (3*j) := by
  obtain ⟨S,t,h⟩ := upper j
  refine ⟨⟨S,forget_parallel t,h⟩,?_⟩
  intro k e
  have d := (pencil j).price e
  rw [finrank_pi_fintype] at d
  simp at d
  omega

/-- Flatten the four rows to individual input pins for conventional syntax. -/
def outputs (j : ℕ) (i : Bool) (x : Fin 4 × Fin j → F) :=
  pair (first j) (second j) i (Function.curry x)

private theorem wire {b : Bool} :
    XAG.Realizes b (outputs j) k ↔ Computes b (pair (first j) (second j)) k := by
  rw [XAG.exact_iff]
  constructor
  · rintro ⟨S,t,h⟩
    let L : Input j →ₗ[F] (Fin 4 × Fin j → F) :=
      ⟨⟨Function.uncurry,fun _ _ => rfl⟩,fun _ _ => rfl⟩
    obtain ⟨T,p,e⟩ := XAG.substitute L 0 t
    refine ⟨T,p,span_le.mpr ?_⟩
    rintro _ ⟨i,rfl⟩
    have z := e (outputs j i) (h (subset_span ⟨i,rfl⟩))
    simp only [add_zero] at z
    exact z
  rintro ⟨S,t,h⟩
  let L : (Fin 4 × Fin j → F) →ₗ[F] Input j :=
    ⟨⟨Function.curry,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  obtain ⟨T,p,e⟩ := XAG.substitute L 0 t
  refine ⟨T,p,span_le.mpr ?_⟩
  rintro _ ⟨i,rfl⟩
  have z := e (pair (first j) (second j) i) (h (subset_span ⟨i,rfl⟩))
  simp only [add_zero] at z
  exact z

/-- Exact conventional ordered XOR–AND cost, with all shared products
counted once, arbitrary intermediate degrees and affine readouts. -/
theorem circuitNine : IsLeast {k | XAG.Realizes false (outputs 3) k} 9 :=
  ⟨wire.mpr nine.1,fun _ h => nine.2 (wire.mp h)⟩

/-- The family exclusion also holds for conventional circuits. -/
theorem circuitFamily (n : 3 ≤ j) (t : XAG.Realizes false (outputs j) k) :
    2*j+3 ≤ k := lower n (wire.mp t)

/-- Exact shared AND count in conventional syntax, with four rows of
individual input pins and both original outputs. -/
theorem circuitOptimum (j : ℕ) : IsLeast {k | XAG.Realizes false (outputs j) k} (3*j) :=
  ⟨wire.mpr (optimum j).1,fun _ h => (optimum j).2 (wire.mp h)⟩

/-- The sixteen-input purchase needs twelve shared two-input ANDs. -/
theorem circuitTwelve : IsLeast {k | XAG.Realizes false (outputs 4) k} 12 :=
  circuitOptimum 4

end Incidence.BooleanQuadratic.Pairs.Blocks
