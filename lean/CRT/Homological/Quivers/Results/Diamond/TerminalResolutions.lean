module

public import CRT.Homological.Quivers.Results.Diamond.SimpleAugmentation

@[expose] public section

namespace Incidence.DiamondRepresentation

def familyTerminalLeft (a : ℂ) : FamilyColumn a 3 →ₗ[familyQuotient a] FamilyColumn a 1 :=
  columnRightMul (familyLeft a ![0, 1]).val
    ((mem_regularColumn _ _).1 (familyLeft a ![0, 1]).property)

def familyTerminalRight (a : ℂ) : FamilyColumn a 3 →ₗ[familyQuotient a] FamilyColumn a 2 :=
  columnRightMul (familyRight a ![0, 1]).val
    ((mem_regularColumn _ _).1 (familyRight a ![0, 1]).property)

def imageTerminalLeft : ImageColumn 3 →ₗ[imageAlgebra (0 : ℂ)] ImageColumn 1 :=
  columnRightMul (imageLeft ![0, 1]).val
    ((mem_regularColumn _ _).1 (imageLeft ![0, 1]).property)

theorem familyTerminalLeft_coords (a z : ℂ) :
    familyTerminalLeft a (familySink a z) = familyLeft a ![0, z] := by
  apply Subtype.ext
  change familyLinear a (sinkColumn z) * familyLinear a (leftColumn ![0, 1]) =
    familyLinear a (leftColumn ![0, z])
  rw [← familyLinear_mul]
  congr 1
  exact (middle_columns_mul a (sinkColumn z) (![0, 1], 0)).1.trans
    (by simp [middleAction, sinkColumn])

theorem familyTerminalRight_coords (a z : ℂ) :
    familyTerminalRight a (familySink a z) = familyRight a ![0, z] :=
  Subtype.ext (by
    change familyLinear a (sinkColumn z) * familyLinear a (rightColumn ![0, 1]) =
      familyLinear a (rightColumn ![0, z])
    rw [← familyLinear_mul]
    exact congrArg (familyLinear a) (relationDifferential_right_mul a z).2.symm)

theorem imageTerminalLeft_coords (z : ℂ) :
    imageTerminalLeft (imageSink z) = imageLeft ![0, z] := by
  have h := compareColumn_rightMul (comparison (0 : ℂ)).toRingHom
    (familyLeft 0 ![0, 1]).val
    ((mem_regularColumn _ _).1 (familyLeft 0 ![0, 1]).property) (familySink 0 z)
  have h' : compareImageColumn 1 (familyTerminalLeft 0 (familySink 0 z)) =
      imageTerminalLeft (imageSink z) := h
  rw [familyTerminalLeft_coords] at h'
  exact h'.symm

/-- The two-coordinate column has head the vertex coefficient and radical
the image of the sink. This criterion is used for the three surviving
terminal-arrow resolutions. -/
theorem terminal_resolution
    {A : Type*} [Ring A] {P Q : Type*} [AddCommGroup P] [AddCommGroup Q]
    [Module A P] [Module A Q] {χ : A →+* ℂ}
    (fromPair : (Fin 2 → ℂ) → Q) (hp : Function.Bijective fromPair)
    (fromSink : ℂ → P) (hs : Function.Surjective fromSink)
    (d : P →ₗ[A] Q) (head : Q →ₗ[A] DiagonalSimple A χ)
    (hd : ∀ z, d (fromSink z) = fromPair ![0, z])
    (hh : ∀ v, head (fromPair v) = (show DiagonalSimple A χ from v 0)) :
    Function.Injective d ∧ LinearMap.range d = LinearMap.ker head ∧
      Function.Surjective head := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    obtain ⟨z, rfl⟩ := hs x
    obtain ⟨w, rfl⟩ := hs y
    rw [hd, hd] at h
    exact congrArg fromSink (congrFun (hp.1 h) 1)
  · ext x
    obtain ⟨v, rfl⟩ := hp.2 x
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, rfl⟩ := hs y
      rw [hd] at hy
      have hv := congrFun (hp.1 hy) 0
      change head (fromPair v) = 0
      rw [hh]
      exact hv.symm
    · intro hv
      change head (fromPair v) = 0 at hv
      rw [hh] at hv
      refine ⟨fromSink (v 1), (hd _).trans (congrArg fromPair ?_)⟩
      funext i
      fin_cases i
      · exact (show v 0 = 0 from hv).symm
      · rfl
  · intro z
    exact ⟨fromPair ![z, 0], hh _⟩

theorem familyLeft_resolution (a : ℂ) :
    Function.Injective (familyTerminalLeft a) ∧
      LinearMap.range (familyTerminalLeft a) = LinearMap.ker (familyHead a 1) ∧
      Function.Surjective (familyHead a 1) :=
  terminal_resolution _ ⟨familyLeft_injective a, familyLeft_surjective a⟩
    _ (familySink_surjective a) _ _ (familyTerminalLeft_coords a)
    (fun v => familyDiagonal_coords a 1 (leftColumn v))

theorem familyRight_resolution (a : ℂ) :
    Function.Injective (familyTerminalRight a) ∧
      LinearMap.range (familyTerminalRight a) = LinearMap.ker (familyHead a 2) ∧
      Function.Surjective (familyHead a 2) :=
  terminal_resolution _ ⟨familyRight_injective a, familyRight_surjective a⟩
    _ (familySink_surjective a) _ _ (familyTerminalRight_coords a)
    (fun v => familyDiagonal_coords a 2 (rightColumn v))

theorem imageLeft_resolution :
    Function.Injective imageTerminalLeft ∧
      LinearMap.range imageTerminalLeft = LinearMap.ker (imageHead 1) ∧
      Function.Surjective (imageHead 1) :=
  terminal_resolution _ ⟨imageLeft_injective, imageLeft_surjective⟩
    _ imageSink_surjective _ _ imageTerminalLeft_coords
    (fun v => familyDiagonal_coords 0 1 (leftColumn v))

theorem familyHead_sink_bijective (a : ℂ) : Function.Bijective (familyHead a 3) := by
  constructor
  · intro x y h
    obtain ⟨z, rfl⟩ := familySink_surjective a x
    obtain ⟨w, rfl⟩ := familySink_surjective a y
    exact congrArg (familySink a) ((familyDiagonal_coords a 3 (sinkColumn z)).symm.trans
      (h.trans (familyDiagonal_coords a 3 (sinkColumn w))))
  · intro z
    exact ⟨familySink a z, familyDiagonal_coords a 3 (sinkColumn z)⟩

theorem imageHead_right_bijective : Function.Bijective (imageHead 2) := by
  constructor
  · intro x y h
    obtain ⟨z, rfl⟩ := imageRight_surjective x
    obtain ⟨w, rfl⟩ := imageRight_surjective y
    exact congrArg imageRight ((familyDiagonal_coords 0 2 (rightColumn ![z, 0])).symm.trans
      (h.trans (familyDiagonal_coords 0 2 (rightColumn ![w, 0]))))
  · intro z
    exact ⟨imageRight z, familyDiagonal_coords 0 2 (rightColumn ![z, 0])⟩

/-- Homogeneity of a finite coordinate vector for the indicated basis
degrees. Shifts are implemented by adding to the generator degree. -/
def columnDegree {n : ℕ} (degrees : Fin n → ℕ) (d : ℕ) (x : Fin n → ℂ) : Prop :=
  ∀ i, d ≠ degrees i → x i = 0

theorem sourceDifferential_degree (a : ℂ) {d : ℕ} (v : MiddleColumn)
    (hl : columnDegree ![1, 2] d v.1) (hr : columnDegree ![1, 2] d v.2) :
    columnDegree ![0, 1, 1, 2] d (sourceDifferential a v) := by
  intro i h
  fin_cases i
  · rfl
  · exact hl 0 h
  · exact hr 0 h
  · change v.1 1 - a * v.2 1 = 0
    rw [hl 1 h, hr 1 h, mul_zero, sub_zero]

theorem relationDifferential_degree (a : ℂ) {d : ℕ} (z : ℂ)
    (h : d ≠ 2 → z = 0) :
    columnDegree ![1, 2] d (relationDifferential a z).1 ∧
      columnDegree ![1, 2] d (relationDifferential a z).2 := by
  constructor <;> intro i hi
  · fin_cases i
    · rfl
    · change a * z = 0
      rw [h hi, mul_zero]
  · fin_cases i
    · rfl
    · exact h hi

theorem zeroSourceDifferential_degree {d : ℕ} (v : ZeroMiddleColumn)
    (hl : columnDegree ![1, 2] d v.1) (hr : d ≠ 1 → v.2 = 0) :
    columnDegree ![0, 1, 1, 2] d (zeroSourceDifferential v) := by
  intro i h
  fin_cases i
  · rfl
  · exact hl 0 h
  · exact hr h
  · exact hl 1 h

theorem terminalDifferential_degree {d : ℕ} (z : ℂ) (h : d ≠ 1 → z = 0) :
    columnDegree ![0, 1] d ![0, z] := by
  intro i hi
  fin_cases i
  · rfl
  · exact h hi

end Incidence.DiamondRepresentation
