module

public import CRT.Boolean.Quadratic.CubicBank

/-!
# A one-column family with a new radical at zero

The parameter scales the first right coordinate before applying either
the identity or the cubic block. The bilinear forms are the second
differences of the tables over the whole family, including over rings.
-/

@[expose] public section
noncomputable section
namespace Incidence.Diagrams.Cubic

/-- The first three coordinates are x, the last three are y. -/
abbrev Pins (k : Type) := Fin 6 → k

/-- Place a unit in coordinate `i`. -/
def pin (k : Type) [CommRing k] (i : Fin 6) : Pins k := fun j => if i = j then 1 else 0

section
variable {k : Type} [CommRing k]

/-- Dot (false) and twist (true) with the first y coordinate scaled by t. -/
def table (t : k) : Bool → Pins k → k
  | false => fun z => z 0 * (t * z 3) + z 1 * z 4 + z 2 * z 5
  | true => fun z => z 0 * z 5 + z 1 * (t * z 3 + z 5) + z 2 * z 4

/-- Polar form of a two-pin product, with both orderings. -/
def edge (a b : Fin 6) : Pins k →ₗ[k] Pins k →ₗ[k] k :=
  (LinearMap.proj a : Pins k →ₗ[k] k).smulRight (LinearMap.proj b : Pins k →ₗ[k] k) +
  (LinearMap.proj b : Pins k →ₗ[k] k).smulRight (LinearMap.proj a : Pins k →ₗ[k] k)

/-- Scalar evaluation of an edge. -/
theorem cross (a b : Fin 6) (x y : Pins k) :
    edge a b x y = x a * y b + x b * y a := rfl

/-- Linear coefficient of each polar. -/
def slope : Bool → Pins k →ₗ[k] Pins k →ₗ[k] k
  | false => edge 0 3
  | true => edge 1 3

/-- The full polar family, with the coefficient of t retained. -/
def forms (t : k) (i : Bool) : Pins k →ₗ[k] Pins k →ₗ[k] k :=
  (if i then edge 0 5 + edge 1 5 + edge 2 4 else edge 1 4 + edge 2 5) + t • slope i

/-- The displayed linear coefficient works over every scalar ring. -/
theorem affine (t : k) (i : Bool) :
    forms t i = forms (0 : k) i + t • slope i := by simp [forms]

/-- The family is obtained by polarizing the actual tables. -/
theorem difference (t : k) (i : Bool) (x y : Pins k) :
    forms t i x y = table t i (x+y) - table t i x - table t i y + table t i 0 := by
  cases i <;> simp [forms, slope, cross, table, smul_eq_mul] <;> ring

/-- Symmetry before and after specialisation. -/
theorem symmetric (t : k) (i : Bool) (z w : Pins k) :
    forms t i z w = forms t i w z := by
  rw [difference, difference, add_comm z w, sub_right_comm]

/-- The first x pin and the first y pin read back the parameter. -/
theorem detector (t : k) : forms t false (pin k 3) (pin k 0) = t := by
  simp [forms, slope, cross, pin, smul_eq_mul]

/-- The detector itself annihilates every correction at the special fibre. -/
theorem nullProbe (u : Pins k) : forms (0 : k) false u (pin k 0) = 0 := by
  simp [forms, cross, pin]

/-- The dot radical imposes exactly two parameter-weighted and four ordinary equations. -/
theorem dot_kernel (t : k) (z : Pins k) :
    (∀ w, forms t false z w = 0) ↔
    t * z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0 ∧ t * z 3 = 0 ∧ z 4 = 0 ∧ z 5 = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [forms, slope, cross, pin, smul_eq_mul] using h (pin k 3)
    · simpa [forms, slope, cross, pin, smul_eq_mul] using h (pin k 4)
    · simpa [forms, slope, cross, pin, smul_eq_mul] using h (pin k 5)
    · simpa [forms, slope, cross, pin, smul_eq_mul] using h (pin k 0)
    · simpa [forms, slope, cross, pin, smul_eq_mul] using h (pin k 1)
    · simpa [forms, slope, cross, pin, smul_eq_mul] using h (pin k 2)
  · rintro ⟨a,b,c,d,e,f⟩ w
    simp [forms, slope, cross, smul_eq_mul, mul_add, ← mul_assoc, a,b,c,d,e,f]

/-- Away from zero over a field, the dot test alone separates the wire. -/
theorem generic {K : Type} [Field K] (t : K) (h : t ≠ 0) (z : Pins K) :
    (∀ w, forms t false z w = 0) ↔ z = 0 := by
  rw [dot_kernel]
  simp only [mul_eq_zero, h, false_or]
  constructor
  · rintro ⟨a,b,c,d,e,f⟩
    funext j
    fin_cases j <;> simp [a,b,c,d,e,f]
  · rintro rfl
    simp

/-- At zero only the first y line survives both tests. The twist detects the first x pin. -/
theorem special (z : Pins k) :
    (∀ i w, forms (0 : k) i z w = 0) ↔ ∃ a : k, z = a • pin k 3 := by
  constructor
  · intro h
    obtain ⟨_,b,c,_,e,f⟩ := (dot_kernel 0 z).mp (h false)
    have a : z 0 = 0 := by simpa [forms, cross, pin, b,c,e,f] using h true (pin k 5)
    refine ⟨z 3, ?_⟩
    funext j
    fin_cases j <;> simp [pin, smul_eq_mul, a,b,c,e,f]
  · rintro ⟨a, rfl⟩ i w
    cases i <;> simp [forms, cross, pin, smul_eq_mul]

end

open BooleanQuadratic BooleanQuadratic.Pairs.Triples

/-- Both binary tables at one are precisely the CubicBank functions on the six pins. -/
theorem bank :
    table (1 : F) false = dot LinearMap.proj ∧ table (1 : F) true = twist LinearMap.proj := by
  constructor <;> funext x <;> simp [table, dot, twist]

/-- The two forms at one reproduce CubicBank's binary polars on every input pair. -/
theorem bank_polars (x y : Pins F) :
    forms 1 false x y = pol (dot LinearMap.proj) x y ∧
    forms 1 true x y = pol (twist LinearMap.proj) x y := by
  have neg (c : F) : -c = c := by revert c; decide
  rw [← bank.1, ← bank.2, difference, difference]
  simp only [sub_eq_add_neg, neg, pol, LinearMap.coe_mk, AddHom.coe_mk, and_self]

end Incidence.Diagrams.Cubic
