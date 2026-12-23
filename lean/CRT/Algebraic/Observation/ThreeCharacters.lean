module

public import CRT.Algebraic.Observation.Three
public import CRT.Algebraic.Observation.CharacterBound

/-!
# Character calculation for six measurements

`Table` records identity, transposition and cycle traces.
`read_counts` converts them to actual intertwiner dimensions.
-/

@[expose] public section
noncomputable section
namespace Incidence.Three
open Representation Module

/-- Functions on three positions, acted on by relabelling. -/
def natural : Representation ℂ G (Fin 3 → ℂ) where
  toFun g :=
    { toFun := fun x j => x (g⁻¹ j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Measurements on a labelled group orbit. -/
def regular : Representation ℂ G (G → ℂ) where
  toFun g :=
    { toFun := fun x j => x (g⁻¹*j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext; intro x; funext j
    change x ((1 : G)⁻¹*j) = x j
    simp
  map_mul' g h := by
    apply LinearMap.ext; intro x; funext j
    change x ((g*h)⁻¹*j) = x (h⁻¹*(g⁻¹*j))
    simp [mul_assoc]

/-- The two independent triples have six scalar readings. -/
def double := natural.prod natural

/-- Parameter coordinates in order alternating cubic, symmetric cubic. -/
def source := alternating.prod constant

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {π : Representation ℂ G V} {θ : Representation ℂ G W} {x y z u v w : ℂ}

/-- Values on all six elements, grouped by cycle type. -/
structure Table (π : Representation ℂ G V) (x y z : ℂ) : Prop where
  one : π.character 1 = x
  first : π.character a = y
  second : π.character b = y
  third : π.character c = y
  left : π.character r = z
  right : π.character t = z

/-- Direct sums add the traces. -/
theorem Table.add (h : Table π x y z) (j : Table θ u v w) :
    Table (π.prod θ) (x+u) (y+v) (z+w) := by
  have e (g) : (π.prod θ).character g = π.character g + θ.character g :=
    LinearMap.congr_fun (LinearMap.trace_prodMap ℂ V W) (π g,θ g)
  constructor <;> rw [e] <;>
    simp only [h.one,h.first,h.second,h.third,h.left,h.right,
      j.one,j.first,j.second,j.third,j.left,j.right]

/-- The trivial character. -/
theorem trivial_table : Table constant 1 1 1 := by
  have e (g) : constant.character g = 1 := by
    change LinearMap.trace ℂ ℂ LinearMap.id = _
    simp
  constructor <;> apply e

/-- The alternating character. -/
theorem sign_table : Table alternating 1 (-1) 1 := by
  have e (g) : alternating.character g = eps g := by
    change LinearMap.trace ℂ ℂ (eps g • LinearMap.id) = _
    simp
  constructor <;> rw [e] <;> simp [r,t,signs.1,signs.2.1,signs.2.2]

private theorem diagonal {J : Type} [Fintype J] [DecidableEq J]
    (p : Representation ℂ G (J → ℂ)) (g : G) :
    p.character g = ∑ i, p g (Pi.single i 1) i := by
  rw [character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ J)]
  simp [Matrix.trace]

/-- On the plane the traces are two, zero and minus one. -/
theorem plane_table : Table standard 2 0 (-1) := by
  have e (g) : standard.character g =
      act g (Pi.single 0 1) 0 + act g (Pi.single 1 1) 1 := by
    rw [diagonal,Fin.sum_univ_two]; rfl
  constructor <;> rw [e] <;>
    norm_num [act,xyz,Pi.single_apply,r,t,a,b,c,Equiv.Perm.mul_apply,Equiv.swap_apply_def]

/-- The trace on three positions counts the fixed positions. -/
theorem natural_table : Table natural 3 1 0 := by
  have e (g) : natural.character g = ∑ i : Fin 3, (if g⁻¹ i = i then (1 : ℂ) else 0) := by
    rw [diagonal]
    apply Finset.sum_congr rfl
    intro i _
    exact Pi.single_apply _ _ _
  constructor <;> rw [e,Fin.sum_univ_three] <;>
    norm_num [r,t,a,b,c,Equiv.Perm.mul_apply,Equiv.swap_apply_def]

/-- Left translation has no fixed points away from the identity. -/
theorem regular_table : Table regular 6 0 0 := by
  have e (g : G) (h : g ≠ 1) : regular.character g = 0 := by
    rw [diagonal]
    apply Finset.sum_eq_zero
    intro i _
    change (Pi.single i (1 : ℂ) : G → ℂ) (g⁻¹*i) = 0
    exact Pi.single_eq_of_ne (by simpa using h) _
  constructor
  · rw [char_one,finrank_pi,Fintype.card_perm,Fintype.card_fin]; norm_num [Nat.factorial]
  all_goals apply e; decide

/-- Two copies of the permutation character. -/
theorem double_table : Table double 6 2 0 := by
  convert natural_table.add natural_table using 1 <;> norm_num [double]

/-- The two-parameter slice has one of each line. -/
theorem source_table : Table source 2 0 2 := by
  convert sign_table.add trivial_table using 1 <;> norm_num [source]

/-- Character inner product with class sizes one, three and two. -/
theorem pairing (h : Table π x y z) (j : Table θ u v w) :
    (finrank ℂ (IntertwiningMap π θ) : ℂ) = (x*u+3*y*v+2*z*w)/6 := by
  let _ := invertibleOfNonzero (show (Nat.card G : ℂ) ≠ 0 by exact_mod_cast Nat.card_pos.ne')
  rw [← card_inv_mul_sum_char_mul_char_eq_finrank, sumG]
  have e : Nat.card G = 6 := by rw [Nat.card_eq_fintype_card,Fintype.card_perm]; decide
  rw [e,inv_one,show a⁻¹ = a by decide,show b⁻¹ = b by decide,show c⁻¹ = c by decide,
    show r⁻¹ = t by decide,show t⁻¹ = r by decide]
  simp only [h.one,h.first,h.second,h.third,h.left,h.right,
    j.one,j.first,j.second,j.third,j.left,j.right]
  push_cast
  ring

/-- Actual multiplicities in trivial, sign, standard order. -/
def counts (π : Representation ℂ G V) :=
  (finrank ℂ (IntertwiningMap constant π),finrank ℂ (IntertwiningMap alternating π),
   finrank ℂ (IntertwiningMap standard π))

/-- A character table determines these three multiplicities. -/
theorem read_counts (h : Table π x y z) (l m n : ℕ)
    (e : (x+3*y+2*z)/6 = l) (f : (x-3*y+2*z)/6 = m) (g : (2*x-2*z)/6 = n) :
    counts π = (l,m,n) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply Nat.cast_injective (R := ℂ)
    exact (pairing trivial_table h).trans (by rw [← e]; ring)
  · apply Nat.cast_injective (R := ℂ)
    exact (pairing sign_table h).trans (by rw [← f]; ring)
  · apply Nat.cast_injective (R := ℂ)
    exact (pairing plane_table h).trans (by rw [← g]; ring)

/-- Equal numbers of slots can have different sign capacities. -/
theorem capacities : counts double = (2,0,2) ∧ counts regular = (1,1,2) ∧
    counts source = (1,1,0) := by
  refine ⟨read_counts double_table _ _ _ ?_ ?_ ?_, read_counts regular_table _ _ _ ?_ ?_ ?_,
    read_counts source_table _ _ _ ?_ ?_ ?_⟩ <;> norm_num

end Incidence.Three
