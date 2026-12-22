module

public import CRT.Boolean.Quadratic.PrefixCover

/-!
# Free offsets in a cubic Boolean pencil

Use `difference` to reduce each licensed register relative to the
zero-offset anchor. The two bank identities absorb arbitrary shifts
of the two label directions at once. All equalities are pointwise,
including the free affine terms.
-/

@[expose] public section
namespace Incidence.BooleanQuadratic.CubicOffsets

/-- Product available after storing yz, yc and zb. The four final bits
are fixed coefficients of the program, independent of the input. -/
def gate (x y z a b c i j r s : F) :=
  (y*z+x+i*y+j*z)*(y*c+z*b+a+(1+i)*b+(1+j)*c+r*y+s*z)

private theorem squareBit (t : F) : t*t=t := by decide +revert

/-- Every offset preserves the high residue. The final two bits add
rxy and sxz modulo the prefix products and free affine operations. -/
theorem difference (x y z a b c i j r s : F) :
    gate x y z a b c i j r s + gate x y z a b c 0 0 0 0 =
      i*(x*b+y*a) + j*(x*c+z*a) + x*(r*y+s*z) +
      i*j*(y*c+z*b) + (r+s+i*s+j*r)*(y*z) + i*r*y + j*s*z := by
  unfold gate
  have := squareBit y
  have := squareBit z
  have := squareBit i
  have := squareBit j
  grind only

/-- One common product and two shifted products supply both independent
label differences, with arbitrary and independently chosen offset pairs. -/
theorem bank (x y z a b c r s u v : F) :
    (x+y+z)*a + (x+z)*(a+b+r*y+s*z) =
      x*b+y*a+x*(r*y+s*z)+z*b+r*(y*z)+s*z ∧
    (x+y+z)*a + (x+y)*(a+c+u*y+v*z) =
      x*c+z*a+x*(u*y+v*z)+y*c+v*(y*z)+u*y := by
  have := squareBit y
  have := squareBit z
  constructor <;> grind only

open Module Submodule
variable {V : Type} [AddCommGroup V] [Module F V]

/-- Polar demand of an offset after removing the prefix and affine terms. -/
def demand (x y z a b c : Dual F V) (i j r s : F) :=
  wedge x (i • b + j • c + r • y + s • z) + wedge (i • y + j • z) a

/-- A single lifted label direction needs at most two gates. -/
theorem line (U : Space V) (x y z a b c : Dual F V) (i j r s : F) :
    PrefixCover U (span F {demand x y z a b c i j r s}) 2 := by
  apply prefixCover_iff.mpr
  refine ⟨_,parallel_iff.mpr ((Wedges.nil.cons x (i • b + j • c + r • y + s • z)).cons
    (i • y + j • z) a), (span_singleton_le_iff_mem _ _).mpr ?_⟩
  apply mem_sup_right
  exact add_mem (mem_sup_left (mem_sup_right (subset_span (Set.mem_singleton _))))
    (mem_sup_right (subset_span (Set.mem_singleton _)))

/-- The same three-gate bank covers both lifted label directions over
any prefix supplying yz, yc and zb. The four offset bits are independent. -/
theorem plane (U : Space V) (x y z a b c : Dual F V)
    (hyz : wedge y z ∈ U) (hyc : wedge y c ∈ U) (hzb : wedge z b ∈ U)
    (r s u v : F) :
    PrefixCover U (span F {demand x y z a b c 1 0 r s, demand x y z a b c 0 1 u v}) 3 := by
  let A := wedge (x+y+z) a
  let B := wedge (x+z) (a+b+r • y+s • z)
  let C := wedge (x+y) (a+c+u • y+v • z)
  have e : demand x y z a b c 1 0 r s = (wedge z b + r • wedge y z) + (A+B) := by
    funext t j
    simp only [demand,A,B,one_smul,zero_smul,add_zero,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,wedge,LinearMap.add_apply,LinearMap.smul_apply]
    grind only
  have f : demand x y z a b c 0 1 u v = (wedge y c + v • wedge y z) + (A+C) := by
    funext t j
    simp only [demand,A,C,one_smul,zero_smul,zero_add,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,wedge,LinearMap.add_apply,LinearMap.smul_apply]
    grind only
  let S : Space V := ((⊥ ⊔ span F {A}) ⊔ span F {B}) ⊔ span F {C}
  have hA : A ∈ S := mem_sup_left (mem_sup_left (mem_sup_right (subset_span (Set.mem_singleton _))))
  have hB : B ∈ S := mem_sup_left (mem_sup_right (subset_span (Set.mem_singleton _)))
  have hC : C ∈ S := mem_sup_right (subset_span (Set.mem_singleton _))
  apply prefixCover_iff.mpr
  refine ⟨S,parallel_iff.mpr (((Wedges.nil.cons (x+y+z) a).cons (x+z)
    (a+b+r • y+s • z)).cons (x+y) (a+c+u • y+v • z)),span_le.mpr ?_⟩
  rintro _ (rfl | h)
  · rw [e]
    exact add_mem (mem_sup_left (U.add_mem hzb (U.smul_mem r hyz))) (mem_sup_right (S.add_mem hA hB))
  · rw [Set.mem_singleton_iff.mp h, f]
    exact add_mem (mem_sup_left (U.add_mem hyc (U.smul_mem v hyz))) (mem_sup_right (S.add_mem hA hC))

end Incidence.BooleanQuadratic.CubicOffsets
