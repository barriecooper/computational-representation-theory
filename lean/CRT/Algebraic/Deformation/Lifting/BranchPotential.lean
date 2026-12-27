module

public import CRT.Algebraic.Deformation.Lifting.BranchCuts

/-!
# Cut integration and the cycle obstruction
Use integrate for all edge vectors of a forest. For a graph with cycles,
balancedIff is the exact compatibility test for a single vector.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Branch
open Matrix Module RegularShear
variable {t m k : ℕ}

variable (G : Diagram t m)

/-- Source value minus sink value, in edge order. -/
def diff : (Fin t → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
  LinearMap.pi fun e : Fin m => (LinearMap.proj (G.src e) : (Fin t → ℂ) →ₗ[ℂ] ℂ) -
    (LinearMap.proj (G.dst e) : (Fin t → ℂ) →ₗ[ℂ] ℂ)

/-- Every linear relation among edge differences must hold on the proposed data. -/
def Balanced (x : Fin m → ℂ) := ∀ L : (Fin m → ℂ) →ₗ[ℂ] ℂ,
  (∀ p, L (diff G p) = 0) → L x = 0

/-- Annihilation of the relation space is sufficient as well as necessary. -/
theorem balancedIff (x) : Balanced G x ↔ ∃ p, diff G p = x := by
  constructor
  · intro b
    change x ∈ LinearMap.range (diff G)
    by_contra h
    obtain ⟨L,ne,r⟩ := Submodule.exists_le_ker_of_notMem h
    exact ne (b L (fun p => r (LinearMap.mem_range_self _ _)))
  rintro ⟨p,rfl⟩ L h
  exact h p

/-- Indicator of the source side, giving one primitive for a coordinate vector. -/
def indicator {e : Fin m} (c : Cut G e) (i : Fin t) : ℂ := by
  classical
  exact if c.side i then 1 else 0

/-- The cut indicator isolates its marked edge. -/
theorem delta {e : Fin m} (c : Cut G e) :
    diff G (indicator G c) = Pi.single e 1 := by
  classical
  funext f
  change indicator G c (G.src f) - indicator G c (G.dst f) = _
  by_cases ne : f = e
  · subst f;simp [indicator,c.yes,c.no]
  simp [indicator,c.same f ne,ne]

/-- Sum the cut indicators with the requested edge coefficients. -/
def integrate (forest : Forest G) : (Fin m → ℂ) →ₗ[ℂ] (Fin t → ℂ) :=
  ∑ e : Fin m, (LinearMap.proj e : (Fin m → ℂ) →ₗ[ℂ] ℂ).smulRight
    (indicator G (forest e).some)

/-- One linear choice works on every slice, without connectivity or a root. -/
theorem primitive (forest : Forest G) (x) : diff G (integrate G forest x) = x := by
  simp only [integrate,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
    map_sum,map_smul,delta]
  funext j
  simp [Finset.sum_apply,Pi.single_apply]

/-- Full freedom of edge coordinates is equivalent to the deletion-cut criterion.
If an edge is freely isolated, the source level set of its primitive is a cut. -/
theorem allIff : Function.Surjective (diff G) ↔ Forest G := by
  constructor
  · intro h e
    obtain ⟨p,u⟩ := h (Pi.single e 1)
    have w (f) : p (G.src f)-p (G.dst f) = (Pi.single e 1 : Fin m → ℂ) f := congrFun u f
    refine ⟨⟨fun i => p i = p (G.src e),rfl,?_,?_⟩⟩
    · intro q
      have a := w e
      simp [q] at a
    intro f ne
    have a : p (G.src f) = p (G.dst f) := sub_eq_zero.mp (by rw [w];simp [ne])
    rw [a]
  exact fun f x => ⟨_,primitive G f x⟩

end Incidence.BilinearTensor.Branch
