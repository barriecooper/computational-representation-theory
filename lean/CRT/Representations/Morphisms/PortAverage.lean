module

public import CRT.Representations.Morphisms.PortRecovery

/-! # Dot's complementary test inside the affine hull -/

@[expose] public section
noncomputable section
namespace Incidence.RootedPorts
variable {V : Type} {P : RootedPorts V} (f : Substitution P P)

def average : (V → ℂ) →ₗ[ℂ] (V → ℂ) :=
  (2 : ℂ)⁻¹ • pull (Substitution.id P) + (2 : ℂ)⁻¹ • pull f

theorem average_apply (x : V → ℂ) (v : V) :
    average f x v = 2⁻¹ * x v + 2⁻¹ * x (f.vertex v) := rfl

theorem average_span : average f ∈ Submodule.span ℂ
    (Set.range (fun g : Substitution P P => pull (k := ℂ) g)) := by
  apply Submodule.add_mem
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Substitution.id P,rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f,rfl⟩)

theorem average_boundary : Boundary P P (average f) := by
  refine ⟨rfl,fun j x => ?_⟩
  rw [average_apply,fixed_output]
  change _ = x (P.output j)
  ring

theorem average_port (n : ℕ) (x : V → ℂ) :
    average f (port P n x) = port P n (average f x) := by
  simp only [average,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,pull_port]

theorem average_projector (h : Function.Involutive f.vertex) :
    (average f).comp (average f) = average f := by
  apply LinearMap.ext
  intro x
  funext v
  simp only [LinearMap.comp_apply,average_apply,h v]
  ring

theorem average_no_lift {v : V} (moved : f.vertex v ≠ v) :
    ¬ ∃ g : Substitution P P, pull g = average f := by
  classical
  rintro ⟨g,e⟩
  let x : V → ℂ := fun u => if u = v then 1 else 0
  have a : x (g.vertex v) = average f x v := congrFun (DFunLike.congr_fun e x) v
  rw [average_apply] at a
  by_cases p : g.vertex v = v <;> norm_num [x,moved,p] at a

def isolated (P : RootedPorts V) : RootedPorts (V ⊕ Bool) where
  arity := Sum.elim P.arity (fun _ => 0)
  operand
    | .inl v, i => .inl (P.operand v i)
    | .inr _, i => Fin.elim0 i
  outputCount := P.outputCount
  output j := .inl (P.output j)

def exchange (P : RootedPorts V) : Substitution (isolated P) (isolated P) where
  vertex := Sum.map id Bool.not
  arity v := by cases v <;> rfl
  operand v i := by
    cases v with
    | inl => rfl
    | inr => exact Fin.elim0 i
  count := rfl
  output _ := rfl

theorem isolated_control (P : RootedPorts V) :
    (average (exchange P)).comp (average (exchange P)) = average (exchange P) ∧
    ¬ ∃ g : Substitution (isolated P) (isolated P), pull g = average (exchange P) := by
  refine ⟨average_projector _ ?_,average_no_lift _ (v := Sum.inr false) (fun e => Bool.noConfusion (Sum.inr.inj e))⟩
  rintro (v|b)
  · rfl
  · cases b <;> rfl

end Incidence.RootedPorts
