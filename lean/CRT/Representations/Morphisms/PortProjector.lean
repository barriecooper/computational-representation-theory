module

public import CRT.Representations.Morphisms.PortSplitting

/-! # A boundary-preserving intertwiner outside the span of substitutions -/

@[expose] public section
namespace Incidence.RootedPorts
variable {V k : Type} [Field k] {P : RootedPorts V}

theorem constant_rows (b : (V → k) →ₗ[k] (V → k))
    (h : b ∈ Submodule.span k (Set.range (fun f : Substitution P P => pull (k := k) f)))
    (u v : V) : b (fun _ => 1) u = b (fun _ => 1) v := by
  induction h using Submodule.span_induction with
  | mem x hx => obtain ⟨f,rfl⟩ := hx; rfl
  | zero => rfl
  | add _ _ _ _ a c => simp only [LinearMap.add_apply,Pi.add_apply,a,c]
  | smul _ _ _ a => simp only [LinearMap.smul_apply,Pi.smul_apply,a]

namespace Twin
abbrev Vertex := Bool × Bool

def edges : RootedPorts Vertex where
  arity v := if v.2 then 1 else 0
  operand v _ := (v.1,false)
  outputCount := 1
  output _ := (true,true)

def keep : (Vertex → k) →ₗ[k] (Vertex → k) where
  toFun x v := if v.1 then x v else 0
  map_add' := by intros; funext v; split <;> simp_all
  map_smul' := by intros; funext v; split <;> simp_all

theorem commutes (n : ℕ) (x : Vertex → k) :
    keep (port edges n x) = port edges n (keep x) := by
  funext v
  cases e : v.1 <;> simp [port,keep,edges,e]

theorem projector : (keep (k := k)).comp keep = keep ∧ Boundary edges edges (keep (k := k)) := by
  refine ⟨LinearMap.ext fun x => funext fun v => ?_,rfl,fun _ _ => rfl⟩
  cases e : v.1 <;> simp [keep,e]

theorem nontrivial : keep (k := k) ≠ 0 ∧ keep (k := k) ≠ LinearMap.id := by
  constructor
  · intro h
    exact one_ne_zero (α := k) (congrFun (DFunLike.congr_fun h (fun _ => 1)) (true,true))
  · intro h
    exact zero_ne_one (α := k) (congrFun (DFunLike.congr_fun h (fun _ => 1)) (false,true))

def fold : Substitution edges edges where
  vertex v := (true,v.2)
  arity _ := rfl
  operand _ _ := rfl
  count := rfl
  output _ := rfl

theorem fold_splits :
    (inclusion fold).comp (retract fold rfl) = fold ∧
      (retract fold rfl).comp (inclusion fold) = Substitution.id (imagePorts fold) :=
  split fold rfl

theorem outside : keep (k := k) ∉ Submodule.span k
    (Set.range (fun f : Substitution edges edges => pull (k := k) f)) := by
  intro h
  exact one_ne_zero (α := k) (constant_rows _ h (true,true) (false,true))

theorem no_lift : ¬ ∃ f : Substitution edges edges, pull f = keep (k := k) := by
  intro h
  exact outside (k := k) (Submodule.subset_span h)

end Twin
end Incidence.RootedPorts
