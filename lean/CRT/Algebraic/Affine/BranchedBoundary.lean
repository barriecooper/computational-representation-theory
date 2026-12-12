module

public import CRT.Algebraic.Affine.GraphDeformation
public import CRT.Algebraic.Deformation.Lifting.SharedBoundary

@[expose] public section

namespace Incidence.AffineGraph

open Linearized
open scoped RealInnerProductSpace

noncomputable section

abbrev PortPair := WithLp 2 (ℝ × ℝ)

def portFirst : PortPair →ₗ[ℝ] ℝ :=
  (LinearMap.fst ℝ ℝ ℝ).comp (WithLp.linearEquiv 2 ℝ _).toLinearMap

def repeatPort : ℝ →ₗ[ℝ] PortPair :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp (LinearMap.id.prod LinearMap.id)

def centerBlock : PortPair →ₗ[ℝ] PortPair :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp (portFirst.prod 0)

@[simp] theorem centerBlock_fst (v : PortPair) : (centerBlock v).fst = v.fst := rfl

@[simp] theorem centerBlock_snd (v : PortPair) : (centerBlock v).snd = 0 := rfl

/-- Three leaves share a center. Vertex four is an isolated internal
state and supplies the genuine kernel of the joined system. -/
def branchGraph : Graph (Fin 5) (Fin 3) :=
  ⟨fun _ => 0,fun e => ![1,2,3] e⟩

def branchAction (p : ℝ) (q v : PortPair) : Fin 5 → ℝ := ![v.fst,p,q.fst,q.snd,v.snd]

theorem branch_force (p : ℝ) (q v : PortPair) :
    branchGraph.laplacian (fun _ => 1) (fun _ => 1) (branchAction p q v) =
      ![3*v.fst-p-q.fst-q.snd,p-v.fst,q.fst-v.fst,q.snd-v.fst,0] := by
  funext i
  fin_cases i <;> simp [Graph.laplacian,Graph.incidenceAdjoint,Graph.deltaOver,branchGraph,
    branchAction,Fin.sum_univ_succ]
  ring

theorem port_cross_adjoint (p : ℝ) :
    LinearMap.adjoint (-portFirst) p = WithLp.toLp 2 (-p,0) := by
  let x := LinearMap.adjoint (-portFirst) p
  let y : PortPair := WithLp.toLp 2 (-p,0)
  have h (z : PortPair) : ⟪z,x⟫ = ⟪z,y⟫ := by
    change ⟪z,LinearMap.adjoint (-portFirst) p⟫ = ⟪z,y⟫
    rw [LinearMap.adjoint_inner_right,WithLp.prod_inner_apply]
    change ⟪-z.fst,p⟫ = ⟪z.fst,-p⟫+⟪z.snd,0⟫
    rw [inner_neg_left,inner_neg_right,inner_zero_right,add_zero]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  change ⟪x-y,x-y⟫ = 0
  rw [inner_sub_right,h,sub_self]

theorem pair_cross_adjoint (q : PortPair) :
    LinearMap.adjoint (-(repeatPort.comp portFirst)) q = WithLp.toLp 2 (-q.fst-q.snd,0) := by
  let x := LinearMap.adjoint (-(repeatPort.comp portFirst)) q
  let y : PortPair := WithLp.toLp 2 (-q.fst-q.snd,0)
  have h (z : PortPair) : ⟪z,x⟫ = ⟪z,y⟫ := by
    change ⟪z,LinearMap.adjoint (-(repeatPort.comp portFirst)) q⟫ = ⟪z,y⟫
    rw [LinearMap.adjoint_inner_right,WithLp.prod_inner_apply,WithLp.prod_inner_apply]
    change ⟪-z.fst,q.fst⟫+⟪-z.fst,q.snd⟫ = ⟪z.fst,-q.fst-q.snd⟫+⟪z.snd,0⟫
    simp
    ring
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  change ⟪x-y,x-y⟫ = 0
  rw [inner_sub_right,h,sub_self]

def branchSystem : System ℝ PortPair PortPair (WithLp 2 (ℝ × PortPair)) (WithLp 2 (ℝ × PortPair)) :=
  Schur.system (Schur.externalBlocks LinearMap.id LinearMap.id)
    (Schur.interfaceBlocks (-portFirst) (-(repeatPort.comp portFirst))) (centerBlock+2 • centerBlock)

theorem branch_attains_graph (p f : ℝ) (q g : PortPair) :
    branchSystem.Attains (WithLp.toLp 2 (p,q)) (WithLp.toLp 2 (f,g)) ↔
      ∃ v : PortPair, branchGraph.laplacian (fun _ => 1) (fun _ => 1) (branchAction p q v) =
        ![0,f,g.fst,g.snd,0] := by
  unfold branchSystem
  rw [Schur.shared_attains]
  constructor
  · rintro ⟨v,hv,hf,hg⟩
    rw [port_cross_adjoint,pair_cross_adjoint] at hv
    have he := congrArg WithLp.fst hv
    simp only [WithLp.add_fst,WithLp.zero_fst,WithLp.toLp_fst,two_nsmul,LinearMap.add_apply,centerBlock_fst] at he
    have h₀ := congrArg WithLp.fst hg
    have h₁ := congrArg WithLp.snd hg
    change -v.fst+q.fst = g.fst at h₀
    change -v.fst+q.snd = g.snd at h₁
    change -v.fst+p = f at hf
    refine ⟨v,?_⟩
    rw [branch_force]
    have hz : 3*v.fst-p-q.fst-q.snd = 0 := by linarith
    rw [hz,show p-v.fst = f by linarith,show q.fst-v.fst = g.fst by linarith,
      show q.snd-v.fst = g.snd by linarith]
  · rintro ⟨v,hv⟩
    rw [branch_force] at hv
    have h (i : Fin 5) := congrFun hv i
    refine ⟨v,?_,?_,?_⟩
    · rw [port_cross_adjoint,pair_cross_adjoint]
      apply (WithLp.equiv 2 (ℝ × ℝ)).injective
      apply Prod.ext
      · change (WithLp.toLp 2 (-p,0) + centerBlock v +
          (WithLp.toLp 2 (-q.fst-q.snd,0) + (2 • centerBlock) v)).fst = 0
        simp only [WithLp.add_fst,WithLp.toLp_fst,two_nsmul,LinearMap.add_apply,centerBlock_fst]
        have h₀ : 3*v.fst-p-q.fst-q.snd = 0 := h 0
        linarith
      · change (WithLp.toLp 2 (-p,0) + centerBlock v +
          (WithLp.toLp 2 (-q.fst-q.snd,0) + (2 • centerBlock) v)).snd = 0
        simp [WithLp.add_snd,WithLp.smul_snd]
    · change -v.fst+p = f
      have h₁ : p-v.fst = f := h 1
      linarith
    · apply (WithLp.equiv 2 (ℝ × ℝ)).injective
      apply Prod.ext
      · change -v.fst+q.fst = g.fst
        have h₂ : q.fst-v.fst = g.fst := h 2
        linarith
      · change -v.fst+q.snd = g.snd
        have h₃ : q.snd-v.fst = g.snd := h 3
        linarith

theorem branch_attains_formula (p f : ℝ) (q g : PortPair) :
    branchSystem.Attains (WithLp.toLp 2 (p,q)) (WithLp.toLp 2 (f,g)) ↔
      let c := (p+q.fst+q.snd)/3
      f = p-c ∧ g.fst = q.fst-c ∧ g.snd = q.snd-c := by
  let c := (p+q.fst+q.snd)/3
  change _ ↔ f = p-c ∧ g.fst = q.fst-c ∧ g.snd = q.snd-c
  rw [branch_attains_graph]
  constructor
  · rintro ⟨v,hv⟩
    rw [branch_force] at hv
    have he : 3*v.fst-p-q.fst-q.snd = 0 := congrFun hv (0 : Fin 5)
    have hc : v.fst = c := by dsimp [c]; linarith
    rw [hc] at hv
    exact ⟨(congrFun hv (1 : Fin 5)).symm,
      (congrFun hv (2 : Fin 5)).symm,(congrFun hv (3 : Fin 5)).symm⟩
  · rintro ⟨h₀,h₁,h₂⟩
    refine ⟨WithLp.toLp 2 (c,0),?_⟩
    rw [branch_force]
    change ![3*c-p-q.fst-q.snd,p-c,q.fst-c,q.snd-c,0] = _
    have h : 3*c-p-q.fst-q.snd = 0 := by dsimp [c]; ring
    rw [h,← h₀,← h₁,← h₂]

end

end Incidence.AffineGraph
