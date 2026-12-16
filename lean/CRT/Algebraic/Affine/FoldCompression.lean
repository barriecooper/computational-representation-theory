module

public import CRT.Algebraic.Affine.GraphDeformation
public import CRT.Algebraic.Affine.OperandGraph

/-! # Weighted compression for maps identifying both edges and vertices -/

@[expose] public section

namespace Incidence.AffineGraph.Graph

noncomputable section

variable {V E W F : Type} [Fintype V] [Fintype E] [Fintype W] [Fintype F]
  [DecidableEq V] [DecidableEq W] [DecidableEq F]
  {G : Graph V E} {H : Graph W F} (f : G.Map H)

namespace Map

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
/-- Both endpoint differences pull back. No positivity or surjectivity
is needed to aggregate the conductances of parallel copies. -/
theorem bilinear (w : E → ℝ) (x y : W → ℝ) :
    pairing (pushMass f.edge w) (H.deltaOver x) (H.deltaOver y) =
      pairing w (G.deltaOver (x ∘ f.vertex)) (G.deltaOver (y ∘ f.vertex)) := by
  have commute (u : W → ℝ) : H.deltaOver u ∘ f.edge = G.deltaOver (u ∘ f.vertex) := by
    funext e
    change u (H.target (f.edge e)) - u (H.source (f.edge e)) = _
    rw [f.source, f.target]
    rfl
  rw [pushMass_pairing, commute, commute]

/-- Sum fine mass times signal, then divide by the block mass. Lean's
zero division gives zero on empty blocks. -/
def average (m z : V → ℝ) (a : W) :=
  pushMass f.vertex (m*z) a / pushMass f.vertex m a

omit [Fintype E] [Fintype F] [Fintype W] [DecidableEq V] [DecidableEq F] in
theorem mass_on_image (m : V → ℝ) (hm : ∀ v, 0 < m v) (v : V) :
    0 < pushMass f.vertex m (f.vertex v) := by
  apply (hm v).trans_le
  simpa [pushMass] using Finset.single_le_sum (s := Finset.univ)
    (f := fun u => if f.vertex u = f.vertex v then m u else 0)
    (fun u _ => by split <;> simp [(hm u).le]) (Finset.mem_univ v)

omit [Fintype E] [Fintype F] [Fintype W] [DecidableEq V] [DecidableEq F] in
theorem average_pull (m : V → ℝ) (hm : ∀ v, 0 < m v) (x : W → ℝ) (v : V) :
    f.average m (x ∘ f.vertex) (f.vertex v) = x (f.vertex v) := by
  have eq : pushMass f.vertex (m * (x ∘ f.vertex)) (f.vertex v) =
      x (f.vertex v) * pushMass f.vertex m (f.vertex v) := by
    unfold pushMass
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    by_cases e : f.vertex u = f.vertex v <;> simp [e,mul_comm]
  rw [average, eq, mul_div_cancel_right₀ _ (f.mass_on_image m hm v).ne']

omit [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq F] in
theorem adjoint (m : V → ℝ) (hm : ∀ v, 0 < m v) (x : W → ℝ) (z : V → ℝ) :
    pairing (pushMass f.vertex m) x (f.average m z) = pairing m (x ∘ f.vertex) z := by
  have eq (a : W) :
      (∑ v, if f.vertex v = a then m v * x a * z v else 0) =
      (∑ v, if f.vertex v = a then m v else 0) * x a *
        ((∑ v, if f.vertex v = a then (m*z) v else 0) /
          (∑ v, if f.vertex v = a then m v else 0)) := by
    by_cases h : ∃ v, f.vertex v = a
    · obtain ⟨v,rfl⟩ := h
      have nz := (f.mass_on_image m hm v).ne'
      unfold pushMass at nz
      rw [mul_comm _ (x _),mul_assoc,mul_div_cancel₀ _ nz,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      split <;> simp [mul_left_comm,mul_assoc]
    · push Not at h
      simp [h]
  unfold pairing
  simp_rw [average,pushMass,← eq]
  rw [Finset.sum_comm]
  simp

/-- Exact operator compression, including unused vertices. Test against
one coarse coordinate at a time before dividing by its total mass. -/
theorem compression (m : V → ℝ) (hm : ∀ v, 0 < m v) (w : E → ℝ) (y : W → ℝ) :
    H.laplacian (pushMass f.vertex m) (pushMass f.edge w) y =
      f.average m (G.laplacian m w (y ∘ f.vertex)) := by
  funext a
  let test : W → ℝ := fun b => if b = a then 1 else 0
  have dual := H.adjoint_pairing (fun _ => 1) (pushMass f.edge w)
    (fun _ => one_ne_zero) test (H.deltaOver y)
  rw [f.bilinear, ← G.adjoint_pairing m w (fun v => (hm v).ne')] at dual
  have point (z : W → ℝ) : pairing (fun _ => 1) test z = z a := by
    simp [pairing,test,ite_mul]
  have block (z : V → ℝ) : pairing m (test ∘ f.vertex) z = pushMass f.vertex (m*z) a := by
    unfold pairing pushMass
    apply Finset.sum_congr rfl
    intro v _
    simp [test,mul_ite,ite_mul]
  rw [point,block] at dual
  unfold average laplacian
  rw [← dual]
  simp [incidenceAdjoint]

/-- Compression becomes intertwining precisely when the fine image is
block-constant. No surjectivity is required for this comparison on V. -/
theorem intertwines_iff (m : V → ℝ) (hm : ∀ v, 0 < m v) (w : E → ℝ) (y : W → ℝ) :
    G.laplacian m w (y ∘ f.vertex) =
        H.laplacian (pushMass f.vertex m) (pushMass f.edge w) y ∘ f.vertex ↔
      ∃ z : W → ℝ, G.laplacian m w (y ∘ f.vertex) = z ∘ f.vertex := by
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨z,h⟩
    rw [f.compression m hm,h]
    exact funext fun v => (f.average_pull m hm z v).symm

omit [DecidableEq V] in
theorem rayleigh (m : V → ℝ) (w : E → ℝ) (x : W → ℝ)
    (positive : 0 < pairing (pushMass f.vertex m) x x) :
    H.energy (pushMass f.edge w) x / pairing (pushMass f.vertex m) x x =
      G.energy w (x ∘ f.vertex) / pairing m (x ∘ f.vertex) (x ∘ f.vertex) ∧
    0 < pairing m (x ∘ f.vertex) (x ∘ f.vertex) := by
  rw [pushMass_pairing] at positive ⊢
  exact ⟨congrArg (· / _) (f.bilinear w x x),positive⟩

omit [DecidableEq V] in
/-- Transfer a supplied Poincaré bound by restriction to pulled-back
potentials. Constants are removed using the corresponding mass mean. -/
theorem restrict_gap (m : V → ℝ) (w : E → ℝ) (c : ℝ)
    (gap : ∀ u, pairing m (fun _ => 1) u = 0 → c * pairing m u u ≤ G.energy w u)
    (x : W → ℝ) (zero : pairing (pushMass f.vertex m) (fun _ => 1) x = 0) :
    c * pairing (pushMass f.vertex m) x x ≤ H.energy (pushMass f.edge w) x := by
  rw [pushMass_pairing] at zero ⊢
  exact (gap _ zero).trans_eq (f.bilinear w x x).symm

end Map

/-- One active source and one isolated vertex map to the same vertex. -/
def splitSource : Graph (Option Bool) Unit :=
  ⟨fun _ => some false, fun _ => some true⟩

def collapse : splitSource.Map oneEdge :=
  ⟨fun v => v.getD false, fun _ => (), fun _ => rfl, fun _ => rfl⟩

/-- Even a surjective fold with positive unit weights can fail to intertwine. -/
theorem not_invariant :
    ¬ ∃ z : Bool → ℝ, splitSource.laplacian (fun _ => 1) (fun _ => 1)
      ((fun b : Bool => if b then 1 else 0) ∘ collapse.vertex) = z ∘ collapse.vertex := by
  rintro ⟨z,h⟩
  have e := (congrFun h none).trans (congrFun h (some false)).symm
  simp [laplacian,incidenceAdjoint,splitSource,deltaOver,collapse] at e

end
end Incidence.AffineGraph.Graph

namespace Incidence.RootedPorts

open AffineGraph

variable {V : Type} (P : RootedPorts V)

/-- Forget the path component on both vertex and edge copies. -/
def forestMap : P.forest.Map P.toOperandPorts.graph :=
  ⟨Sigma.fst,Sigma.fst,fun _ => rfl,fun _ => rfl⟩

/-- The general pushforward on either copy family reduces to the fibre sum,
including zero when the vertex or port is unreachable. -/
theorem sum_copies {I : Type} [Fintype I] [DecidableEq I] {C : I → Type}
    [∀ i, Fintype (C i)] (w : (Σ i, C i) → ℝ) (i : I) :
    Graph.pushMass Sigma.fst w i = ∑ p, w ⟨i,p⟩ := by
  rw [Graph.pushMass, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · simp

end Incidence.RootedPorts
