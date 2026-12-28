module

public import CRT.Algebraic.Observation.ObserverComposition
public import CRT.Algebraic.Observation.PairCompletion

/-!
# Sharing products across independent chart subspaces

A product can carry one independent pair of linear forms per chart.
Only the output mixing matrix must be common. For scalar data the
mixing coefficients can always be absorbed into the first factors.
-/

@[expose] public section
noncomputable section
namespace Incidence.Radial
open MvPolynomial MELMultivariateFiltration ProductWitnessTangent
variable {C I : Type} {n k m : ℕ}

/-- Scalar traces have a length-k sum presentation with no readout
coefficients left to synchronize. -/
theorem scalarSum (v : I → Fin n → ℂ) (y : I → ℂ) :
    Scalar v y k ↔ ∃ u : Fin k → I → ℂ, (∀ l, Atom v (u l)) ∧
      ∀ j, ∑ l, u l j = y j := by
  rw [Scalar,dictionary]
  constructor
  · rintro ⟨u,h,b⟩
    obtain ⟨a,e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
      (b (Submodule.subset_span (Set.mem_range_self (0 : Fin 1))))
    refine ⟨fun l => a l • u l,?_,fun j => by simpa [Finset.sum_apply] using congrFun e j⟩
    intro l
    obtain ⟨p,q,hp,hq,r⟩ := h l
    refine ⟨MvPolynomial.C (a l) * p,q,hp.C_mul _,hq,fun j => ?_⟩
    rw [map_mul,eval_C,mul_assoc,r]
    rfl
  · rintro ⟨u,h,e⟩
    refine ⟨u,h,Submodule.span_le.mpr ?_⟩
    rintro _ ⟨i,rfl⟩
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
    exact ⟨fun _ => 1,by funext j; simpa [Finset.sum_apply] using e j⟩

variable [Fintype C] (v : C → I → Fin n → ℂ)
  (P : C → (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))

/-- The chart label is recoverable linearly in the sense of coordinate
blocks. The program is never given the label as an input. -/
def Blocks := (∀ c j, P c (v c j) = v c j) ∧ ∀ c d, c ≠ d → ∀ j, P c (v d j) = 0

private theorem mergeForms (h : Blocks v P) (p : C → Polynomials n)
    (hp : ∀ c, (p c).IsHomogeneous 1) :
    ∃ f : Polynomials n, f.IsHomogeneous 1 ∧
      ∀ c j, eval (v c j) f = eval (v c j) (p c) := by
  let L (c : C) : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun x => eval (P c x) (p c)
      map_add' := fun x y => by rw [map_add,eval_linear_add (hp c)]
      map_smul' := fun a x => by rw [map_smul,(hp c).eval_smul]; simp }
  refine ⟨polynomialOfLinear (∑ c, L c),polynomialOfLinear_homogeneous _,?_⟩
  intro c j
  rw [eval_polynomialOfLinear,LinearMap.sum_apply,Finset.sum_eq_single c]
  · change eval (P c (v c j)) (p c) = _
    rw [h.1]
  · intro d _ ne
    change eval (P d (v c j)) (p d) = _
    rw [h.2 d c ne,eval_linear_zero (hp d)]
  · simp

/-- One product can serve all blocks without a selector or an extra
multiplication. Cross terms are off the promised union. -/
theorem mergeAtom (h : Blocks v P) (u : C → I → ℂ) (a : ∀ c, Atom (v c) (u c)) :
    Atom (fun x : C × I => v x.1 x.2) (fun x => u x.1 x.2) := by
  choose p q hp hq e using a
  obtain ⟨f,hf,r⟩ := mergeForms v P h p hp
  obtain ⟨g,hg,s⟩ := mergeForms v P h q hq
  exact ⟨f,g,hf,hg,fun x => by rw [r,s,e]⟩

/-- Exact simultaneous gluing test. Only the mixing coefficients depend
on output and register alone. The product traces may vary by block. -/
theorem glue (h : Blocks v P) (f : Fin m → C → I → ℂ) :
    Buys (fun x : C × I => v x.1 x.2) (fun i x => f i x.1 x.2) k ↔
      ∃ a : Fin m → Fin k → ℂ, ∀ c, ∃ u : Fin k → I → ℂ,
        (∀ l, Atom (v c) (u l)) ∧ ∀ i j, ∑ l, a i l * u l j = f i c j := by
  rw [dictionary]
  constructor
  · rintro ⟨u,hu,b⟩
    have e (i : Fin m) : ∃ a : Fin k → ℂ, ∑ l, a l • u l = fun x => f i x.1 x.2 :=
      (Submodule.mem_span_range_iff_exists_fun ℂ).mp
        (b (Submodule.subset_span (Set.mem_range_self i)))
    choose a ha using e
    refine ⟨a,fun c => ⟨fun l j => u l (c,j),?_,?_⟩⟩
    · intro l
      obtain ⟨p,q,hp,hq,r⟩ := hu l
      exact ⟨p,q,hp,hq,fun j => r (c,j)⟩
    · intro i j
      simpa [Finset.sum_apply] using congrFun (ha i) (c,j)
  · rintro ⟨a,b⟩
    choose u hu e using b
    refine ⟨fun l x => u x.1 l x.2,fun l => mergeAtom v P h _ (fun c => hu c l),
      Submodule.span_le.mpr ?_⟩
    rintro _ ⟨i,rfl⟩
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
    exact ⟨a i,by funext x; simpa [Finset.sum_apply] using e x.1 i x.2⟩

/-- On independent blocks the scalar global budget is exactly the
maximum local budget. Neither side includes a dispatch operation. -/
theorem scalarGlue (h : Blocks v P) (f : C → I → ℂ) :
    Scalar (fun x : C × I => v x.1 x.2) (fun x => f x.1 x.2) k ↔
      ∀ c, Scalar (v c) (f c) k := by
  constructor
  · intro b c
    exact restrict b (fun j => (c,j))
  · intro b
    choose u hu e using fun c => (scalarSum _ _).mp (b c)
    exact (scalarSum _ _).mpr ⟨fun l x => u x.1 l x.2,
      fun l => mergeAtom v P h _ (fun c => hu c l),fun x => e x.1 x.2⟩

end Incidence.Radial
