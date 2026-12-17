module

public import CRT.Representations.Morphisms.SignedJoin
public import CRT.Representations.Morphisms.PortAction

/-! # Rows of linear combinations of whole substitutions -/

@[expose] public section
noncomputable section
namespace Incidence.RootedPorts
open Tables
variable {V W k : Type} [Field k] {P : RootedPorts V} {Q : RootedPorts W}

abbrev Rows (V W k : Type) [Field k] := V → W →₀ k

def rows (P : RootedPorts V) (Q : RootedPorts W) :
    (Substitution P Q →₀ k) →ₗ[k] Rows V W k :=
  LinearMap.pi fun v => send fun f => f.vertex v

def linearize (P : RootedPorts V) (Q : RootedPorts W) :=
  Finsupp.linearCombination k (fun f : Substitution P Q => pull (k := k) f)

def operator (r : Rows V W k) : (W → k) →ₗ[k] (V → k) :=
  LinearMap.pi fun v => Finsupp.linearCombination k (fun w => LinearMap.proj w) (r v)

theorem operator_rows (m : Substitution P Q →₀ k) :
    operator (rows P Q m) = linearize (k := k) P Q m := by
  apply LinearMap.ext
  intro x
  funext v
  induction m using Finsupp.induction_linear with
  | zero => simp [operator]
  | add a b u t => simp [operator] at u t ⊢; rw [u,t]
  | single f c => simp [operator,rows,send,linearize,pull]

open scoped Classical in
theorem entry (r : Rows V W k) (v : V) (w : W) :
    operator r (Pi.single w 1) v = r v w := by
  change Finsupp.linearCombination k (fun u => LinearMap.proj u) (r v) (Pi.single w 1) = _
  rw [Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.sum_apply,
    Finset.sum_eq_single w]
  · simp
  · intro u _ n
    simp [n]
  · intro h
    simp [Finsupp.notMem_support_iff.mp h]

theorem operator_injective : Function.Injective (operator (V := V) (W := W) (k := k)) := by
  intro r s e
  ext v w
  rw [← entry,← entry,e]

theorem operator_onto [Finite W] (b : (W → k) →ₗ[k] (V → k)) :
    ∃ r, operator r = b := by
  classical
  let := Fintype.ofFinite W
  let r : Rows V W k := fun v =>
    Finsupp.equivFunOnFinite.symm fun w => b (Pi.single w 1) v
  refine ⟨r,?_⟩
  apply LinearMap.ext
  intro x
  funext v
  have e : ∑ w, x w • (Pi.single w 1 : W → k) = x := by
    refine Eq.trans ?_ (Finset.univ_sum_single x)
    apply Finset.sum_congr rfl
    intro w _
    funext z
    by_cases h : z = w
    · subst z; simp
    · simp [h]
  conv_lhs => rw [← e]
  conv_rhs => rw [← e]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,entry]
  rfl

def InSpan (P : RootedPorts V) (Q : RootedPorts W) (b : (W → k) →ₗ[k] (V → k)) :=
  b ∈ Submodule.span k (Set.range (fun f : Substitution P Q => pull (k := k) f))

theorem span_iff (r : Rows V W k) :
    InSpan P Q (operator r) ↔ r ∈ LinearMap.range (rows P Q) := by
  unfold InSpan
  rw [← Finsupp.range_linearCombination]
  constructor
  · rintro ⟨m,e⟩
    exact ⟨m,operator_injective ((operator_rows m).trans e)⟩
  · rintro ⟨m,rfl⟩
    exact ⟨m,(operator_rows m).symm⟩

variable (m : Substitution P Q →₀ k)

theorem rows_mass (v : V) : mass (rows P Q m v) = mass m := mass_send _ _

theorem rows_extend (v : V) (w : W) (h : rows P Q m v w ≠ 0) :
    ∃ f : Substitution P Q, f.vertex v = w := supported _ _ _ h

theorem rows_arity (v : V) (w : W) (h : rows P Q m v w ≠ 0) :
    P.arity v = Q.arity w := by
  obtain ⟨f,rfl⟩ := rows_extend m v w h
  exact f.arity v

theorem rows_output (e : P.outputCount = Q.outputCount) (j : Fin P.outputCount) :
    rows P Q m (P.output j) = Finsupp.single (Q.output (Fin.cast e j)) (mass m) := by
  rw [← constant]
  exact congrArg (fun g => send g m) (funext fun f : Substitution P Q => (f.output j).symm)

theorem linear_output (e : P.outputCount = Q.outputCount) (j : Fin P.outputCount) (x : W → k) :
    linearize P Q m x (P.output j) = mass m * x (Q.output (Fin.cast e j)) := by
  rw [← operator_rows]
  simp [operator,rows_output m e]

theorem boundary_iff (e : P.outputCount = Q.outputCount) :
    Boundary P Q (linearize P Q m) ↔ P.outputCount = 0 ∨ mass m = 1 := by
  constructor
  · rintro ⟨_,h⟩
    by_cases z : P.outputCount = 0
    · exact .inl z
    right
    have a := h ⟨0,Nat.pos_of_ne_zero z⟩ (fun _ => 1)
    rwa [linear_output m e,mul_one] at a
  · rintro (z|z)
    · exact ⟨e,fun j => by have := j.isLt; omega⟩
    · exact ⟨e,fun j x => by rw [linear_output m e,z,one_mul]⟩

theorem span_port {b : (W → k) →ₗ[k] (V → k)} (h : InSpan P Q b) (n : ℕ) (x : W → k) :
    b (port Q n x) = port P n (b x) := by
  induction h using Submodule.span_induction with
  | mem b e => obtain ⟨f,rfl⟩ := e; exact pull_port f n x
  | zero => simp
  | add _ _ _ _ a b => simp [a,b]
  | smul _ _ _ a => simp [a]

theorem empty_rows (e : IsEmpty (Substitution P Q)) : rows P Q m = 0 := by
  have a : m = 0 := by ext f; exact isEmptyElim f
  rw [a,map_zero]

theorem incompatible (n : P.outputCount ≠ Q.outputCount) : IsEmpty (Substitution P Q) :=
  ⟨fun f => n f.count⟩

end Incidence.RootedPorts
