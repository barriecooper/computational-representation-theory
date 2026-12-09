module

public import CRT.Transformations.PolynomialLift
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

@[expose] public section

namespace Incidence.PolynomialLift.Block

open MvPolynomial
open scoped BigOperators Matrix

variable {n : ℕ}
noncomputable section

inductive Pivot where
  | reciprocal
  | inverse
  deriving DecidableEq

abbrev Internal (size : Fin n → ℕ) := Sigma fun i => Fin (size i)
abbrev Input (size : Fin n → ℕ) := Option (Internal size)
abbrev Aux (size : Fin n → ℕ) (pivot : Fin n → Pivot) :=
  Sigma fun i => match pivot i with
    | .reciprocal => Unit
    | .inverse => Fin (size i) × Fin (size i)
abbrev Ambient (size : Fin n → ℕ) (pivot : Fin n → Pivot) := Input size ⊕ Aux size pivot

/-- Each residual row is supported on the input, its own block, and its declared parents. -/
structure System (size : Fin n → ℕ) where
  parents : Fin n → Finset (Fin n)
  earlier : ∀ i j, j ∈ parents i → j < i
  residual : (i : Fin n) → Fin (size i) → Poly (Input size)
  support : ∀ i a j b, some (⟨j, b⟩ : Internal size) ∈ (residual i a).vars →
    j = i ∨ j ∈ parents i

variable {size : Fin n → ℕ} {pivot : Fin n → Pivot}

instance auxFintype (i : Fin n) : Fintype (match pivot i with
    | .reciprocal => Unit
    | .inverse => Fin (size i) × Fin (size i)) := by
  cases pivot i <;> infer_instance

def embed : Poly (Input size) →ₐ[ℂ] Poly (Ambient size pivot) := rename Sum.inl

def jacobian (S : System size) (i j : Fin n) :
    Matrix (Fin (size i)) (Fin (size j)) (Poly (Input size)) :=
  fun a b => pderiv (some ⟨j, b⟩) (S.residual i a)

theorem jacobian_zero (S : System size) {i j : Fin n}
    (hne : j ≠ i) (hp : j ∉ S.parents i) : jacobian S i j = 0 := by
  apply Matrix.ext
  intro a b
  exact pderiv_eq_zero_of_notMem_vars fun h => (S.support i a j b h).elim hne hp

theorem jacobian_zero_above (S : System size) {i j : Fin n} (h : i < j) :
    jacobian S i j = 0 :=
  jacobian_zero S h.ne' (fun hp => (S.earlier i j hp).not_gt h)

def J (S : System size) (i j : Fin n) :
    Matrix (Fin (size i)) (Fin (size j)) (Poly (Ambient size pivot)) :=
  (jacobian S i j).map embed

def xPartial (S : System size) (i : Fin n) (a : Fin (size i)) :
    Poly (Ambient size pivot) := embed (pderiv none (S.residual i a))

def R (i : Fin n) (h : pivot i = .reciprocal) : Poly (Ambient size pivot) :=
  X (.inr ⟨i, cast (by rw [h]) ()⟩)

def B (i : Fin n) (h : pivot i = .inverse) :
    Matrix (Fin (size i)) (Fin (size i)) (Poly (Ambient size pivot)) :=
  fun a b => X (.inr ⟨i, cast (by rw [h]) (a, b)⟩)

def solve (S : System size) (i : Fin n) (w : Fin (size i) → Poly (Ambient size pivot)) :
    Fin (size i) → Poly (Ambient size pivot) :=
  match h : pivot i with
  | .reciprocal => (-R (size := size) i h) • ((J S i i).adjugate *ᵥ w)
  | .inverse => -(B i h *ᵥ w)

def velocity (S : System size) (pivot : Fin n → Pivot) (i : Fin n) :
    Fin (size i) → Poly (Ambient size pivot) :=
  solve S i (fun a => xPartial S i a +
    ∑ j ∈ (S.parents i).attach, ((J S i j.val) *ᵥ velocity S pivot j.val) a)
termination_by i.val
decreasing_by exact S.earlier i j.val j.property

def forcing (S : System size) (pivot : Fin n → Pivot) (i : Fin n) (a : Fin (size i)) :
    Poly (Ambient size pivot) :=
  xPartial S i a + ∑ j ∈ S.parents i, ((J S i j) *ᵥ velocity S pivot j) a

theorem velocity_eq (S : System size) (pivot : Fin n → Pivot) (i : Fin n) :
    velocity S pivot i = solve S i (forcing S pivot i) := by
  rw [velocity]
  congr 1
  funext a
  unfold forcing
  exact congrArg (xPartial S i a + ·)
    (Finset.sum_attach (S.parents i) (fun j => ((J S i j) *ᵥ velocity S pivot j) a))

def slope (V : (i : Fin n) → Fin (size i) → Poly (Ambient size pivot))
    (p : Poly (Input size)) : Poly (Ambient size pivot) :=
  embed (pderiv none p) + ∑ j : Internal size, V j.1 j.2 * embed (pderiv (some j) p)

def field (V : (i : Fin n) → Fin (size i) → Poly (Ambient size pivot))
    (A : Aux size pivot → Poly (Ambient size pivot)) :
    Ambient size pivot → Poly (Ambient size pivot) :=
  Sum.elim (Option.elim · 1 (fun j => V j.1 j.2)) A

theorem directional_embed (V : (i : Fin n) → Fin (size i) → Poly (Ambient size pivot))
    (A : Aux size pivot → Poly (Ambient size pivot)) (p : Poly (Input size)) :
    directional (field V A) (embed p) = slope V p := by
  classical
  have outside (j : Aux size pivot) : pderiv (Sum.inr j) (embed p) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro h
    obtain ⟨i, _, hi⟩ := mem_vars_rename Sum.inl p h
    cases hi
  rw [directional_eq_sum, Fintype.sum_sum_type, Fintype.sum_option]
  simp only [outside, mul_zero, Finset.sum_const_zero, add_zero]
  simp [field, slope, embed, pderiv_rename Sum.inl_injective]

theorem directional_residual (S : System size) (pivot : Fin n → Pivot)
    (A : Aux size pivot → Poly (Ambient size pivot)) (i : Fin n) (a : Fin (size i)) :
    directional (field (velocity S pivot) A) (embed (S.residual i a)) =
      forcing S pivot i a + (J S i i *ᵥ velocity S pivot i) a := by
  classical
  rw [directional_embed]
  unfold slope forcing
  rw [Fintype.sum_sigma' (fun j b => velocity S pivot j b *
    embed (pderiv (some ⟨j, b⟩) (S.residual i a)))]
  simp only [Matrix.mulVec, dotProduct, J, jacobian, Matrix.map_apply, xPartial]
  simp_rw [mul_comm (velocity S pivot _ _)]
  let f (j : Fin n) := ∑ b : Fin (size j),
    (embed (pivot := pivot) (pderiv (some ⟨j, b⟩) (S.residual i a))) * velocity S pivot j b
  change _ + ∑ j, f j = _ + (∑ j ∈ S.parents i, f j) + f i
  rw [add_assoc, add_comm (∑ j ∈ S.parents i, f j), ← Finset.sum_insert
    (f := f) (fun h => (S.earlier i i h).false)]
  congr 1
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  simp only [Finset.mem_insert, not_or] at hj
  apply Finset.sum_eq_zero
  intro b _
  have hz := congr_fun (congr_fun (jacobian_zero S hj.1 hj.2) a) b
  change pderiv (some ⟨j, b⟩) (S.residual i a) = 0 at hz
  simp [hz]


def delta (S : System size) (i : Fin n) : Poly (Input size) := (jacobian S i i).det

theorem det_J (S : System size) (i : Fin n) :
    (J (pivot := pivot) S i i).det = embed (delta S i) :=
  (RingHom.map_det embed.toRingHom (jacobian S i i)).symm

def H (S : System size) (pivot : Fin n → Pivot) (i : Fin n) :=
  slope (velocity S pivot) (delta S i)

def K (S : System size) (pivot : Fin n → Pivot) (i : Fin n) :
    Matrix (Fin (size i)) (Fin (size i)) (Poly (Ambient size pivot)) :=
  fun a b => slope (velocity S pivot) (jacobian S i i a b)

def lift (S : System size) (pivot : Fin n → Pivot) : Ambient size pivot → Poly (Ambient size pivot) :=
  field (velocity S pivot) fun ⟨i, c⟩ =>
    match h : pivot i with
    | .reciprocal => -(R i h ^ 2) * H S pivot i
    | .inverse =>
      let ab : Fin (size i) × Fin (size i) := cast (by rw [h]) c
      (-(B i h * K S pivot i * B i h) :
        Matrix (Fin (size i)) (Fin (size i)) (Poly (Ambient size pivot))) ab.1 ab.2

def C (S : System size) (i : Fin n) (h : pivot i = .reciprocal) :=
  R i h * embed (delta S i) - 1

def E (S : System size) (i : Fin n) (h : pivot i = .inverse) :=
  B i h * J S i i - 1

theorem reciprocal_velocity (S : System size) (i : Fin n) (h : pivot i = .reciprocal) :
    velocity S pivot i = (-R (size := size) i h) • ((J S i i).adjugate *ᵥ forcing S pivot i) := by
  rw [velocity_eq, solve]
  split
  · rfl
  · rename_i he
    exact (Pivot.noConfusion (h.symm.trans he))

theorem inverse_velocity (S : System size) (i : Fin n) (h : pivot i = .inverse) :
    velocity S pivot i = -(B i h *ᵥ forcing S pivot i) := by
  rw [velocity_eq, solve]
  split
  · rename_i he
    exact (Pivot.noConfusion (he.symm.trans h))
  · rfl

theorem reciprocal_residual (S : System size) (i : Fin n) (h : pivot i = .reciprocal)
    (a : Fin (size i)) :
    directional (lift S pivot) (embed (S.residual i a)) = -C S i h * forcing S pivot i a := by
  unfold lift
  rw [directional_residual]
  conv_lhs => arg 2; rw [reciprocal_velocity S i h]
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
    Matrix.smul_mulVec, Matrix.one_mulVec, det_J]
  simp only [Pi.smul_apply, smul_eq_mul, C]
  ring

theorem inverse_residual (S : System size) (i : Fin n) (h : pivot i = .inverse)
    (a : Fin (size i)) :
    directional (lift S pivot) (embed (S.residual i a)) =
      ((1 - J S i i * B i h) *ᵥ forcing S pivot i) a := by
  unfold lift
  rw [directional_residual]
  conv_lhs => arg 2; rw [inverse_velocity S i h]
  rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  simp [sub_eq_add_neg]

theorem directional_R (S : System size) (i : Fin n) (h : pivot i = .reciprocal) :
    directional (lift S pivot) (R i h) = -(R i h ^ 2) * H S pivot i := by
  simp only [R, directional_X, lift, field, Sum.elim_inr]
  split
  · rfl
  · rename_i he
    exact (Pivot.noConfusion (h.symm.trans he))

theorem directional_B (S : System size) (i : Fin n) (h : pivot i = .inverse) :
    (B i h).map (directional (lift S pivot)) = -(B i h * K S pivot i * B i h) := by
  apply Matrix.ext
  intro a b
  simp only [Matrix.map_apply, B, directional_X, lift, field, Sum.elim_inr]
  split
  · rename_i he
    exact (Pivot.noConfusion (he.symm.trans h))
  · simp only [cast_cast, cast_eq]

theorem reciprocal_defect (S : System size) (i : Fin n) (h : pivot i = .reciprocal) :
    directional (lift S pivot) (C S i h) = -R i h * H S pivot i * C S i h := by
  unfold C
  rw [map_sub, Derivation.map_one_eq_zero, sub_zero, directional_mul, directional_R]
  rw [show directional (lift S pivot) (embed (delta S i)) = H S pivot i from
    directional_embed ..]
  ring

theorem inverse_defect (S : System size) (i : Fin n) (h : pivot i = .inverse) :
    (E S i h).map (directional (lift S pivot)) = -(B i h * K S pivot i) * E S i h := by
  classical
  let D := directional (lift S pivot)
  have hJ : (J (pivot := pivot) S i i).map D = K S pivot i := by
    apply Matrix.ext
    intro a b
    exact directional_embed ..
  have hI : (1 : Matrix (Fin (size i)) (Fin (size i)) (Poly (Ambient size pivot))).map D = 0 := by
    apply Matrix.ext
    intro a b
    by_cases hab : a = b <;> simp [D, hab, Derivation.map_one_eq_zero]
  have hsub : (E S i h).map D = (B i h * J S i i).map D -
      (1 : Matrix (Fin (size i)) (Fin (size i)) (Poly (Ambient size pivot))).map D := by
    apply Matrix.ext
    intro a b
    exact map_sub D _ _
  change (E S i h).map D = _
  rw [hsub, hI, sub_zero, directional_matrix_mul, directional_B, hJ]
  rw [E, neg_mul, mul_sub, mul_one, sub_neg_eq_add, neg_mul, Matrix.mul_assoc]

theorem eval_reciprocal_residual (S : System size) (i : Fin n) (h : pivot i = .reciprocal)
    (z : Ambient size pivot → ℂ) (hz : eval z (C S i h) = 0) (a : Fin (size i)) :
    eval z (directional (lift S pivot) (embed (S.residual i a))) = 0 := by
  rw [reciprocal_residual S i h]
  simp [hz]

theorem eval_inverse_residual (S : System size) (i : Fin n) (h : pivot i = .inverse)
    (z : Ambient size pivot → ℂ) (hz : (E S i h).map (eval z) = 0) (a : Fin (size i)) :
    eval z (directional (lift S pivot) (embed (S.residual i a))) = 0 := by
  classical
  let e := eval z
  change e.mapMatrix (E S i h) = 0 at hz
  rw [E, map_sub, map_mul, map_one, sub_eq_zero] at hz
  have hr := mul_eq_one_comm.mp hz
  rw [inverse_residual S i h, RingHom.map_mulVec]
  change (e.mapMatrix (1 - J S i i * B i h) *ᵥ _) a = _
  rw [map_sub, map_one, map_mul, hr, sub_self, Matrix.zero_mulVec]
  rfl


end

end Incidence.PolynomialLift.Block
