module

public import CRT.Algebraic.Observation.KernelPlane

/-!
# What the fixed mixed pairing conserves

`rankFixed` identifies the nullity of the polar form with the dimension
of a fixed space. `conjugate` tracks the full return operator under
changes of the two ports preserving the mixed block. These identities
are algebraic and make no assertion that wire norms are invariant.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure.Kernel
open Module Matrix
variable {n k : ℕ} {A B D S T : Sq n}

/-- The return map for an invertible mixed table. Both dualizations
are algebraic, with ordinary transpose rather than Hermitian adjoint. -/
def roundTrip (A B D : Sq n) : Sq n := B.transpose⁻¹ * (D * (B⁻¹ * A))

/-- Fixed vectors of the return map, as a linear subspace. -/
def fixed (A B D : Sq n) := LinearMap.ker ((roundTrip A B D).mulVecLin - LinearMap.id)

/-- The upper equation determines the second component uniquely. The
remaining equation is precisely the fixed-point condition. -/
theorem eliminate (b : IsUnit B.det) (w : Fin n ⊕ Fin n → ℂ) :
    block A B D *ᵥ w = 0 ↔
      w ∘ Sum.inr = -(B⁻¹ *ᵥ A *ᵥ (w ∘ Sum.inl)) ∧
      w ∘ Sum.inl ∈ fixed A B D := by
  let x := w ∘ Sum.inl
  let y := w ∘ Sum.inr
  have s : block A B D *ᵥ w = 0 ↔
      A *ᵥ x + B *ᵥ y = 0 ∧ B.transpose *ᵥ x + D *ᵥ y = 0 := by
    rw [block,fromBlocks_mulVec]
    constructor
    · intro h
      exact ⟨funext fun i => congrFun h (.inl i),funext fun i => congrFun h (.inr i)⟩
    · rintro ⟨a,d⟩
      funext i
      cases i with
      | inl i => exact congrFun a i
      | inr i => exact congrFun d i
  have u : x ∈ fixed A B D ↔ roundTrip A B D *ᵥ x = x := by
    rw [fixed,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    rfl
  rw [s]
  change _ ↔ y = -(B⁻¹ *ᵥ A *ᵥ x) ∧ x ∈ fixed A B D
  rw [u]
  have t := Matrix.isUnit_det_transpose B b
  constructor
  · rintro ⟨a,d⟩
    have e : y = -(B⁻¹ *ᵥ A *ᵥ x) := by
      have h := congrArg B⁻¹.mulVec (eq_neg_of_add_eq_zero_right a)
      rwa [mulVec_mulVec,Matrix.nonsing_inv_mul _ b,one_mulVec,mulVec_neg] at h
    rw [e,mulVec_neg,← sub_eq_add_neg,sub_eq_zero] at d
    refine ⟨e,?_⟩
    rw [roundTrip,← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec,← d,
      mulVec_mulVec,Matrix.nonsing_inv_mul _ t,one_mulVec]
  · rintro ⟨e,h⟩
    rw [e,mulVec_neg,mulVec_neg,mulVec_mulVec,Matrix.mul_nonsing_inv _ b,one_mulVec,
      add_neg_cancel,← sub_eq_add_neg,sub_eq_zero]
    have v := congrArg B.transpose.mulVec h
    rw [roundTrip,mulVec_mulVec,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ t,
      Matrix.one_mul,← mulVec_mulVec,← mulVec_mulVec] at v
    exact ⟨rfl,v.symm⟩

/-- Projecting onto the first port is an isomorphism from the actual
polar kernel onto the conserved fixed space. -/
def fixedEquiv (A D : Sq n) (b : IsUnit B.det) :
    LinearMap.ker (block A B D).mulVecLin ≃ₗ[ℂ] fixed A B D := by
  let K := LinearMap.ker (block A B D).mulVecLin
  let f := (LinearMap.funLeft ℂ ℂ (Sum.inl : Fin n → Fin n ⊕ Fin n)).domRestrict K
  let g := f.codRestrict (fixed A B D) fun w =>
    ((eliminate b w.val).mp w.property).2
  apply LinearEquiv.ofBijective g
  constructor
  · intro w z e
    have h : w.val ∘ Sum.inl = z.val ∘ Sum.inl := congrArg Subtype.val e
    have j := ((eliminate b w.val).mp w.property).1
    rw [h,← ((eliminate b z.val).mp z.property).1] at j
    exact Subtype.ext (funext fun i => Sum.rec (fun a => congrFun h a) (fun a => congrFun j a) i)
  · intro x
    let w := Sum.elim x.val (-(B⁻¹ *ᵥ A *ᵥ x.val))
    exact ⟨⟨w,(eliminate b w).mpr ⟨rfl,x.property⟩⟩,rfl⟩

/-- Exact rank identity, with no symmetry assumption on the two pure blocks. -/
theorem rankFixed (A D : Sq n) (b : IsUnit B.det) :
    (block A B D).rank + finrank ℂ (fixed A B D) = n+n := by
  have h := (block A B D).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_sum,Fintype.card_fin,(fixedEquiv A D b).finrank_eq] at h
  exact h

/-- A k-product completion forces a fixed space of dimension at least
twice the saving over an unshared bank. -/
theorem forcedDimension (h : Fits A B D k) (b : IsUnit B.det) :
    2*(n-k) ≤ finrank ℂ (fixed A B D) := by
  have := rankFixed A D b
  have := h.2.2
  omega

private theorem dual (s : IsUnit S.det) (t : IsUnit T.det)
    (e : S.transpose * B * T = B) :
    T * B⁻¹ * S.transpose = B⁻¹ := by
  have f := congrArg Inv.inv e
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev] at f
  calc
    T * B⁻¹ * S.transpose =
        T * (T⁻¹ * (B⁻¹ * S.transpose⁻¹)) * S.transpose := by rw [f]
    _ = B⁻¹ := by
      rw [← Matrix.mul_assoc T,Matrix.mul_nonsing_inv _ t,Matrix.one_mul,Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_transpose S s),Matrix.mul_one]

/-- Congruence by a mixed-pairing stabilizer changes the return map
only by similarity. No unitary hypothesis is needed. For singular B
the totalized inverse is zero, so this identity alone gives no kernel test. -/
theorem conjugate (s : IsUnit S.det) (t : IsUnit T.det)
    (e : S.transpose * B * T = B) :
    roundTrip (S.transpose * A * S) B (T.transpose * D * T) =
      S⁻¹ * roundTrip A B D * S := by
  have e' : T.transpose * B.transpose * S = B.transpose := by
    simpa only [transpose_mul,transpose_transpose,← Matrix.mul_assoc] using congrArg transpose e
  have h := dual s t e
  have g := dual t s e'
  have v : S * roundTrip (S.transpose * A * S) B (T.transpose * D * T) =
      roundTrip A B D * S := by
    unfold roundTrip
    simp only [← Matrix.mul_assoc]
    rw [g]
    have c : B.transpose⁻¹ * D * T * B⁻¹ * S.transpose = B.transpose⁻¹ * D * B⁻¹ := by
      rw [Matrix.mul_assoc _ T,Matrix.mul_assoc _ (T * B⁻¹),h]
    rw [c]
  rw [Matrix.mul_assoc S⁻¹,← v,← Matrix.mul_assoc S⁻¹,Matrix.nonsing_inv_mul _ s,Matrix.one_mul]

open ProjectiveProductPrograms

/-- Linear substitutions on the two ports preserve feasibility at the
same product budget. This includes taking a rectangular restriction or
padding back by zero. No assertion about entry costs is implicit. -/
theorem portTransport {m u v : ℕ} {U : Sq m} {V : Rect m n} {W : Sq n}
    {p : TupleProgram (m+n) k Unit} (eq : table m n p = fromBlocks U V V.transpose W)
    (X : Rect m u) (Y : Rect n v) :
    ∃ q : TupleProgram (u+v) k Unit, table u v q =
      fromBlocks (X.transpose * U * X) (X.transpose * V * Y)
        (X.transpose * V * Y).transpose (Y.transpose * W * Y) := by
  obtain ⟨su,sw,h⟩ := (rectangular U V W).mp ⟨p,eq⟩
  apply (rectangular _ _ _).mpr
  refine ⟨?_,?_,?_⟩
  · change (X.transpose * U * X).transpose = _
    rw [transpose_mul,transpose_mul,transpose_transpose,su.eq,Matrix.mul_assoc]
  · change (Y.transpose * W * Y).transpose = _
    rw [transpose_mul,transpose_mul,transpose_transpose,sw.eq,Matrix.mul_assoc]
  have r := (rank_mul_le_left
    (fromBlocks X.transpose 0 0 Y.transpose * fromBlocks U V V.transpose W)
    (fromBlocks X 0 0 Y)).trans ((rank_mul_le_right _ _).trans h)
  simpa only [fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,
    transpose_mul,transpose_transpose,Matrix.mul_assoc] using r

/-- Every choice of a nonsingular mixed compression forces a fixed
subspace in that compression. Its dimension need not equal the nullity
of the full rectangular block. -/
theorem compressedDimension {m r : ℕ} {U : Sq m} {V : Rect m n} {W : Sq n}
    {p : TupleProgram (m+n) k Unit} (eq : table m n p = fromBlocks U V V.transpose W)
    (X : Rect m r) (Y : Rect n r) (b : IsUnit (X.transpose * V * Y).det) :
    2*(r-k) ≤ finrank ℂ (fixed (X.transpose * U * X) (X.transpose * V * Y)
      (Y.transpose * W * Y)) :=
  forcedDimension ((rectangular _ _ _).mp (portTransport eq X Y)) b

end Incidence.Pure.Kernel
