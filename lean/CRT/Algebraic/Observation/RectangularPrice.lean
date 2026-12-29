module

public import CRT.Algebraic.Observation.PortContractions

/-!
# Rectangular Schatten prices for scalar product banks

The mixed congruence is a transpose pairing. Conjugate the first
singular frame before using it on the input. The reverse change
reconstructs a program even when the original ports had kernels.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure.Kernel
open Matrix Module ProjectiveProductPrograms
variable {m n k : ℕ} {q : ℝ} {B : Rect m n}

/-- Existence and lower bound transfer together for the least powered
cost. The two changes of variables need not be inverse on whole ports. -/
theorem activePrice {t : ℝ} (hq : 0 < q)
    (a : IsLeast (costs (active B) k q) t) : IsLeast (prices B k q) t := by
  obtain ⟨U,V,u,v,e⟩ := thin B
  have c : Uᴴᵀᵀ * B * V = spectrum (active B) := by
    conv_lhs => rw [transpose_transpose]
    have z := congrArg (fun M : Rect m n => Uᴴ * M * V) e
    exact z.trans (by
      change Uᴴ * (U * spectrum (active B) * Vᴴ) * V = _
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,u,one_mul,
        Matrix.mul_assoc,v,mul_one])
  have lower (w) (h : w ∈ prices B k q) : t ≤ w := by
    obtain ⟨z,b,r⟩ := cheaper (shortFrame u).2.transposed (shortFrame v).1 hq h
    rw [c] at b
    exact (a.2 b).trans r
  refine ⟨?_,fun w => lower w⟩
  have b : t ∈ prices (spectrum (active B)) k q := a.1
  obtain ⟨z,y,r⟩ := cheaper (shortFrame u).1.transposed (shortFrame v).2 hq b
  rw [transpose_transpose,← e] at y
  exact le_antisymm r (lower z y) ▸ y

/-- Sharp product of p-th powers, p = 2q, over arbitrary-degree
programs for the given rectangular table. Includes repeated singular
values, inactive directions and the zero-saving endpoint. -/
theorem rectangularPrice (B : Rect m n) (hq : 0 < q) (lo : k ≤ B.rank)
    (hi : B.rank ≤ 2*k) :
    IsLeast (prices B k q)
      (pairSum (2*k-B.rank) (fun i => active B i ^ q)^2) :=
  activePrice hq (allMoments (positive B) (decreasing B) hq (by omega) (by omega))

/-- Beyond the saving regime both pure blocks can be zero. -/
theorem freePrice (B : Rect m n) (hq : 0 < q) (a : B.rank ≤ k) :
    IsLeast (prices B k q) 0 := by
  apply activePrice hq
  have f := free (B := spectrum (active B)) (k := k)
    ((spectrum (active B)).rank_le_card_width.trans ((Fintype.card_fin _).le.trans a))
  obtain ⟨p,e,_⟩ := (bank _ _ _).mp f
  have z : moment q (0 : Sq B.rank) = 0 := by
    rw [diagonalMoment _ (fun _ => 0) (by
      intro x
      have u : portMap (0 : Sq B.rank) x = 0 := by
        apply (WithLp.linearEquiv 2 ℂ (Fin B.rank → ℂ)).injective
        change (0 : Sq B.rank) *ᵥ x.ofLp = 0
        exact zero_mulVec _
      simp [u])]
    simp [Real.zero_rpow hq.ne']
  refine ⟨⟨p,_,_,e,by rw [z,zero_mul]⟩,?_⟩
  rintro _ ⟨_,_,_,_,rfl⟩
  unfold moment
  positivity

/-- Above twice the product count even the mixed submatrix fails. -/
theorem emptyPrice (b : 2*k < B.rank) : prices B k q = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨p,A,D,e,_⟩
  have t := ((rectangular A B D).mp ⟨p,e⟩).2.2
  exact b.not_ge (((fromBlocks A B B.transpose D).rank_submatrix_le Sum.inl Sum.inr).trans t)

private theorem opMove {X : Rect m n} {A : Sq m} {δ : ℝ} (x : Short X) (a : Op A δ) :
    Op (X.transpose * A * X) δ := by
  have f {u v : ℕ} {M : Rect u v} (h : ∀ z, ‖M.toEuclideanLin z‖ ≤ ‖z‖) (z : Fin v → ℂ) :
      energy (M *ᵥ z) ≤ energy z := by
    have t := pow_le_pow_left₀ (norm_nonneg _) (h (WithLp.toLp 2 z)) 2
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at t
    exact t
  refine ⟨a.1,fun z => ?_⟩
  rw [← mulVec_mulVec,← mulVec_mulVec]
  exact (f x.2 _).trans ((a.2 _).trans (mul_le_mul_of_nonneg_left (f x.1 z) (sq_nonneg _)))

/-- The operator endpoint for arbitrary rectangular mixed tables.
Indices are zero-based. The set of required pairs is empty at k = rank. -/
theorem rectangularOp (B : Rect m n) {δ P : ℝ} (a : 0 < δ) (b : 0 ≤ P)
    (lo : k ≤ B.rank) (hi : B.rank ≤ 2*k) :
    (∃ (p : TupleProgram (m+n) k Unit) (A : Sq m) (D : Sq n),
      table m n p = fromBlocks A B B.transpose D ∧ Op A δ ∧ Op D P) ↔
      ∀ i j : Fin B.rank, i.val+j.val+1 = 2*k → active B i * active B j ≤ δ*P := by
  rw [← pairedPrice (positive B) (decreasing B) a b (h := 2*k-B.rank) (by omega) (by omega)]
  obtain ⟨U,V,u,v,e⟩ := thin B
  constructor
  · rintro ⟨p,A,D,f,c,d⟩
    obtain ⟨r,g⟩ := portTransport f Uᴴᵀ V
    have t : Uᴴᵀᵀ * B * V = spectrum (active B) := by
      rw [transpose_transpose]
      exact (congrArg (fun M : Rect m n => Uᴴ * M * V) e).trans (by
        change Uᴴ * (U * spectrum (active B) * Vᴴ) * V = _
        rw [← Matrix.mul_assoc,← Matrix.mul_assoc,u,one_mul,Matrix.mul_assoc,v,mul_one])
    rw [t] at g
    exact ⟨_,_,ofProgram (p := r) g,opMove (shortFrame u).2.transposed c,opMove (shortFrame v).1 d⟩
  rintro ⟨A,D,f,c,d⟩
  obtain ⟨p,g,_⟩ := (bank _ _ _).mp f
  obtain ⟨r,t⟩ := portTransport (m := B.rank) (n := B.rank) (p := p) (U := A)
    (V := spectrum (active B)) (W := D) g Uᵀ Vᴴ
  rw [transpose_transpose,← e] at t
  exact ⟨r,_,_,t,opMove (shortFrame u).1.transposed c,opMove (shortFrame v).2 d⟩

end Incidence.Pure.Kernel
