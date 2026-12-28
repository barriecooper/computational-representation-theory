module

public import CRT.Algebraic.Observation.MonitorPairs

/-!
# Buying the low plane without recoding

For a paired harness keep the mixed block equal to the identity.
One triangular modification of the pure swap leaves half a port
in the low graph. The midpoint obstruction then prices every strict
improvement down to the spectral floor.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure.Monitor
open Module Matrix
variable {n k : ℕ} {a b r : ℝ}

private def idx (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (n+n) := finSumFinEquiv

private def exchange (C : Sq n) : Sq (n+n) :=
  reindex (idx n) (idx n) (fromBlocks (0 : Sq n) 1 1 C)

private theorem symmetric {C : Sq n} (c : C.transpose = C) : (exchange C).IsSymm := by
  apply Matrix.ext
  intro i j
  obtain ⟨i,rfl⟩ := (idx n).surjective i
  obtain ⟨j,rfl⟩ := (idx n).surjective j
  cases i <;> cases j <;> simp [exchange,Matrix.one_apply,eq_comm]
  rename_i i j
  exact congrArg (fun M : Sq n => M j i) c

private theorem act (C : Sq n) (x : Fin (n+n) → ℂ) (i : Fin n ⊕ Fin n) :
    (exchange C *ᵥ x) (idx n i) =
      Sum.elim (x ∘ idx n ∘ Sum.inr)
        (x ∘ idx n ∘ Sum.inl + C *ᵥ (x ∘ idx n ∘ Sum.inr)) i := by
  let M := fromBlocks (0 : Sq n) 1 1 C
  have h : (exchange C *ᵥ x) (idx n i) = (M *ᵥ (x ∘ idx n)) i := by
    unfold mulVec dotProduct
    rw [← Equiv.sum_comp (idx n) (fun j => exchange C (idx n i) j * x j)]
    apply Finset.sum_congr rfl
    intro i _
    simp [exchange,M]
  rw [h]
  cases i <;> simp [M,fromBlocks_mulVec,Function.comp]
  rfl

private abbrev full (n : ℕ) :=
  block (exchange (1 : Sq n)) 1 (exchange (0 : Sq n))

private def feed (v : Fin n → ℂ) : Fin (n+n) ⊕ Fin (n+n) → ℂ :=
  Sum.elim (Sum.elim v 0 ∘ (idx n).symm) (Sum.elim 0 (-v) ∘ (idx n).symm)

private theorem fitsHalf (d : 3*n ≤ 2*k) :
    Fits (exchange (1 : Sq n)) 1 (exchange (0 : Sq n)) k := by
  refine ⟨symmetric transpose_one,symmetric transpose_zero,?_⟩
  let K := LinearMap.ker (full n).mulVecLin
  have h (v : Fin n → ℂ) : feed v ∈ K := by
    change full n *ᵥ feed v = 0
    rw [full,block,fromBlocks_mulVec,transpose_one,one_mulVec,one_mulVec]
    funext i
    rcases i with i|i <;> obtain ⟨i,rfl⟩ := (idx n).surjective i <;>
      cases i <;> simp [act,feed,Function.comp]
  let T : (Fin n → ℂ) →ₗ[ℂ] K :=
    { toFun := fun v => ⟨feed v,h v⟩
      map_add' := by
        intro u v
        apply Subtype.ext
        funext i
        rcases i with i|i <;> obtain ⟨i,rfl⟩ := (idx n).surjective i <;>
          cases i <;> simp [feed,add_comm]
      map_smul' := by
        intro c u
        apply Subtype.ext
        funext i
        rcases i with i|i <;> obtain ⟨i,rfl⟩ := (idx n).surjective i <;>
          cases i <;> simp [feed] }
  have inj : Function.Injective T := by
    intro u v e
    funext i
    have q : feed u (.inl (idx n (.inl i))) = feed v (.inl (idx n (.inl i))) :=
      congrFun (congrArg Subtype.val e) (.inl (idx n (.inl i)))
    simpa [feed] using q
  have e := LinearMap.finrank_le_finrank_of_injective inj
  have r := (full n).mulVecLin.finrank_range_add_finrank_ker
  change (full n).rank + finrank ℂ K = _ at r
  change (full n).rank ≤ _
  simp only [Module.finrank_pi,Fintype.card_sum,Fintype.card_fin] at e r
  omega

private theorem low {x y : Fin (n+n) → ℂ} (e : full n *ᵥ Sum.elim x y = 0) :
    y = quarter n *ᵥ x := by
  rw [full,block,fromBlocks_mulVec,transpose_one,one_mulVec,one_mulVec] at e
  have a : exchange (1 : Sq n) *ᵥ x + y = 0 := funext fun i => congrFun e (.inl i)
  have b : x + exchange (0 : Sq n) *ᵥ y = 0 := funext fun i => congrFun e (.inr i)
  funext i
  obtain ⟨i,rfl⟩ := (idx n).surjective i
  have eq (j : Fin n) : y (idx n (.inl j)) = 0 ∧ x (idx n (.inr j)) = 0 ∧
      y (idx n (.inr j)) = -x (idx n (.inl j)) := by
    have u := congrFun a (idx n (.inl j))
    have v := congrFun a (idx n (.inr j))
    have w := congrFun b (idx n (.inl j))
    simp only [Pi.add_apply,act,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,
      one_mulVec,Pi.zero_apply] at u v w
    have z : x (idx n (.inr j)) = 0 := by linear_combination v-w
    exact ⟨by simpa only [z,zero_add] using u,z,eq_neg_of_add_eq_zero_right w⟩
  unfold idx
  rw [quarter_apply]
  cases i with
  | inl j => exact (eq j).1.trans (eq j).2.1.symm
  | inr j => exact (eq j).2.2

/-- The entire physical kernel meets the low price at the enlarged budget. -/
theorem upgrade (d : 3*n ≤ 2*k) : Attained (quarter n) 1 k a b (2*b) := by
  obtain ⟨p,e,_⟩ := (bank _ _ _).mp (fitsHalf d)
  refine ⟨p,_,_,e,fun x y g => ?_⟩
  rw [split (quarterRotation n),low g,sub_self]
  simp [energy]

/-- Exact slot test for a fixed identity harness of size 2n when
the requested cap lies between the spectral floor and the midpoint. -/
theorem upgradePrice (d : 2*b ≤ r) (u : r < a+b) :
    Attained (quarter n) 1 k a b r ↔ 3*n ≤ 2*k := by
  constructor
  · intro p
    have e : ∀ x, star (quarter n *ᵥ x) = quarter n *ᵥ star x := by
      intro x
      funext i
      obtain ⟨i,rfl⟩ := (idx n).surjective i
      unfold idx
      rw [Pi.star_apply,quarter_apply,quarter_apply]
      cases i <;> simp
    have := extraLower (quarterRotation n) e p u
    omega
  intro h
  obtain ⟨p,A,D,g,f⟩ := upgrade (a := a) (b := b) h
  exact ⟨p,A,D,g,fun x y e => (f x y e).trans
    (mul_le_mul_of_nonneg_right d (by unfold energy; positivity))⟩

end Incidence.Pure.Monitor
