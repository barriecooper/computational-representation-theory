module

public import CRT.Algebraic.Deformation.Lifting.PairedBorderDirections
import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

namespace Incidence.BilinearTensor

open ProductWitnessTangent ProjectiveProductPrograms
open scoped Matrix ComplexInnerProductSpace

private theorem exists_unit_common_kernel {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Fintype I]
    (f : I → E →ₗ[ℂ] ℂ) (hI : Fintype.card I < Module.finrank ℂ E) :
    ∃ x : E, ‖x‖ = 1 ∧ ∀ j, f j x = 0 := by
  let L : E →ₗ[ℂ] (I → ℂ) := LinearMap.pi f
  have hd := L.finrank_range_add_finrank_ker
  have hb : Module.finrank ℂ L.range ≤ Fintype.card I := by
    simpa using L.range.finrank_le
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℂ L.ker by omega)
  have hv₀ : (v : E) ≠ 0 := fun h => hv (Subtype.ext h)
  let c : ℂ := (‖(v : E)‖ : ℂ)⁻¹
  refine ⟨c • v.val, ?_, fun j => ?_⟩
  · rw [norm_smul, show ‖c‖ = ‖(v : E)‖⁻¹ by simp [c], inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  · have hvj : f j v.val = 0 := congrFun (LinearMap.mem_ker.mp v.property) j
    rw [map_smul, hvj, smul_zero]

/-- Choose the most constrained frame vector first. The next vector has
one fewer generator to annihilate and one more orthogonality equation. -/
private theorem exists_adapted_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (f : ℕ → E →ₗ[ℂ] ℂ)
    (r : ℕ) (hr : r ≤ Module.finrank ℂ E) :
    ∃ v : Fin r → E, Orthonormal ℂ v ∧
      ∀ (i : Fin r) j, j + i.val + 1 < Module.finrank ℂ E → f j (v i) = 0 := by
  induction r with
  | zero => exact ⟨Fin.elim0, Orthonormal.of_isEmpty _, fun i => i.elim0⟩
  | succ r ih =>
    obtain ⟨v, hv, hz⟩ := ih (by omega)
    let q := Module.finrank ℂ E - (r + 1)
    let g : Fin q ⊕ Fin r → E →ₗ[ℂ] ℂ :=
      Sum.elim (fun j => f j.val) (fun i => (innerSL ℂ (v i)).toLinearMap)
    have hg : Fintype.card (Fin q ⊕ Fin r) < Module.finrank ℂ E := by
      simp [q]
      omega
    obtain ⟨w, hw, hgw⟩ := exists_unit_common_kernel g hg
    have horth (i : Fin r) : inner ℂ (v i) w = 0 := hgw (Sum.inr i)
    refine ⟨Fin.snoc v w, ⟨?_, ?_⟩, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hw
      · simpa using hv.norm_eq_one i
    · intro i j hij
      revert hij
      refine Fin.lastCases ?_ (fun i => ?_) i
      · refine Fin.lastCases (by simp) (fun j _ => ?_) j
        simpa [inner_eq_zero_symm] using horth j
      · refine Fin.lastCases (fun _ => ?_) (fun j h => ?_) j
        · simpa using horth i
        · simpa using hv.inner_eq_zero (fun hi => h (congrArg Fin.castSucc hi))
    · intro i
      refine Fin.lastCases ?_ (fun i j hj => ?_) i
      · intro j hj
        have hj' : j < q := by
          change j + r + 1 < Module.finrank ℂ E at hj
          dsimp [q]
          omega
        simpa [g] using hgw (Sum.inl ⟨j,hj'⟩)
      · simpa using hz i j (by simpa using hj)

/-- Output contraction coefficients equipped with the Hermitian norm used
for compactness of orthonormal frames. -/
abbrev ContractionSpace (k : ℕ) := EuclideanSpace ℂ (Fin k)

/-- The first k−s vectors span the dimension k−s part of the flag. -/
def flagCoefficients (v : Fin k → ContractionSpace k) (s : ℕ)
    (a : Fin (k-s) → ℂ) : Fin k → ℂ :=
  fun i => (∑ j, a j • v (Fin.castLE (Nat.sub_le k s) j)) i

theorem flagCoefficients_injective (v : Fin k → ContractionSpace k) (hv : Orthonormal ℂ v)
    (s : ℕ) : Function.Injective (flagCoefficients v s) := by
  let e : Fin (k-s) ↪ Fin k := Fin.castLEEmb (Nat.sub_le k s)
  have ho : Orthonormal ℂ (v ∘ e) := hv.comp e e.injective
  intro a b h
  have he : (∑ j, a j • v (e j)) = ∑ j, b j • v (e j) := by
    apply WithLp.ofLp_injective
    exact h
  funext j
  have hh (c : Fin (k-s) → ℂ) : inner ℂ (v (e j)) (∑ i, c i • v (e i)) = c j := by
    exact ho.inner_right_sum c (Finset.mem_univ j)
  rw [← hh a,he,hh]

private theorem continuous_flagCoefficients (s : ℕ) (a : Fin (k-s) → ℂ) :
    Continuous (fun v : Fin k → ContractionSpace k => flagCoefficients v s a) := by
  apply continuous_pi
  intro i
  apply (PiLp.continuous_apply 2 _ i).comp
  exact continuous_finsetSum _ fun j _ => (continuous_apply _).const_smul (a j)

/-- All rank inequalities for one common flag, imposed on every vector
of each indicated subspace. -/
def HasContractionFlag (T : Tensor m n k) (t : ℕ) : Prop :=
  ∃ v : Fin k → ContractionSpace k, Orthonormal ℂ v ∧
    ∀ s ≤ k, ∀ a : Fin (k-s) → ℂ, (mixedContraction T (flagCoefficients v s a)).rank ≤ 2*(t-s)

theorem isClosed_hasContractionFlag (t : ℕ) :
    IsClosed {T : Tensor m n k | HasContractionFlag T t} := by
  let F := {v : Fin k → ContractionSpace k | Orthonormal ℂ v}
  have hF : IsClosed F := by
    have he : F = ⋂ i : Fin k, ⋂ j : Fin k,
        {v | inner ℂ (v i) (v j) = if i = j then (1 : ℂ) else 0} := by
      ext v
      simp [F,orthonormal_iff_ite]
    rw [he]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const
  have hComp : IsCompact F := by
    apply (isCompact_closedBall (0 : Fin k → ContractionSpace k) 1).of_isClosed_subset hF
    intro v hv
    change Orthonormal ℂ v at hv
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (hv.norm_eq_one i).le
  let _ : CompactSpace F := isCompact_iff_compactSpace.mp hComp
  let R : Set (Tensor m n k × F) := ⋂ s, ⋂ _ : s ≤ k, ⋂ a : Fin (k-s) → ℂ,
    {p | (mixedContraction p.1 (flagCoefficients p.2.val s a)).rank ≤ 2*(t-s)}
  have hR : IsClosed R := isClosed_iInter fun s => isClosed_iInter fun _ =>
    isClosed_iInter fun a => (isClosed_mixedContraction_rank _).preimage
      (continuous_fst.prodMk ((continuous_flagCoefficients s a).comp
        (continuous_subtype_val.comp continuous_snd)))
  convert isClosedMap_fst_of_compactSpace _ hR using 1
  ext T
  constructor
  · rintro ⟨v,hv,hr⟩
    exact ⟨(T,⟨v,hv⟩), by simpa only [R,Set.mem_iInter,Set.mem_ofPred_eq] using hr,rfl⟩
  · rintro ⟨⟨T,v⟩,hr,rfl⟩
    exact ⟨v.val,v.property,by simpa only [R,Set.mem_iInter,Set.mem_ofPred_eq] using hr⟩

private def readoutFunctional (c : Fin k → ℂ) : ContractionSpace k →ₗ[ℂ] ℂ where
  toFun a := ∑ i, a i * c i
  map_add' a b := by
    change ∑ i, (a i+b i)*c i = _
    simp only [add_mul,Finset.sum_add_distrib]
  map_smul' a b := by
    change ∑ i, (a*b i)*c i = a*(∑ i, b i*c i)
    simp only [Finset.mul_sum,mul_assoc]

private theorem hasContractionFlag_of_pairs (T : Tensor m n k) (ht : k ≤ t)
    (c : Fin k → Fin t → ℂ) (u v : Fin t → Fin m → ℂ) (x y : Fin t → Fin n → ℂ)
    (he : ∀ i p q, T i p q = ∑ j, c i j * (u j p*x j q+v j p*y j q)) :
    HasContractionFlag T t := by
  let f (j : ℕ) : ContractionSpace k →ₗ[ℂ] ℂ :=
    if hj : j < t then readoutFunctional (fun i => c i ⟨j,hj⟩) else 0
  have hk : Module.finrank ℂ (ContractionSpace k) = k := by simp [ContractionSpace]
  obtain ⟨E,hE,hzero⟩ := exists_adapted_orthonormal f k hk.ge
  refine ⟨E,hE,?_⟩
  intro s hs a
  apply contraction_rank_of_pairs _ c u v x y he _ (hs.trans ht)
  intro j
  let f' := f j.val
  let w : ContractionSpace k := ∑ z, a z • E (Fin.castLE (Nat.sub_le k s) z)
  have hsum : f' w = 0 := by
    dsimp only [w]
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro z _
    rw [map_smul]
    have hlt : j.val + (Fin.castLE (Nat.sub_le k s) z).val + 1 <
        Module.finrank ℂ (ContractionSpace k) := by
      rw [hk,Fin.val_castLE]
      omega
    rw [hzero _ _ hlt,smul_zero]
  have hj : j.val < t := j.isLt.trans_le (hs.trans ht)
  have hj' : (⟨j.val,hj⟩ : Fin t) = Fin.castLE (hs.trans ht) j := Fin.ext rfl
  simpa only [f',f,dite_eq_left hj,hj',readoutFunctional,LinearMap.coe_mk,AddHom.coe_mk,
    w, flagCoefficients] using hsum

theorem actual_mixed_contractionFlag (p : TupleProgram (m+n) t (Fin k)) (ht : k ≤ t) :
    HasContractionFlag (tensorOfOutput p) t := by
  obtain ⟨c,l,r,he⟩ := actual_mixedCoefficient_decomposition p
  exact hasContractionFlag_of_pairs _ ht c
    (fun j i => l j (Fin.castAdd n i)) (fun j i => r j (Fin.castAdd n i))
    (fun j i => r j (Fin.natAdd m i)) (fun j i => l j (Fin.natAdd m i)) he

/-- A single compatible orthonormal flag persists in the actual mixed
border, regardless of output dependence along the approximation. -/
theorem mixedBorder_contractionFlag (T : Tensor m n k)
    (h : T ∈ closure (Set.range (@tensorOfOutput m n t k))) (ht : k ≤ t) :
    HasContractionFlag T t := by
  apply closure_minimal _ (isClosed_hasContractionFlag _) h
  rintro _ ⟨p,rfl⟩
  exact actual_mixed_contractionFlag p ht

/-- The full quadratic polarization flag is necessary in any common
coefficient box containing quadratics, even if higher terms are present. -/
theorem fullBorder_contractionFlag {c : Fin k × DegreeBox r ambient → ℂ}
    (hbox : 2 ≤ 2^ambient) (ht : k ≤ t)
    (hc : c ∈ closure (programBoxImage r t ambient (Fin k))) :
    HasContractionFlag (fun i => jointBoxPolarization c i) t := by
  let F (c : Fin k × DegreeBox r ambient → ℂ) : Tensor r r k :=
    fun i => jointBoxPolarization c i
  have hF : Continuous F := continuous_pi fun i => continuous_pi fun u =>
    continuous_pi fun v => continuous_jointBoxPolarization i u v
  apply closure_minimal _ ((isClosed_hasContractionFlag t).preimage hF) hc
  rintro _ ⟨p,rfl⟩
  obtain ⟨w,u,v,he⟩ := mixedQuadratic_decomposition p (id : Fin r → Fin r) id
  apply hasContractionFlag_of_pairs _ ht w u v v u
  intro i x y
  simpa only [F,jointBoxPolarization_eq hbox,id_eq] using he i x y

def flagTestWeights (a : Fin 3 → ℂ) : Fin 6 → ℂ :=
  fun i => Fin.addCases (motive := fun _ => ℂ) (fun _ : Fin 2 => a 0)
    (![a 1,a 2,a 1+a 2,a 1-a 2] : Fin 4 → ℂ) i

/-- The scalar diagonal pair lives on a separate block from the
four-coordinate pencil. Each point test sees the pair or the pencil. -/
def flagTestTensor : Tensor 6 6 3 :=
  fun i => Matrix.diagonal (flagTestWeights (Pi.single i 1))

private theorem flagTest_contraction (a : Fin 3 → ℂ) :
    mixedContraction flagTestTensor a = Matrix.diagonal (flagTestWeights a) := by
  ext i j
  by_cases h : i = j
  · subst j
    refine Fin.addCases (m := 2) (n := 4) ?_ ?_ i
    · intro z
      simp [mixedContraction,flagTestTensor,flagTestWeights,Pi.single_apply]
    · intro z
      simp only [mixedContraction,flagTestTensor,Matrix.diagonal_apply_eq,flagTestWeights,Fin.addCases_right]
      fin_cases z <;> simp [Fin.sum_univ_three,Pi.single_apply,sub_eq_add_neg]
  · simp [mixedContraction,flagTestTensor,Matrix.diagonal_apply_ne _ h]

private theorem flagTest_rank (a : Fin 3 → ℂ) :
    (mixedContraction flagTestTensor a).rank =
      (if a 0 = 0 then 0 else 2)+(diagonalPencil (a 1) (a 2)).rank := by
  classical
  rw [flagTest_contraction,diagonalPencil,Matrix.rank_diagonal,Matrix.rank_diagonal]
  let g : Fin 2 ⊕ Fin 4 → ℂ := Sum.elim (fun _ => a 0) ![a 1,a 2,a 1+a 2,a 1-a 2]
  let e : Fin 2 ⊕ Fin 4 ≃ Fin 6 := finSumFinEquiv
  have he (j : Fin 2 ⊕ Fin 4) : g j ≠ 0 ↔ flagTestWeights a (e j) ≠ 0 := by
    cases j with
    | inl j =>
      change ¬a 0 = 0 ↔ flagTestWeights a (Fin.castAdd 4 j) ≠ 0
      rw [flagTestWeights,Fin.addCases_left]
    | inr j =>
      change (![a 1,a 2,a 1+a 2,a 1-a 2] : Fin 4 → ℂ) j ≠ 0 ↔
        flagTestWeights a (Fin.natAdd 2 j) ≠ 0
      rw [flagTestWeights,Fin.addCases_right]
  let E := (e.subtypeEquiv (p := fun j => g j ≠ 0) (q := fun j => flagTestWeights a j ≠ 0) he).symm.trans (Equiv.subtypeSum (p := fun i => g i ≠ 0))
  rw [Fintype.card_congr E,Fintype.card_sum]
  change Fintype.card {j : Fin 2 // a 0 ≠ 0} + _ = _ + _
  congr 1
  by_cases h : a 0 = 0 <;> simp [h]

/-- The independent point tests all pass at budget three. The rank-four
test also holds on the entire plane with zero first coefficient. -/
theorem flagTest_passes_points_and_plane :
    (∀ s < 3, ∃ a : Fin 3 → ℂ, ‖a‖ = 1 ∧
      (mixedContraction flagTestTensor a).rank ≤ 2*(3-s)) ∧
    ∀ a : Fin 3 → ℂ, a 0 = 0 → (mixedContraction flagTestTensor a).rank ≤ 4 := by
  constructor
  · intro s hs
    refine ⟨Pi.single 0 1,by rw [Pi.norm_single]; norm_num,?_⟩
    have hh : (diagonalPencil 0 0).rank = 0 := by
      have he : (![0,0,0,0] : Fin 4 → ℂ) = 0 := by
        funext i
        fin_cases i <;> rfl
      simp [diagonalPencil,he]
    rw [flagTest_rank]
    simp only [Pi.single_eq_same,one_ne_zero,ite_false,show (Pi.single 0 1 : Fin 3 → ℂ) 1 = 0 by simp,
      show (Pi.single 0 1 : Fin 3 → ℂ) 2 = 0 by simp,hh]
    omega
  · intro a ha
    rw [flagTest_rank,ite_eq_left ha,zero_add]
    exact (diagonalPencil (a 1) (a 2)).rank_le_height

theorem flagTest_has_no_contractionFlag : ¬ HasContractionFlag flagTestTensor 3 := by
  rintro ⟨E,hE,hRank⟩
  have h02 : (mixedContraction flagTestTensor (E 0).ofLp).rank ≤ 2 := by
    have hh := hRank 2 (by decide) (fun _ => 1)
    have he : flagCoefficients E 2 (fun _ => 1) = (E 0).ofLp := by
      funext i
      simp [flagCoefficients]
    rwa [he] at hh
  have h0 : E 0 1 = 0 ∧ E 0 2 = 0 := by
    by_contra hh
    have hlow := diagonalPencil_rank_ge_three (E 0 1) (E 0 2) (not_and_or.mp hh)
    rw [flagTest_rank] at h02
    omega
  have h00 : E 0 0 ≠ 0 := by
    intro hz
    have he : E 0 = 0 := by
      apply WithLp.ofLp_injective
      funext i
      fin_cases i <;> first | exact hz | exact h0.1 | exact h0.2
    have hn := hE.norm_eq_one 0
    rw [he,norm_zero] at hn
    norm_num at hn
  have h1 : E 1 1 ≠ 0 ∨ E 1 2 ≠ 0 := by
    by_contra! hh
    have hi := hE.inner_eq_zero (show (0 : Fin 3) ≠ 1 by decide)
    have hz : star (E 0 0) * E 1 0 = 0 := by
      rw [PiLp.inner_apply,Fin.sum_univ_three,h0.1,h0.2,inner_zero_left,inner_zero_left,add_zero,add_zero] at hi
      simpa [RCLike.inner_apply,mul_comm] using hi
    have h10 := (mul_eq_zero.mp hz).resolve_left (by simpa using h00)
    have he : E 1 = 0 := by
      apply WithLp.ofLp_injective
      funext i
      fin_cases i <;> first | exact h10 | exact hh.1 | exact hh.2
    have hn := hE.norm_eq_one 1
    rw [he,norm_zero] at hn
    norm_num at hn
  let z : ℂ := if E 1 0 = 0 then 1 else 0
  let a : Fin 3 → ℂ := flagCoefficients E 1 ![z,1]
  have ha (i : Fin 3) : a i = z*E 0 i+E 1 i := by simp [a,flagCoefficients,Fin.sum_univ_two]
  have ha₀ : a 0 ≠ 0 := by
    rw [ha]
    by_cases hz : E 1 0 = 0 <;> simp [z,hz,h00]
  have halow := diagonalPencil_rank_ge_three (a 1) (a 2) (by
    simpa [ha,h0.1,h0.2] using h1)
  have hh := hRank 1 (by decide) ![z,1]
  change (mixedContraction flagTestTensor a).rank ≤ 4 at hh
  rw [flagTest_rank,ite_eq_right ha₀] at hh
  omega

theorem flagTest_not_mixedBorder :
    flagTestTensor ∉ closure (Set.range (@tensorOfOutput 6 6 3 3)) :=
  fun h => flagTest_has_no_contractionFlag (mixedBorder_contractionFlag _ h le_rfl)

end Incidence.BilinearTensor
