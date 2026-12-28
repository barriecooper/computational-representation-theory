module

public import CRT.Algebraic.Observation.PhaseFloor

/-!
# A uniform price for lack of balance

Compactify permissions before testing them. At zero steps the same
energy argument works, so a missing limit design cannot erase the gap.
-/

@[expose] public section
noncomputable section
namespace Incidence.Phase
open Filter Topology
variable {I : Type} [Fintype I] [Nonempty I] {S K r : ℝ}

/-- Uniform separation for a compact family with no balanced unit list. -/
theorem uniformGap {T : Type} [TopologicalSpace T] (A : Set T) (compact : IsCompact A)
    (x : T → I → ℂ) (cont : Continuous x)
    (step : ∀ t ∈ A, ∀ i, ‖x t i‖ ≤ 1)
    (bad : ∀ t ∈ A, (∀ i, ‖x t i‖ = 1) → ∑ i, x t i ≠ 0)
    (hr : 0 < r) (hs : r < S) (hk : 0 < K) :
    ∃ s > r, ∀ t ∈ A, ∀ D R, Safe (x t) S K r D R → s ≤ R := by
  let U : Set (ℝ × T) := {p | ∃ d : ℂ, ‖d‖ ≤ K*r ∧
    energy (x p.2) d * p.1^2 < Fintype.card I * r^2}
  have op : IsOpen U := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro p ⟨d,a,b⟩
    refine ⟨{q | energy (x q.2) d * q.1^2 < Fintype.card I * r^2},
      fun q h => ⟨d,a,h⟩,?_,b⟩
    apply isOpen_lt _ continuous_const
    unfold energy
    fun_prop
  have sub : ({r} : Set ℝ) ×ˢ A ⊆ U := by
    rintro ⟨s,t⟩ ⟨h,ht⟩
    change s = r at h
    subst s
    have e : ∃ d, ‖d‖ ≤ K*r ∧ energy (x t) d < Fintype.card I := by
      by_cases u : ∀ i, ‖x t i‖ = 1
      · exact saving hr hk u (bad t ht u)
      push Not at u
      obtain ⟨i,hi⟩ := u
      have lt := lt_of_le_of_ne (step t ht i) hi
      refine ⟨0,by rw [norm_zero]; positivity,?_⟩
      exact shorter (step t ht) lt
    obtain ⟨d,a,b⟩ := e
    exact ⟨d,a,mul_lt_mul_of_pos_right b (pow_pos hr 2)⟩
  obtain ⟨u,v,ou,_,ru,av,h⟩ := generalized_tube_lemma isCompact_singleton compact op sub
  have ev : ∀ᶠ s in 𝓝 r, s ∈ u := ou.mem_nhds (ru (Set.mem_singleton r))
  obtain ⟨s,⟨su,ss⟩,rs⟩ := ((ev.and (eventually_lt_nhds hs)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi r)) |>.and
      (show ∀ᶠ s in 𝓝[>] r, r < s from self_mem_nhdsWithin)).exists
  refine ⟨s,rs,?_⟩
  intro t ht D R hd
  obtain ⟨d,a,b⟩ := h (show (s,t) ∈ u ×ˢ v from ⟨su,av ht⟩)
  exact hidden hd (hr.trans rs) ss.le (a.trans (mul_le_mul_of_nonneg_left rs.le hk.le)) b.le

/-- Even arbitrary real steps on one channel incur a uniform loss at
odd budget. A unit phase can be absorbed in the velocity. -/
theorem oddGap (odd : Odd (Fintype.card I)) (hr : 0 < r) (hs : r < S) (hk : 0 < K) :
    ∃ s > r, ∀ t : I → ℝ, (∀ i, |t i| ≤ 1) → ∀ D R,
      Safe (fun i => (t i : ℂ)) S K r D R → s ≤ R := by
  let A : Set (I → ℝ) := Set.Icc (fun _ => -1) (fun _ => 1)
  have step (t : I → ℝ) (ht : t ∈ A) (i : I) : ‖(t i:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨ht.1 i,ht.2 i⟩
  have bad (t : I → ℝ) (_ : t ∈ A) (u : ∀ i, ‖(t i:ℂ)‖ = 1) :
      ∑ i, (t i:ℂ) ≠ 0 := by
    intro h
    have z : ∑ i, t i = 0 := by exact_mod_cast h
    have eq (i : I) : t i = (if t i = 1 then (2:ℝ) else 0) - 1 := by
      have e := u i
      rw [Complex.norm_real,Real.norm_eq_abs,abs_eq (by norm_num : (0:ℝ) ≤ 1)] at e
      rcases e with e|e <;> norm_num [e]
    rw [Finset.sum_congr rfl (fun i _ => eq i),Finset.sum_sub_distrib,
      ← Finset.sum_filter,Finset.sum_const,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,nsmul_eq_mul,mul_one,sub_eq_zero] at z
    have even : Even (Fintype.card I) := by
      refine ⟨(Finset.univ.filter fun i => t i = 1).card,?_⟩
      rw [← mul_two]
      exact_mod_cast z.symm
    obtain ⟨k,hk⟩ := even
    obtain ⟨m,hm⟩ := odd
    omega
  obtain ⟨s,a,b⟩ := uniformGap A isCompact_Icc (fun t i => (t i:ℂ))
    (by fun_prop) step bad hr hs hk
  exact ⟨s,a,fun t ht => b t ⟨fun i => (abs_le.mp (ht i)).1,fun i => (abs_le.mp (ht i)).2⟩⟩

end Incidence.Phase
