module

public import CRT.Algebraic.Geometry.ProjectivePrograms
import Mathlib.Data.Nat.Find

@[expose] public section

namespace Incidence.FilteredProductSpans

open MvPolynomial Set
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms

/-- All readouts in W are available from one actual program within budget b. -/
def Attainable (r b : ℕ) (W : Submodule ℂ (Polynomials r)) : Prop :=
  ∃ t ≤ b, ∃ p : Program r t, W ≤ p.span

theorem attainable_of_le {W V : Submodule ℂ (Polynomials r)}
    (h : W ≤ V) (hv : Attainable r b V) : Attainable r b W := by
  obtain ⟨t, ht, p, hp⟩ := hv
  exact ⟨t, ht, p, h.trans hp⟩

theorem attainable_budget_mono {W : Submodule ℂ (Polynomials r)}
    (h : b ≤ c) (hw : Attainable r b W) : Attainable r c W := by
  obtain ⟨t, ht, p, hp⟩ := hw
  exact ⟨t, ht.trans h, p, hp⟩

theorem affine_attainable (r b : ℕ) : Attainable r b (Program.empty : Program r 0).span :=
  ⟨0, Nat.zero_le _, Program.empty, le_rfl⟩

theorem bottom_attainable (r b : ℕ) : Attainable r b (⊥ : Submodule ℂ (Polynomials r)) :=
  attainable_of_le bot_le (affine_attainable r b)

private theorem finite_program_span (p : Program r t) : Module.Finite ℂ p.span :=
  Module.Finite.span_of_finite ℂ (finite_range (basis p.registers))

theorem attainable_finite {W : Submodule ℂ (Polynomials r)}
    (h : Attainable r b W) : Module.Finite ℂ W := by
  obtain ⟨_, _, p, hp⟩ := h
  let _ := finite_program_span p
  exact Module.Finite.of_injective (Submodule.inclusion hp) (Submodule.inclusion_injective hp)

theorem attainable_finrank {W : Submodule ℂ (Polynomials r)}
    (h : Attainable r b W) : Module.finrank ℂ W ≤ 1 + r + b := by
  obtain ⟨t, ht, p, hp⟩ := h
  let _ := finite_program_span p
  have hdim := Submodule.finrank_mono hp
  have hspan := finrank_range_le_card (R := ℂ) (basis p.registers)
  rw [Fintype.card_fin] at hspan
  change Module.finrank ℂ p.span ≤ 1 + (r + t) at hspan
  omega

/-- The same projected-prefix ceiling applies to any supported subspace. -/
theorem attainable_projected_finrank {V : Type*} [AddCommGroup V] [Module ℂ V]
    {W : Submodule ℂ (Polynomials r)} (h : Attainable r b W)
    (L : Polynomials r →ₗ[ℂ] V) (k : ℕ)
    (hL : ∀ f : Polynomials r, f.totalDegree ≤ 2 ^ k → L f = 0) :
    Module.finrank ℂ (W.map L) ≤ b - k := by
  obtain ⟨t, ht, p, hp⟩ := h
  obtain ⟨S, hS, hspan⟩ := image_span_of_prefix L k hL p
  let _ : Module.Finite ℂ (Submodule.span ℂ (S : Set V)) :=
    Module.Finite.span_of_finite ℂ S.finite_toSet
  have hle := Submodule.map_le_iff_le_comap.mpr (hp.trans hspan)
  exact (Submodule.finrank_mono hle).trans
    ((finrank_span_finset_le_card (R := ℂ) S).trans (hS.trans (Nat.sub_le_sub_right ht k)))

theorem attainable_degree {W : Submodule ℂ (Polynomials r)}
    (h : Attainable r b W) {f : Polynomials r} (hf : f ∈ W) : f.totalDegree ≤ 2 ^ b := by
  obtain ⟨t, ht, p, hp⟩ := h
  obtain ⟨g, rfl⟩ := (p.mem_span_iff f).mp (hp hf)
  exact (p.output_degree_le g).trans (Nat.pow_le_pow_right (by decide) ht)

/-- A directed family of attainable spans has a greatest member at the
same budget, even when its individual witnesses were chosen separately. -/
theorem directed_attainable_stabilizes [Nonempty ι] (W : ι → Submodule ℂ (Polynomials r))
    (hdir : Directed (· ≤ ·) W) (h : ∀ i, Attainable r b (W i)) :
    ∃ i, (⨆ j, W j) = W i := by
  classical
  let D (d : ℕ) := ∃ i, Module.finrank ℂ (W i) = d
  let i₀ := Classical.choice ‹Nonempty ι›
  obtain ⟨i, hi⟩ := Nat.findGreatest_spec (P := D) (attainable_finrank (h i₀)) ⟨i₀, rfl⟩
  refine ⟨i, le_antisymm (iSup_le fun j => ?_) (le_iSup W i)⟩
  obtain ⟨k, hik, hjk⟩ := hdir i j
  let _ := attainable_finite (h k)
  have hki : Module.finrank ℂ (W k) ≤ Module.finrank ℂ (W i) := by
    rw [hi]
    exact Nat.le_findGreatest (P := D) (attainable_finrank (h k)) ⟨k, rfl⟩
  have he : W i = W k := Submodule.eq_of_le_of_finrank_le hik hki
  exact he.symm ▸ hjk

theorem directed_attainable_union [Nonempty ι] (W : ι → Submodule ℂ (Polynomials r))
    (hdir : Directed (· ≤ ·) W) (h : ∀ i, Attainable r b (W i)) :
    Attainable r b (⨆ i, W i) ∧
      ((⨆ i, W i : Submodule ℂ (Polynomials r)) : Set (Polynomials r)) = ⋃ i, (W i : Set _) := by
  obtain ⟨i, hi⟩ := directed_attainable_stabilizes W hdir h
  exact ⟨hi.symm ▸ h i, Submodule.coe_iSup_of_directed W hdir⟩

theorem monotone_attainable_eventually_constant (W : ℕ → Submodule ℂ (Polynomials r))
    (hmono : Monotone W) (h : ∀ i, Attainable r b (W i)) :
    ∃ i, ∀ j ≥ i, W j = W i := by
  obtain ⟨i, hi⟩ := directed_attainable_stabilizes W hmono.directed_le h
  exact ⟨i, fun j hj => le_antisymm (hi ▸ le_iSup W j) (hmono hj)⟩

theorem attainable_tuple_span_iff (F : ι → Polynomials r) :
    Attainable r b (Submodule.span ℂ (range F)) ↔
      ∃ t ≤ b, ∃ p : TupleProgram r t ι, p.output = F := by
  constructor
  · rintro ⟨t, ht, p, hp⟩
    exact ⟨t, ht, tuple_of_mem_span p F (fun i =>
      hp (Submodule.subset_span (mem_range_self i)))⟩
  · rintro ⟨t, ht, p, hp⟩
    refine ⟨t, ht, p.program, Submodule.span_le.mpr ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (p.program.mem_span_iff _).mpr ⟨p.readout i, congrFun hp i⟩

/-- A maximal feasible extension is obtained by choosing a feasible
dimension as large as possible above the given seed. -/
theorem exists_maximal_attainable {W : Submodule ℂ (Polynomials r)}
    (h : Attainable r b W) : ∃ V, W ≤ V ∧ Attainable r b V ∧
      ∀ U, V ≤ U → Attainable r b U → U = V := by
  classical
  let D (d : ℕ) := ∃ V : Submodule ℂ (Polynomials r),
    W ≤ V ∧ Attainable r b V ∧ Module.finrank ℂ V = d
  obtain ⟨V, hv, ha, hd⟩ := Nat.findGreatest_spec (P := D) (attainable_finrank h)
    ⟨W, le_rfl, h, rfl⟩
  refine ⟨V, hv, ha, fun U hu hU => ?_⟩
  let _ := attainable_finite hU
  have hdim : Module.finrank ℂ U ≤ Module.finrank ℂ V := by
    rw [hd]
    exact Nat.le_findGreatest (P := D) (attainable_finrank hU) ⟨U, hv.trans hu, hU, rfl⟩
  exact (Submodule.eq_of_le_of_finrank_le hu hdim).symm

theorem maximal_is_program_span {V : Submodule ℂ (Polynomials r)} (h : Attainable r b V)
    (hmax : ∀ U, V ≤ U → Attainable r b U → U = V) :
    ∃ t ≤ b, ∃ p : Program r t, p.span = V := by
  obtain ⟨t, ht, p, hp⟩ := h
  exact ⟨t, ht, p, hmax _ hp ⟨t, ht, p, le_rfl⟩⟩

/-- A prefix is an extension of the specified syntax by actual pushes. -/
inductive Prefix (p : Program r k) : {t : ℕ} → Program r t → Prop
  | refl : Prefix p p
  | push {t : ℕ} {q : Program r t} (h : Prefix p q) (f g : AffineForm r t) :
      Prefix p (q.push f g)

theorem Prefix.size_le {p : Program r k} {q : Program r t} (h : Prefix p q) : k ≤ t := by
  induction h with
  | refl => exact le_rfl
  | push _ _ _ ih => exact ih.step

theorem Prefix.span_le {p : Program r k} {q : Program r t} (h : Prefix p q) : p.span ≤ q.span := by
  induction h with
  | refl => exact le_rfl
  | push _ f g ih => exact ih.trans (Program.span_push _ f g)

theorem Prefix.eq_of_size_eq {p : Program r k} {q : Program r t} (h : Prefix p q)
    (he : k = t) : (⟨k, p⟩ : Σ n, Program r n) = ⟨t, q⟩ := by
  induction h with
  | refl => rfl
  | push h _ _ _ => exact (Nat.ne_of_lt (Nat.lt_succ_of_le h.size_le) he).elim

/-- Directed bounded families of actual prefixes have a greatest
program by stage count, a separate assertion from span stabilization. -/
theorem directed_prefix_stabilizes [Nonempty ι] (P : ι → Σ n, Program r n)
    (hdir : Directed (fun p q => Prefix p.2 q.2) P) (hb : ∀ i, (P i).1 ≤ b) :
    ∃ i, ∀ j, Prefix (P j).2 (P i).2 := by
  classical
  let D (n : ℕ) := ∃ i, (P i).1 = n
  let i₀ := Classical.choice ‹Nonempty ι›
  obtain ⟨i, hi⟩ := Nat.findGreatest_spec (P := D) (hb i₀) ⟨i₀, rfl⟩
  refine ⟨i, fun j => ?_⟩
  obtain ⟨k, hik, hjk⟩ := hdir i j
  have hk : (P k).1 ≤ (P i).1 := by
    rw [hi]
    exact Nat.le_findGreatest (P := D) (hb k) ⟨k, rfl⟩
  have he : P i = P k := by
    simpa only [Sigma.eta] using hik.eq_of_size_eq (le_antisymm hik.size_le hk)
  rw [he]
  exact hjk

/-- Reversing the span inclusion across a zero product cannot recover
a prefix arrow in that direction. -/
theorem zero_push_same_span (p : Program r t) :
    (p.push 0 0).span = p.span ∧ ¬ Prefix (p.push 0 0) p := by
  refine ⟨le_antisymm (span_push_le p 0 0 p.span le_rfl ?_) (p.span_push 0 0),
    fun h => (Nat.not_succ_le_self _ h.size_le)⟩
  have h : p.output 0 = 0 := by simp [Program.output, AffineForm.eval]
  rw [h, zero_mul]
  exact p.span.zero_mem

/-- If the second program is an extension of a prefix whose span is
already supported, replay only the suffix. The source program itself is
retained as a prefix of the result. -/
theorem replay_suffix {p : Program r k} {q : Program r t} (h : Prefix p q)
    (source : Program r s) (hs : p.span ≤ source.span) :
    ∃ v : Program r (s + (t - k)), Prefix source v ∧ q.span ≤ v.span := by
  induction h with
  | refl =>
    rw [show s + (k - k) = s by omega]
    exact ⟨source, Prefix.refl, hs⟩
  | @push t q h f g ih =>
    obtain ⟨v, hv, hq⟩ := ih
    obtain ⟨f', hf⟩ := (v.mem_span_iff _).mp (hq ((q.mem_span_iff _).mpr ⟨f, rfl⟩))
    obtain ⟨g', hg⟩ := (v.mem_span_iff _).mp (hq ((q.mem_span_iff _).mpr ⟨g, rfl⟩))
    have hspan : (q.push f g).span ≤ (v.push f' g').span := by
      apply span_push_le q f g _ (hq.trans (v.span_push f' g'))
      rw [← hf, ← hg]
      exact v.product_mem f' g'
    have hresult : ∃ z : Program r (s + (t - k) + 1),
        Prefix source z ∧ (q.push f g).span ≤ z.span :=
      ⟨v.push f' g', hv.push f' g', hspan⟩
    have he : s + (t - k) + 1 = s + (t + 1 - k) := by have := h.size_le; omega
    rwa [he] at hresult

theorem common_prefix_join {p : Program r k} {u : Program r s} {v : Program r t}
    (hu : Prefix p u) (hv : Prefix p v) :
    Attainable r (s + (t - k)) (u.span ⊔ v.span) := by
  obtain ⟨q, hq, hspan⟩ := replay_suffix hv u hu.span_le
  exact ⟨_, le_rfl, q, sup_le hq.span_le hspan⟩

/-- Polynomial coordinate transport maps the whole selected span. -/
theorem attainable_transport {W : Submodule ℂ (Polynomials r)}
    (hw : Attainable r b W) (source : Program s k) (T : Polynomials r →ₐ[ℂ] Polynomials s)
    (hT : ∀ i, T (X i) ∈ source.span) :
    Attainable s (k + b) (W.map T.toLinearMap) := by
  obtain ⟨t, ht, p, hp⟩ := hw
  obtain ⟨q, _, hq⟩ := replay_substitution source T hT p
  refine ⟨k + t, Nat.add_le_add_left ht _, q, Submodule.map_le_iff_le_comap.mpr ?_⟩
  exact hp.trans hq

/-- A shared coordinate identity replay gives an additive join bound. -/
theorem attainable_sup {W V : Submodule ℂ (Polynomials r)}
    (hw : Attainable r a W) (hv : Attainable r b V) : Attainable r (a + b) (W ⊔ V) := by
  obtain ⟨s, hs, p, hp⟩ := hw
  obtain ⟨t, ht, q, hq⟩ := hv
  obtain ⟨z, h₁, h₂⟩ := replay_substitution p (AlgHom.id ℂ (Polynomials r)) p.input_mem q
  exact ⟨s + t, Nat.add_le_add hs ht, z, sup_le (hp.trans h₁) (hq.trans h₂)⟩

end Incidence.FilteredProductSpans
