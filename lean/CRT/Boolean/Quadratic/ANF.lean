module

public import CRT.Boolean.Quadratic.Scalar

/-!
# Square-free algebraic normal form

The monomial indexed by a set is the indicator that all its variables
are one. Multiplication takes unions. On top symbols this is exterior
multiplication in the subset basis, with trivial signs over the binary field.
-/

@[expose] public section

namespace Incidence.BooleanQuadratic

open Module Submodule
variable {I : Type} [DecidableEq I]

/-- Square-free monomial on binary assignments. -/
def mon (s : Finset I) (x : I → F) : F := if ∀ i ∈ s, x i = 1 then 1 else 0

theorem mon_mul (s t : Finset I) : mon s * mon t = mon (s ∪ t) := by
  funext x
  simp only [Pi.mul_apply, mon, Finset.forall_mem_union]
  split_ifs <;> simp_all

theorem mon_independent [Fintype I] : LinearIndependent F (mon (I := I)) := by
  rw [Fintype.linearIndependent_iff]
  intro c h t
  by_contra ht
  let T := Finset.univ.filter (fun s => c s ≠ 0)
  obtain ⟨s,hs,m⟩ := T.exists_min_image Finset.card ⟨t,by simp [T,ht]⟩
  let x : I → F := fun i => if i ∈ s then 1 else 0
  have e := congrFun h x
  rw [Finset.sum_apply, Finset.sum_eq_single s] at e
  · have a : mon s x = 1 := ite_eq_left fun i hi => ite_eq_left hi
    simp [a] at e
    exact (Finset.mem_filter.mp hs).2 e
  · intro u _ ne
    by_cases hu : c u = 0
    · simp [hu]
    have hn : ¬ ∀ i ∈ u, x i = 1 := by
      intro k
      have sub : u ⊆ s := fun i hi => by simpa [x] using k i hi
      exact (Finset.card_lt_card (show u ⊂ s from ⟨sub,fun back =>
        ne (Finset.Subset.antisymm sub back)⟩)).not_ge (m u (by simp [T,hu]))
    simp [mon,hn]
  · simp

/-- Every truth table has unique ANF, including on zero inputs. -/
noncomputable def anf [Fintype I] : Basis (Finset I) F ((I → F) → F) :=
  basisOfLinearIndependentOfCardEqFinrank mon_independent (by
    rw [finrank_pi, Fintype.card_finset, Fintype.card_fun, ZMod.card])

def atoms (I : Type) (d : ℕ) := {f : (I → F) → F | ∃ s : Finset I, s.card ≤ d ∧ f = mon s}

def filtration (I : Type) (d : ℕ) := span F (atoms I d)

theorem filtered_mul {f g : (I → F) → F} {d e : ℕ}
    (hf : f ∈ filtration I d) (hg : g ∈ filtration I e) :
    f*g ∈ filtration I (d+e) := by
  apply span_induction₂ (p := fun x y _ _ => x*y ∈ filtration I (d+e)) _ _ _ _ _ _ _ hf hg
  · rintro _ _ ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩
    exact subset_span ⟨s ∪ t,(Finset.card_union_le _ _).trans (Nat.add_le_add hs ht),mon_mul _ _⟩
  · intros; simp
  · intros; simp
  · intros; rw [add_mul]; apply add_mem <;> assumption
  · intros; rw [mul_add]; apply add_mem <;> assumption
  · intros; rw [smul_mul_assoc]; apply SMulMemClass.smul_mem; assumption
  · intros; rw [mul_smul_comm]; apply SMulMemClass.smul_mem; assumption

/-- Exterior product represented in the top degree piece. -/
def exteriorSymbol (s t : Finset I) : (I → F) → F :=
  if Disjoint s t then mon (s ∪ t) else 0

theorem top_symbol (s t : Finset I) :
    mon s * mon t - exteriorSymbol s t ∈ filtration I (s.card + t.card - 1) := by
  rw [mon_mul, exteriorSymbol]
  split
  · simp
  next h =>
    rw [sub_zero]
    have a := Finset.card_union_add_card_inter s t
    have b := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
      (mt Finset.disjoint_iff_inter_eq_empty.mpr h))
    exact subset_span ⟨s ∪ t,by omega,rfl⟩

theorem square_loss (i : I) :
    mon {i} * mon {i} = mon {i} ∧ exteriorSymbol {i} {i} = 0 := by
  simp [mon_mul, exteriorSymbol]

omit [DecidableEq I] in
theorem mon_one (i : I) : mon {i} = fun x => x i := by
  funext x
  simp only [mon, Finset.mem_singleton, forall_eq]
  exact (show ∀ a : F, (if a = 1 then 1 else 0) = a by decide) _

variable [Fintype I]

theorem linear_filtered (l : Dual F (I → F)) : ⇑l ∈ filtration I 1 := by
  have e : ⇑l = ∑ i, l (Pi.single i 1) • mon {i} := by
    funext x
    have s : ∑ i, x i • (Pi.single i 1 : I → F) = x := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [← s]
    rw [map_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp [mon_one, mul_comm]
  rw [e]
  exact sum_mem fun i _ => SMulMemClass.smul_mem _
    (subset_span (show mon {i} ∈ atoms I 1 from ⟨_,by simp,rfl⟩))

theorem affine_filtered {f : (I → F) → F} (h : pol f = 0) : f ∈ filtration I 1 := by
  obtain ⟨l,e⟩ := affine_parts h
  have a : f = ⇑l + f 0 • mon ∅ := by
    funext x
    simpa [mon] using e x
  rw [a]
  exact add_mem (linear_filtered l) (SMulMemClass.smul_mem _
    (subset_span (show mon ∅ ∈ atoms I 1 from ⟨_,by simp,rfl⟩)))

private theorem from_wedges {n : ℕ} {S : Space (I → F)} (t : Wedges n S)
    (f : (I → F) → F) (h : pol f ∈ S) : f ∈ filtration I 2 := by
  induction t generalizing f with
  | nil =>
    have sub : filtration I 1 ≤ filtration I 2 := by
      apply span_le.mpr
      rintro _ ⟨s,d,rfl⟩
      exact subset_span ⟨s,by omega,rfl⟩
    exact sub (affine_filtered h)
  | @cons n S _ l r ih =>
    rw [← pol_mul] at h
    obtain ⟨g,hg,c,rfl⟩ := (readout S _ _).mp h
    exact add_mem (ih g hg) (SMulMemClass.smul_mem _
      (filtered_mul (linear_filtered l) (linear_filtered r)))

/-- Agreement of finite differences and square-free degree on the
entire truth-table space, without assumptions on the program. -/
theorem quad_anf (f : (I → F) → F) : Quad f ↔ f ∈ filtration I 2 := by
  constructor
  · intro h
    obtain ⟨_,_,t,m,_⟩ := scalar_cover h
    exact from_wedges t f m
  intro h
  have z : Quad (0 : (I → F) → F) := fun _ => const_pol (0+0)
  apply span_induction (p := fun g _ => Quad g) _ z (fun _ _ _ _ => Quad.add) _ h
  · rintro _ ⟨s,d,rfl⟩
    rcases Nat.eq_zero_or_pos s.card with e|e
    · rw [Finset.card_eq_zero.mp e]
      have a : mon (∅ : Finset I) = fun _ => 1 := by ext; simp [mon]
      rw [a]
      exact fun _ => const_pol (1+1)
    by_cases one : s.card = 1
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp one
      rw [mon_one]
      intro a
      have eq : diff (fun x : I → F => x i) a = fun _ => a i := by
        funext x
        change x i + a i + x i = a i
        rw [add_comm (x i), add_assoc, twice, add_zero]
      rw [eq, const_pol]
    obtain ⟨i,j,_,rfl⟩ := Finset.card_eq_two.mp (show s.card = 2 by omega)
    have a : ({i,j} : Finset I) = {i} ∪ {j} := by simp
    rw [a, ← mon_mul, mon_one, mon_one]
    let l : Dual F (I → F) := LinearMap.proj i
    let r : Dual F (I → F) := LinearMap.proj j
    exact quad_mul (V := I → F) l r
  · intro c g _ hg
    rcases (show ∀ u : F, u = 0 ∨ u = 1 by decide) c with rfl | rfl
    · rwa [zero_smul]
    · rwa [one_smul]

end Incidence.BooleanQuadratic
