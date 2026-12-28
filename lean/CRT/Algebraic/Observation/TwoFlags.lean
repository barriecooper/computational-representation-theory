module

public import CRT.Algebraic.Observation.KernelPlane

/-!
# Selecting one plane for two flags

An increasing and a decreasing family need not be transverse.
To delete one index, retain the required left and right subflags
in a common hyperplane. This avoids a generic-position hypothesis.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure.Flags
open Module Finset Submodule
variable {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
variable {ι : Type} [LinearOrder ι]
variable {W : Submodule ℂ E} {S : Finset ι} {F : ι → Submodule ℂ E}

/-- Fill out a subspace to a specified intermediate dimension. -/
theorem fill {U : Submodule ℂ E} {m : ℕ} (a : U ≤ W) (b : finrank ℂ U ≤ m)
    (c : m ≤ finrank ℂ W) : ∃ V : Submodule ℂ E, U ≤ V ∧ V ≤ W ∧ finrank ℂ V = m := by
  induction m, b using Nat.le_induction with
  | base => exact ⟨U,le_rfl,a,rfl⟩
  | succ m _ ih =>
    obtain ⟨V,l,r,d⟩ := ih (by omega)
    have e : ¬ W ≤ V := fun h => by have := finrank_mono h; omega
    obtain ⟨x,hx,nx⟩ := Set.not_subset.mp (show ¬ (W : Set E) ⊆ V from e)
    exact ⟨_,l.trans le_sup_left,sup_le r ((span_singleton_le_iff_mem x W).mpr hx),
      (finrank_sup_span_singleton nx).trans (by omega)⟩

/-- Position requirements relative to a selected list of flag levels. -/
def Meets (W : Submodule ℂ E) (S : Finset ι) (F : ι → Submodule ℂ E) :=
  ∀ i ∈ S, (S.filter (· ≤ i)).card ≤ finrank ℂ (W ⊓ F i : Submodule ℂ E)

private theorem trim (f : Monotone F) (h : Meets W S F) :
    ∃ U : Submodule ℂ E, U ≤ W ∧ finrank ℂ U = S.card ∧ Meets U S F ∧
      ∀ a, (∀ i ∈ S, i ≤ a) → U ≤ F a := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨⊥,bot_le,by simp,by simp [Meets],fun _ _ => bot_le⟩
  | insert a S m ih =>
    have z : a ∉ S := fun e => lt_irrefl _ (m a e)
    obtain ⟨U,u,d,r,b⟩ := ih fun i hi =>
      (card_le_card (filter_subset_filter _ (subset_insert a S))).trans
        (h i (mem_insert_of_mem hi))
    have t := h a (mem_insert_self a S)
    rw [filter_eq_self.mpr (by simp only [mem_insert]; rintro i (rfl|hi)
                               · exact le_rfl
                               · exact (m _ hi).le)] at t
    obtain ⟨V,l,w,v⟩ := fill (le_inf u (b a fun i hi => (m i hi).le))
      (by rw [d,card_insert_of_notMem z]; omega) t
    refine ⟨V,w.trans inf_le_left,v,?_,fun i hi =>
      (w.trans inf_le_right).trans (f (hi a (mem_insert_self _ _)))⟩
    intro i hi
    rcases mem_insert.mp hi with hi|hi
    · subst i
      exact (card_filter_le _ _).trans (v.ge.trans
        (finrank_mono (le_inf le_rfl (w.trans inf_le_right))))
    rw [filter_insert,ite_eq_right (not_le.mpr (m i hi))]
    exact (r i hi).trans (finrank_mono (inf_le_inf_right _ l))

private theorem keep (f : Monotone F) (h : Meets W S F) (d : finrank ℂ W = S.card)
    (j : ι) (hj : j ∈ S) :
    ∃ U : Submodule ℂ E, U ≤ W ∧ finrank ℂ U = (S.filter (· < j)).card ∧
      ∀ V : Submodule ℂ E, U ≤ V → V ≤ W → finrank ℂ V = (S.erase j).card →
        Meets V (S.erase j) F := by
  obtain ⟨U,u,r,b,_⟩ := trim (S := S.filter (· < j)) f fun i hi =>
    (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (h i (mem_filter.mp hi).1)
  refine ⟨U,u,r,fun V l w v i hi => ?_⟩
  obtain ⟨ne,si⟩ := mem_erase.mp hi
  rw [filter_erase]
  rcases ne.lt_or_gt with a|a
  · have e := b i (mem_filter.mpr ⟨si,a⟩)
    rw [filter_filter,filter_congr (show ∀ x ∈ S, x < j ∧ x ≤ i ↔ x ≤ i from
      fun x _ => ⟨And.right, fun p => ⟨p.trans_lt a,p⟩⟩)] at e
    exact (card_le_card (erase_subset _ _)).trans
      (e.trans (finrank_mono (inf_le_inf_right _ l)))
  have g := finrank_sup_add_finrank_inf_eq V (W ⊓ F i)
  rw [← inf_assoc,inf_eq_left.mpr w] at g
  have q := finrank_mono (sup_le w (inf_le_left (b := F i)))
  rw [card_erase_of_mem (mem_filter.mpr ⟨hj,a.le⟩)]
  rw [card_erase_of_mem hj] at v
  have := h i si
  omega

/-- Any sublist of feasible opposite flag positions can be imposed on
one plane of exactly the new list length. -/
theorem select {G : ι → Submodule ℂ E} (f : Monotone F) (g : Antitone G)
    (a : Meets W S F) (b : Meets (ι := ιᵒᵈ) W S G) (d : finrank ℂ W = S.card)
    (L : Finset ι) (l : L ⊆ S) :
    ∃ V : Submodule ℂ E, V ≤ W ∧ finrank ℂ V = L.card ∧ Meets V L F ∧
      Meets (ι := ιᵒᵈ) V L G := by
  induction S using Finset.strongInductionOn generalizing W with
  | _ S ih =>
    by_cases e : L = S
    · subst L; exact ⟨W,le_rfl,d,a,b⟩
    obtain ⟨j,hj,z⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨l,e⟩)
    obtain ⟨U,u,r,s⟩ := keep f a d j hj
    obtain ⟨T,t,p,q⟩ := keep (ι := ιᵒᵈ) g.dual_left b d j hj
    have sum : finrank ℂ (U ⊔ T : Submodule ℂ E) ≤ (S.erase j).card := by
      have w := finrank_sup_add_finrank_inf_eq U T
      have m : Disjoint (S.filter (· < j)) (S.filter (j < ·)) := by
        exact disjoint_left.mpr fun i x y =>
          (not_lt.mpr (mem_filter.mp x).2.le) (mem_filter.mp y).2
      have v : S.filter (· < j) ∪ S.filter (j < ·) ⊆ S.erase j := by
        intro i x
        simp only [mem_union,mem_filter,mem_erase] at *
        grind
      have h := card_le_card v
      rw [card_union_of_disjoint m] at h
      change finrank ℂ T = (S.filter (j < ·)).card at p
      omega
    obtain ⟨V,i,y,k⟩ := fill (sup_le u t) sum ((card_le_card (erase_subset _ _)).trans d.ge)
    obtain ⟨R,r',w⟩ := ih _ (erase_ssubset hj) (s V (le_sup_left.trans i) y k)
      (q V (le_sup_right.trans i) y k) k (subset_erase.mpr ⟨l,z⟩)
    exact ⟨R,r'.trans y,w⟩

end Incidence.Pure.Flags
