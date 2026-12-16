module

public import CRT.Boolean.Quadratic.Cancellation

/-!
# Converting a rank flag into a shared wedge budget

Keep the internal wedges and complete to a basis using low-rank classes.
Each missing direction then costs at most one more than the defect.
-/

@[expose] public section

namespace Incidence.BooleanQuadratic

open Module Submodule
variable {V : Type} [AddCommGroup V] [Module F V] {A G : Space V} {s : ℕ}

/-- Concatenating two product lists computes the sum of their spans. -/
theorem Wedges.join {n : ℕ} (g : Wedges s G) (t : Wedges n A) :
    Wedges (s+n) (G ⊔ A) := by
  induction t with
  | nil => simpa
  | cons _ l r ih =>
    rw [← sup_assoc, ← Nat.add_assoc]
    exact .cons ih l r

variable [Fintype V]

/-- Starting with any internal wedge family, each still missing dimension
can be bought separately at the rank threshold. -/
theorem RankGenerated.cover {k : ℕ} (h : RankGenerated A (2*k)) (n : ℕ)
    (G : Space V) (s : ℕ) (g : Wedges s G)
    (d : finrank F A ≤ finrank F (A ⊓ G : Space V) + n) :
    ∃ m ≤ s+k*n, ∃ T, Wedges m T ∧ A ≤ T := by
  induction n generalizing G s with
  | zero =>
    have eq := Submodule.eq_of_le_of_finrank_le (show A ⊓ G ≤ A from inf_le_left) (by omega)
    exact ⟨s,by simp,G,g,eq ▸ (show A ⊓ G ≤ G from inf_le_right)⟩
  | succ n ih =>
    by_cases sub : A ≤ G
    · exact ⟨s,Nat.le_add_right _ _,G,g,sub⟩
    obtain ⟨q,u,a,b,c⟩ : ∃ q, ∃ u : Quad q, pol q ∈ A ∧ polarRank u ≤ 2*k ∧ pol q ∉ G := by
      by_contra! hn
      exact sub (h G hn)
    obtain ⟨j,P,t,m,r⟩ := scalar_cover u
    let B := A ⊓ G
    have out : pol q ∉ B := fun e => c e.2
    have inc : B ⊔ span F {pol q} ≤ A ⊓ (G ⊔ P) :=
      sup_le (inf_le_inf_left _ le_sup_left)
        ((span_singleton_le_iff_mem _ _).mpr ⟨a,mem_sup_right m⟩)
    have e := finrank_mono inc
    rw [finrank_sup_span_singleton (K := F) (V := V → V → F) (p := B) (v := pol q) out] at e
    unfold B at e
    obtain ⟨l,hl,T,w,x⟩ := ih _ _ (g.join t) (by omega)
    exact ⟨l,by rw [Nat.mul_succ]; omega,T,w,x⟩

/-- Cover the actual final core from an internal wedge basis, then restrict
the free readout to the requested outputs. No rank flag on their span is needed. -/
theorem Trace.parallel_budget {ι : Type} {q : ι → V → F} (hq : ∀ i, Quad (q i))
    (t : Trace false s A) (read : required q ≤ A)
    (basis : Wedges (finrank F G) G) (inside : G ≤ core A) :
    ∃ m ≤ finrank F G + (defect A + 1) * (finrank F (core A) - finrank F G),
      Computes true q m := by
  have sub : required q ≤ core A := le_inf read (span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact (mem_additive _).mpr (hq i)))
  obtain ⟨m,b,T,w,u⟩ := t.rank_flag.cover (finrank F (core A) - finrank F G)
    G _ basis (by rw [inf_eq_right.mpr inside]; omega)
  exact ⟨m,b,T,parallel_iff.mpr w,sub.trans u⟩

/-- In a strict one-spare comparison the required space itself must
have rank-four generators. A codimension-one wedge family then suffices
to match the sequential cost. -/
theorem codim_one_no_saving {ι : Type} {q : ι → V → F} (hq : ∀ i, Quad (q i))
    (t : Computes false q s) (budget : s ≤ finrank F (required q) + 1)
    (g : Wedges (finrank F G) G) (e : G ≤ required q)
    (d : finrank F (required q) ≤ finrank F G + 1) :
    ∃ m ≤ s, Computes true q m := by
  by_cases tight : s ≤ finrank F (required q)
  · exact ⟨s,le_rfl,saturated hq t tight⟩
  by_cases par : Computes true q s
  · exact ⟨s,le_rfl,par⟩
  have h : RankGenerated (required q) (2*2) :=
    by_contra fun a => par (rank_four_obstruction hq t budget a)
  by_cases eq : required q ≤ G
  · exact ⟨_,(finrank_mono e).trans (dimension_bound t),G,parallel_iff.mpr g,eq⟩
  have lt : finrank F G < finrank F (required q) := by
    by_contra! he
    exact eq (Submodule.eq_of_le_of_finrank_le e he).ge
  obtain ⟨m,b,T,w,u⟩ := h.cover 1 G _ g (by rw [inf_eq_right.mpr e]; exact d)
  exact ⟨m,by omega,T,parallel_iff.mpr w,u⟩

end Incidence.BooleanQuadratic
