module

public import CRT.Boolean.Quadratic.Pinning

/-! # Representatives for closed spans of integral rank

Start with `Scale.spanning`, a linear Hall theorem for pairs. Closing a subspace under
a turn satisfying J² = I + J makes every new orbit contribute two dimensions
or none. Shrink one pair at a time while preserving all subset inequalities.
-/

@[expose] public section
namespace Incidence.BooleanQuadratic.Pairs.Orbit
open Module Submodule
variable {E I : Type} [AddCommGroup E] [Module F E]

/-- Span of a list of vectors on a finite index set. -/
def rows (a : I → E) (s : Finset I) : Submodule F E := ⨆ i ∈ s, F ∙ a i

/-- Two possible choices at every index. -/
def both (a b : I → E) (s : Finset I) := rows a s ⊔ rows b s

/-- Enlarge a subspace by its image under the turn. -/
def hull (J : E →ₗ[F] E) (A : Submodule F E) := A ⊔ A.map J

/-- Test a span by its individual rows. -/
theorem row_le {a : I → E} {s : Finset I} {P : Submodule F E} :
    rows a s ≤ P ↔ ∀ i ∈ s, a i ∈ P := by
  simp only [rows,iSup_le_iff,span_singleton_le_iff_mem]

/-- Test both lists simultaneously. -/
theorem both_le {a b : I → E} {s : Finset I} {P : Submodule F E} :
    both a b s ≤ P ↔ ∀ i ∈ s, a i ∈ P ∧ b i ∈ P := by
  simp only [both,sup_le_iff,row_le,forall_and]

variable {J : E →ₗ[F] E} {A P : Submodule F E}

/-- Every row belongs to its orbit span. -/
theorem inside (J : E →ₗ[F] E) (A : Submodule F E) : A ≤ hull J A := le_sup_left

private theorem turn (rot : ∀ x, J (J x) = x + J x) {x : E} (h : x ∈ hull J A) :
    J x ∈ hull J A := by
  obtain ⟨a,i,_,⟨b,j,rfl⟩,rfl⟩ := mem_sup.mp h
  rw [map_add,rot]
  exact add_mem (mem_sup_right (mem_map_of_mem i))
    (add_mem (mem_sup_left j) (mem_sup_right (mem_map_of_mem j)))

private theorem close_le (h : A ≤ P) (k : ∀ x ∈ P, J x ∈ P) : hull J A ≤ P :=
  sup_le h (by rintro _ ⟨x,i,rfl⟩; exact k _ (h i))

variable [FiniteDimensional F E]

/-- Two successive independent directions increase dimension by two. -/
theorem grow {x y : E} (hx : x ∉ A) (hy : y ∉ A ⊔ F ∙ x)
    (e : A ≤ P) (a : x ∈ P) (b : y ∈ P) : finrank F A + 2 ≤ finrank F P := by
  have i : (A ⊔ F ∙ x) ⊔ F ∙ y ≤ P := sup_le
    (sup_le e ((span_singleton_le_iff_mem _ _).mpr a)) ((span_singleton_le_iff_mem _ _).mpr b)
  have k := finrank_mono i
  rw [finrank_sup_span_singleton hy,finrank_sup_span_singleton hx] at k
  exact k

private theorem jump (rot : ∀ x, J (J x) = x + J x)
    (h : hull J A ≤ hull J P) (x : E) (i : x ∈ P) (n : x ∉ hull J A) :
    finrank F (hull J A) + 2 ≤ finrank F (hull J P) := by
  refine grow n (y := J x) ?_ h (inside _ _ i) (turn rot (inside _ _ i))
  intro e
  obtain ⟨z,k,_,r,t⟩ := mem_sup.mp e
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp r
  rcases (show ∀ v : F, v=0 ∨ v=1 by decide) c with rfl|rfl
  · rw [zero_smul,add_zero] at t
    rw [t] at k
    have u := turn rot k
    rw [rot] at u
    exact n (by simpa only [add_assoc,twice,add_zero] using add_mem u k)
  rw [one_smul] at t
  have u := congrArg J t
  rw [map_add,rot] at u
  exact n ((add_right_cancel u : J z = x) ▸ turn rot k)

private theorem parity (rot : ∀ x, J (J x) = x + J x) (A : Submodule F E)
    (k : ℕ) (le : 2*k ≤ finrank F (hull J A)) :
    ∃ B, hull J B ≤ hull J A ∧ finrank F (hull J B) = 2*k := by
  induction k with
  | zero => exact ⟨⊥,by rw [hull,Submodule.map_bot,sup_bot_eq]; exact bot_le,by rw [hull,Submodule.map_bot,sup_bot_eq,finrank_bot,Nat.mul_zero]⟩
  | succ k ih =>
    obtain ⟨B,i,e⟩ := ih (by omega)
    obtain ⟨x,h,n⟩ := Set.not_subset.mp (show ¬ (A : Set E) ⊆ hull J B by
      intro v
      have := finrank_mono (close_le (show A ≤ hull J B from v) (fun _ => turn rot))
      omega)
    let C := B ⊔ F ∙ x
    have b : B ≤ C := le_sup_left
    have c : x ∈ C := mem_sup_right (mem_span_singleton_self _)
    have u := jump rot (close_le (b.trans (inside J C)) fun _ => turn rot) x c n
    have sub : C ≤ hull J A := sup_le ((inside J B).trans i)
      ((span_singleton_le_iff_mem _ _).mpr (inside _ _ h))
    refine ⟨C,close_le sub (fun _ => turn rot),?_⟩
    have eq : hull J C = hull J B ⊔ F ∙ x ⊔ F ∙ J x := by
      simp only [hull,C,Submodule.map_sup,Submodule.map_span,Set.image_singleton]
      ac_rfl
    have bound (P : Submodule F E) (y : E) : finrank F ↥(P ⊔ F ∙ y) ≤ finrank F P + 1 := by
      by_cases t : y ∈ P
      · rw [sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr t)]; omega
      exact (finrank_sup_span_singleton t).le
    have d := bound (hull J B) x
    have v := bound (hull J B ⊔ F ∙ x) (J x)
    rw [eq] at u ⊢
    omega

private theorem even (rot : ∀ x, J (J x) = x + J x) (A : Submodule F E)
    (k : ℕ) (le : 2*k ≤ finrank F (hull J A)) (lt : finrank F (hull J A) < 2*k+2) :
    finrank F (hull J A) = 2*k := by
  obtain ⟨B,i,e⟩ := parity rot A k le
  by_cases h : A ≤ hull J B
  · have := finrank_mono (close_le h fun _ => turn rot)
    omega
  obtain ⟨x,m,n⟩ := Set.not_subset.mp (show ¬ (A : Set E) ⊆ hull J B from h)
  have := jump rot i x m n
  omega

variable [DecidableEq I] {s : Finset I} {a b : I → E}

/-- Every subfamily supplies at least two binary dimensions per index. -/
def Room (J : E →ₗ[F] E) (a b : I → E) (s : Finset I) :=
  ∀ t : Finset I, t ⊆ s → 2*t.card ≤ finrank F (hull J (both a b t))

/-- Allow a common shortage of d orbits in the subset test. -/
def Reserve (J : E →ₗ[F] E) (a b : I → E) (s : Finset I) (d : ℕ) :=
  ∀ t : Finset I, t ⊆ s → 2*t.card ≤ finrank F (hull J (both a b t)) + 2*d

variable {δ : ℕ}

/-- A span enlargement with an integral rank measured in units of d.
The sum law ensures submodularity after rescaling. -/
structure Scale (C : Submodule F E → Submodule F E) (d : ℕ) : Prop where
  /-- Deleting a pair costs at most two binary dimensions. -/
  size : 2 ≤ d
  /-- Closing keeps the given rows. -/
  incl : ∀ A, A ≤ C A
  /-- Closing the union amounts to summing closed spans. -/
  join : ∀ A B, C (A ⊔ B) = C A ⊔ C B
  /-- Every closed dimension is a whole number of units. -/
  units : ∀ A, d ∣ finrank F (C A)

/-- The part of a scale needed for shrinking. Allows unit rank and a
fixed contracted subspace. -/
structure Grade (C : Submodule F E → Submodule F E) (d : ℕ) : Prop where
  /-- A positive rank step. -/
  pos : 1 ≤ d
  /-- Closing preserves binary sums. -/
  join : ∀ A B, C (A ⊔ B) = C A ⊔ C B
  /-- All closed ranks are integral in this unit. -/
  units : ∀ A, d ∣ finrank F (C A)

omit [FiniteDimensional F E] in
/-- Forget the two-dimension deletion estimate. -/
theorem Scale.grade {C : Submodule F E → Submodule F E} {d : ℕ} (law : Scale C d) :
    Grade C d := ⟨le_trans (by decide : 1 ≤ 2) law.size, law.join, law.units⟩

namespace Grade
variable {C : Submodule F E → Submodule F E} {d : ℕ} (law : Grade C d)
include law

omit [FiniteDimensional F E] in
/-- Enlarging the input cannot shrink its closure. -/
theorem mono (h : A ≤ P) : C A ≤ C P := by
  have := law.join A P
  rw [sup_eq_right.mpr h] at this
  exact sup_eq_right.mp this.symm

/-- Subset condition with a fixed demand and allowance in rank units. -/
def Enough (C : Submodule F E → Submodule F E) (d : ℕ)
    (a b : I → E) (s : Finset I) (δ demand : ℕ) :=
  ∀ t : Finset I, t ⊆ s → d*t.card + d*demand ≤ finrank F (C (both a b t)) + d*δ

variable {demand : ℕ}

private theorem failed (h : Enough C d a b s δ demand)
    (i : I) (e : ¬ Enough C d a (Function.update b i (a i)) s δ demand) :
    ∃ u ⊆ s, i ∈ u ∧
      finrank F (C (both a (Function.update b i (a i)) u)) + d*δ + d ≤ d*u.card + d*demand := by
  unfold Enough at e
  push Not at e
  obtain ⟨u,j,k⟩ := e
  let P := both a (Function.update b i (a i)) u
  have mem := both_le.mp (show P ≤ P from le_rfl)
  refine ⟨u,j,?_,?_⟩
  · by_contra n
    have sub : both a b u ≤ P := both_le.mpr fun x r => by
      simpa [Function.update_of_ne (show x ≠ i by rintro rfl; contradiction)] using mem x r
    exact k.not_ge ((h u j).trans (Nat.add_le_add_right (finrank_mono (law.mono sub)) _))
  obtain ⟨r,eq⟩ := law.units P
  change finrank F (C P) + d*δ < _ at k
  rw [eq,← Nat.mul_add,← Nat.mul_add] at k
  change finrank F (C P) + d*δ + d ≤ _
  rw [eq,← Nat.mul_add,← Nat.mul_succ,← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (Nat.lt_of_mul_lt_mul_left k)

omit law [FiniteDimensional F E] [DecidableEq I] in
private theorem flip (h : Enough C d a b s δ demand) : Enough C d b a s δ demand := by
  intro u i
  rw [both,sup_comm,← both]; exact h u i

-- Both failed subsets contain i. Adding the shrunk spans restores the
-- full pair on the union, losing just i from the intersection.
private theorem one (h : Enough C d a b s δ demand) {i} :
    Enough C d a (Function.update b i (a i)) s δ demand ∨
    Enough C d (Function.update a i (b i)) b s δ demand := by
  by_contra! no
  obtain ⟨u,j,n,p⟩ := law.failed h i no.1
  obtain ⟨v,k,m,q⟩ := law.failed (flip h) i (fun y => no.2 (flip y))
  let P := both a (Function.update b i (a i)) u
  let Q := both b (Function.update a i (b i)) v
  have l := both_le.mp (le_refl P)
  have r := both_le.mp (le_refl Q)
  have un : both a b (u ∪ v) ≤ P ⊔ Q := by
    apply both_le.mpr
    intro x hx
    by_cases t : x = i
    · subst x; exact ⟨mem_sup_left (l i n).1,mem_sup_right (r i m).1⟩
    rcases Finset.mem_union.mp hx with z|z
    · have e := l x z
      rw [Function.update_of_ne t] at e
      exact ⟨mem_sup_left e.1,mem_sup_left e.2⟩
    have e := r x z
    rw [Function.update_of_ne t] at e
    exact ⟨mem_sup_right e.2,mem_sup_right e.1⟩
  have inter : both a b ((u ∩ v).erase i) ≤ P ⊓ Q := by
    apply both_le.mpr
    intro x hx
    obtain ⟨t,hx⟩ := Finset.mem_erase.mp hx
    have e := l x (Finset.mem_inter.mp hx).1
    have f := r x (Finset.mem_inter.mp hx).2
    rw [Function.update_of_ne t] at e f
    exact ⟨⟨e.1,f.2⟩,⟨e.2,f.1⟩⟩
  have a₁ := law.mono un
  rw [law.join] at a₁
  have a₂ := le_inf (law.mono (inter.trans inf_le_left)) (law.mono (inter.trans inf_le_right))
  have lt := (h _ (Finset.union_subset j k)).trans (Nat.add_le_add_right (finrank_mono a₁) _)
  have le := (h _ ((Finset.erase_subset _ _).trans (Finset.inter_subset_left.trans j))).trans
    (Nat.add_le_add_right (finrank_mono a₂) _)
  have eq := finrank_sup_add_finrank_inf_eq (C P) (C Q)
  have card := congrArg (d * ·) (Finset.card_union_add_card_inter u v)
  rw [← Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨n,m⟩)] at card
  simp only [Nat.mul_add,Nat.mul_one] at card
  change finrank F (C P) + _ + _ ≤ _ at p
  change finrank F (C Q) + _ + _ ≤ _ at q
  have := law.pos
  omega

/-- Shrink pairs to representatives preserving the total target. -/
theorem choose (h : Enough C d a b s δ demand) :
    ∃ f : I → E, (∀ i ∈ s, f i = a i ∨ f i = b i) ∧
      d*s.card + d*demand ≤ finrank F (C (rows f s)) + d*δ := by
  suffices ∀ t : Finset I, t ⊆ s →
      ∃ c d', Enough C d c d' s δ demand ∧ (∀ i ∈ t, c i = d' i ∧ (c i = a i ∨ c i = b i)) ∧
        ∀ i ∉ t, c i = a i ∧ d' i = b i by
    obtain ⟨c,d,r,k,_⟩ := this s le_rfl
    have e : rows d s ≤ rows c s := row_le.mpr fun i m => by
      rw [← (k i m).1]; exact row_le.mp (show rows c s ≤ rows c s from le_rfl) i m
    have v := r s le_rfl
    rw [both,sup_eq_left.mpr e] at v
    exact ⟨c,fun i m => (k i m).2,v⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun _ => ⟨a,b,h,by simp,by simp⟩
  | @insert i t hi ih =>
    intro sub
    obtain ⟨m,z⟩ := Finset.insert_subset_iff.mp sub
    obtain ⟨c,d,r,k,w⟩ := ih z
    have u := w i hi
    rcases law.one (i := i) r with y|y
    · refine ⟨_,_,y,?_,?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|j'
        · exact ⟨by simp,.inl u.1⟩
        rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
        exact k j j'
      intro j hj
      simp only [Finset.mem_insert,not_or] at hj
      rw [Function.update_of_ne hj.1]
      exact w j hj.2
    refine ⟨_,_,y,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|j'
      · simp [u]
      rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
      exact k j j'
    intro j hj
    simp only [Finset.mem_insert,not_or] at hj
    rw [Function.update_of_ne hj.1]
    exact w j hj.2

end Grade

namespace Scale

omit [FiniteDimensional F E] in
/-- Scale monotonicity from preservation of joins. -/
theorem mono {C : Submodule F E → Submodule F E} {d : ℕ} (law : Scale C d)
    (h : A ≤ P) : C A ≤ C P := law.grade.mono h

end Scale

/-- A turn satisfying the irreducible quadratic supplies units of two. -/
theorem binary (rot : ∀ x, J (J x) = x + J x) : Scale (hull J) 2 := by
  refine ⟨le_rfl,inside J,fun A B => ?_,fun A => ?_⟩
  · simp only [hull,Submodule.map_sup]
    ac_rfl
  exact ⟨_,even rot A (finrank F (hull J A) / 2) (by omega) (by omega)⟩

/-- Choose representatives with the allowed shortage of binary orbits. -/
theorem selectReserve (rot : ∀ x, J (J x) = x + J x) (h : Reserve J a b s δ) :
    ∃ f : I → E, (∀ i ∈ s, f i = a i ∨ f i = b i) ∧
      2*s.card ≤ finrank F (hull J (rows f s)) + 2*δ :=
  by simpa using (binary rot).grade.choose (a := a) (b := b) (s := s) (δ := δ) (demand := 0) (by simpa [Grade.Enough,Reserve] using h)

/-- With no shortage, the representatives and their turns are independent. -/
theorem select (rot : ∀ x, J (J x) = x + J x) (h : Room J a b s) :
    ∃ f : I → E, (∀ i ∈ s, f i = a i ∨ f i = b i) ∧
      2*s.card ≤ finrank F (hull J (rows f s)) :=
  selectReserve (δ := 0) rot h

/-- At most one dimension per listed row, allowing repetitions. -/
theorem rowBound {I E : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (f : I → E) (s : Finset I) : finrank F (rows f s) ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [show rows f ∅ = ⊥ by simp [rows],finrank_bot]; exact Nat.zero_le _
  | @insert i s n ih =>
    have eq : rows f (insert i s) = rows f s ⊔ F ∙ f i := by
      refine le_antisymm (row_le.mpr ?_) (sup_le (row_le.mpr ?_)
        ((span_singleton_le_iff_mem _ _).mpr
          (row_le.mp (le_refl (rows f (insert i s))) i (Finset.mem_insert_self _ _))))
      · intro j h
        rcases Finset.mem_insert.mp h with rfl|m
        · exact mem_sup_right (mem_span_singleton_self _)
        exact mem_sup_left (row_le.mp (le_refl (rows f s)) _ m)
      exact fun j m => row_le.mp (le_refl (rows f (insert i s))) j (Finset.mem_insert_of_mem m)
    rw [eq,Finset.card_insert_of_notMem n]
    by_cases e : f i ∈ rows f s
    · rw [sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr e)]; omega
    rw [finrank_sup_span_singleton e]
    omega

omit [DecidableEq I] in
/-- Two binary rows per occurrence give the deletion estimate. -/
theorem pairBound (a b : I → E) (s : Finset I) :
    finrank F (both a b s) ≤ 2*s.card := by
  have h := finrank_sup_add_finrank_inf_eq (rows a s) (rows b s)
  unfold both
  have := rowBound a s
  have := rowBound b s
  omega

/-- Any integral scale at least two admits a spanning prescription.
The allowance is the excess of the pair count over the ambient rank. -/
theorem Scale.spanning {C : Submodule F E → Submodule F E} {d : ℕ}
    (law : Scale C d) (full : both a b s = ⊤) :
    ∃ f : I → E, (∀ i ∈ s, f i = a i ∨ f i = b i) ∧ C (rows f s) = ⊤ := by
  obtain ⟨k,ev⟩ := law.units ⊤
  rw [top_unique (law.incl ⊤),finrank_top] at ev
  have size := pairBound a b s
  rw [full,finrank_top] at size
  have pos := law.size
  have cnt := Nat.mul_le_mul_right s.card pos
  have ks := Nat.le_of_mul_le_mul_left (ev.ge.trans (size.trans cnt)) (by omega)
  let δ := s.card - k
  have bal : d*s.card = finrank F E + d*δ := by
    rw [ev,← Nat.mul_add,Nat.add_sub_of_le ks]
  have reserve : Grade.Enough C d a b s δ 0 := by
    intro t sub
    rw [Nat.mul_zero,add_zero]
    have e : both a b s ≤ C (both a b t) ⊔ both a b (s \ t) := by
      apply both_le.mpr
      intro i hi
      by_cases k : i ∈ t
      · have z := both_le.mp (law.incl (both a b t)) i k
        exact ⟨mem_sup_left z.1,mem_sup_left z.2⟩
      have z := both_le.mp (le_refl (both a b (s \ t))) i (Finset.mem_sdiff.mpr ⟨hi,k⟩)
      exact ⟨mem_sup_right z.1,mem_sup_right z.2⟩
    have h := finrank_mono e
    rw [full,finrank_top] at h
    have q := pairBound a b (s \ t)
    have j := finrank_sup_add_finrank_inf_eq (C (both a b t)) (both a b (s \ t))
    rw [Finset.card_sdiff_of_subset sub] at q
    have := Finset.card_le_card sub
    have q' := q.trans (Nat.mul_le_mul_right _ pos)
    rw [Nat.mul_sub] at q'
    have := Nat.mul_le_mul_left d (Finset.card_le_card sub)
    omega
  obtain ⟨r,c,t⟩ := law.grade.choose reserve
  refine ⟨r,c,eq_top_of_finrank_eq ?_⟩
  have := (C (rows r s)).finrank_le
  omega

/-- The orbit span of one representative per pair can fill the space
whenever the original pairs span it over the binary field. Dependencies
among the original pairs are permitted. -/
theorem spanning (rot : ∀ x, J (J x) = x + J x) (full : both a b s = ⊤) :
    ∃ f : I → E, (∀ i ∈ s, f i = a i ∨ f i = b i) ∧ hull J (rows f s) = ⊤ := by
  exact (binary rot).spanning full

end Incidence.BooleanQuadratic.Pairs.Orbit
