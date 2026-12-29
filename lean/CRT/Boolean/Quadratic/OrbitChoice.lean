module

public import CRT.Boolean.Quadratic.Pinning

/-! # Independent representatives for order-three orbits

Binary form of the linear Hall theorem for pairs. Closing a subspace under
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

private theorem obstruction (rot : ∀ x, J (J x) = x + J x)
    (h : Room J a b s) (i : I) (e : ¬ Room J a (Function.update b i (a i)) s) :
    ∃ t ⊆ s, i ∉ t ∧ finrank F (hull J (both a b t)) < 2*t.card+2 ∧
      a i ∈ hull J (both a b t) := by
  unfold Room at e
  push Not at e
  obtain ⟨u,j,k⟩ := e
  let P := both a (Function.update b i (a i)) u
  have mem := both_le.mp (show P ≤ P from le_rfl)
  have d : i ∈ u := by
    by_contra n
    have sub : both a b u ≤ P := both_le.mpr fun x r => by
      simpa [Function.update_of_ne (show x ≠ i by rintro rfl; contradiction)] using mem x r
    exact k.not_ge ((h u j).trans (finrank_mono
      (close_le (sub.trans (inside J P)) fun _ => turn rot)))
  let t := u.erase i
  have ss : t ⊆ s := (Finset.erase_subset _ _).trans j
  have sub : both a b t ≤ P := both_le.mpr fun x r => by
    obtain ⟨n,z⟩ := Finset.mem_erase.mp r
    simpa [Function.update_of_ne n] using mem x z
  have r := close_le (sub.trans (inside J P)) (fun _ => turn rot)
  have v := finrank_mono r
  have count : u.card = t.card+1 := (Finset.card_erase_add_one d).symm
  change finrank F (hull J P) < 2*u.card at k
  refine ⟨t,ss,Finset.notMem_erase _ _,by omega,?_⟩
  by_contra n
  have := jump rot r _ (mem i d).1 n
  have := h t ss
  omega


omit [FiniteDimensional F E] [DecidableEq I] in
private theorem flip (h : Room J a b s) : Room J b a s := by
  intro u i
  rw [both,sup_comm,← both]; exact h u i

-- Two failed choices would give two tight subsets. Their union admits the
-- entire pair at no additional dimension, contradicting the subset bound.
private theorem one (rot : ∀ x, J (J x) = x + J x) (h : Room J a b s) {i} (hi : i ∈ s) :
    Room J a (Function.update b i (a i)) s ∨ Room J (Function.update a i (b i)) b s := by
  by_contra! no
  obtain ⟨u,j,n,p,e⟩ := obstruction rot h i no.1
  obtain ⟨v,k,m,q,d⟩ := obstruction rot (flip h) i (fun y => no.2 (flip y))
  rw [both,sup_comm,← both] at q d
  let P := hull J (both a b u)
  let Q := hull J (both a b v)
  have l : hull J (both a b (insert i (u ∪ v))) ≤ P ⊔ Q := by
    apply close_le
    · apply both_le.mpr
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|r
      · exact ⟨mem_sup_left e,mem_sup_right d⟩
      rcases Finset.mem_union.mp r with z|z
      · have t := both_le.mp (inside J (both a b u)) x z
        exact ⟨mem_sup_left t.1,mem_sup_left t.2⟩
      have t := both_le.mp (inside J (both a b v)) x z
      exact ⟨mem_sup_right t.1,mem_sup_right t.2⟩
    rintro _ hz
    obtain ⟨w,r,y,t,rfl⟩ := mem_sup.mp hz
    rw [map_add]
    exact mem_sup.mpr ⟨_,turn rot r,_,turn rot t,rfl⟩
  have z : hull J (both a b (u ∩ v)) ≤ P ⊓ Q := by
    apply close_le
    · apply both_le.mpr
      intro x hx
      have r := both_le.mp (inside J (both a b u)) x (Finset.mem_inter.mp hx).1
      have t := both_le.mp (inside J (both a b v)) x (Finset.mem_inter.mp hx).2
      exact ⟨⟨r.1,t.1⟩,⟨r.2,t.2⟩⟩
    exact fun _ hx => ⟨turn rot hx.1,turn rot hx.2⟩
  have lt := (h _ (Finset.insert_subset hi (Finset.union_subset j k))).trans (finrank_mono l)
  have le := (h _ (Finset.inter_subset_left.trans j)).trans (finrank_mono z)
  rw [Finset.card_insert_of_notMem (by simp [n,m])] at lt
  have eu := even rot _ _ (h u j) p
  have ev := even rot _ _ (h v k) q
  have eq := finrank_sup_add_finrank_inf_eq P Q
  have card := Finset.card_union_add_card_inter u v
  change finrank F P < _ at p
  change finrank F Q < _ at q
  change finrank F P = 2*u.card at eu
  change finrank F Q = 2*v.card at ev
  omega

/-- Choose one of each pair so that the chosen vectors and their turns
jointly supply at least twice the number of indices in dimension. -/
theorem select (rot : ∀ x, J (J x) = x + J x) (h : Room J a b s) :
    ∃ f : I → E, (∀ i ∈ s, f i = a i ∨ f i = b i) ∧
      2*s.card ≤ finrank F (hull J (rows f s)) := by
  suffices ∀ t : Finset I, t ⊆ s →
      ∃ c d, Room J c d s ∧ (∀ i ∈ t, c i = d i ∧ (c i = a i ∨ c i = b i)) ∧
        ∀ i ∉ t, c i = a i ∧ d i = b i by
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
    rcases one rot r m with y|y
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

end Incidence.BooleanQuadratic.Pairs.Orbit
