module

public import CRT.Representations.Feedback.StableDefect

/-!
# Optimal invertible correction

The correction width counts independent scalar channels at each editable
edge. A simultaneous complement permits a lift of exactly the visible
rank even if the original map does not descend to the quotient.
-/

@[expose] public section

noncomputable section
namespace Incidence.Connection

open LinearMap Module LinearMessage

variable {F V Y : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup Y] [Module F Y]

variable [FiniteDimensional F V]

private theorem outside (A B : Submodule F V) (a : A ≠ ⊤) (b : B ≠ ⊤) :
    ∃ x, x ∉ A ∧ x ∉ B := by
  obtain ⟨x,hx⟩ := A.exists_of_finrank_lt (Submodule.finrank_lt a)
  obtain ⟨y,hy⟩ := B.exists_of_finrank_lt (Submodule.finrank_lt b)
  have xa : x ∉ A := by simpa using hx 1 one_ne_zero
  have yb : y ∉ B := by simpa using hy 1 one_ne_zero
  by_cases xb : x ∈ B
  · by_cases ya : y ∈ A
    · exact ⟨x+y,fun h => xa (by simpa using A.sub_mem h ya),
        fun h => yb (by simpa using B.sub_mem h xb)⟩
    exact ⟨y,ya,yb⟩
  exact ⟨x,xa,xb⟩

omit [FiniteDimensional F V] in
private theorem enlarge {C A : Submodule F V} (h : Disjoint C A) {x : V}
    (hx : x ∉ C ⊔ A) : Disjoint (C ⊔ Submodule.span F {x}) A := by
  apply Submodule.disjoint_def.mpr
  intro z hz ha
  obtain ⟨c,hc,d,hd,rfl⟩ := Submodule.mem_sup.mp hz
  have m : d ∈ C ⊔ A := by
    exact Submodule.mem_sup.mpr ⟨-c,C.neg_mem hc,c+d,ha,by simp⟩
  have eq := Submodule.disjoint_def.mp
    (Submodule.disjoint_span_singleton_of_notMem hx) d m hd
  rw [eq,add_zero] at ha ⊢
  exact Submodule.disjoint_def.mp h _ hc ha

/-- Two subspaces of the same dimension have a common complement over any field. -/
theorem common (A B : Submodule F V) (dim : finrank F A = finrank F B) :
    ∃ C, IsCompl C A ∧ IsCompl C B := by
  classical
  let P := fun n => ∃ C : Submodule F V, Disjoint C A ∧ Disjoint C B ∧ finrank F C = n
  obtain ⟨C,a,b,d⟩ := Nat.findGreatest_spec (P := P)
    (Submodule.finrank_le (⊥ : Submodule F V)) ⟨⊥,disjoint_bot_left,disjoint_bot_left,rfl⟩
  suffices big : finrank F V ≤ finrank F C + finrank F A from
    ⟨C,(Submodule.isCompl_iff_disjoint _ _ big).mpr a,
      (Submodule.isCompl_iff_disjoint _ _ (dim ▸ big)).mpr b⟩
  by_contra! small
  have proper (L : Submodule F V) (eq : finrank F A = finrank F L) : C ⊔ L ≠ ⊤ := by
    intro top
    have h := Submodule.finrank_sup_add_finrank_inf_eq C L
    rw [top,finrank_top] at h
    omega
  obtain ⟨x,h,k⟩ := outside _ _ (proper A rfl) (proper B dim)
  let D := C ⊔ Submodule.span F {x}
  have larger : C < D := lt_of_le_of_ne le_sup_left (by
    intro e
    have m : x ∈ D := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x))
    exact h (Submodule.mem_sup_left (e.symm ▸ m : x ∈ C)))
  exact (Submodule.finrank_lt_finrank_of_lt larger).not_ge (d.symm ▸
    Nat.le_findGreatest (P := P) (Submodule.finrank_le D) ⟨D,enlarge a h,enlarge b k,rfl⟩)

/-- Exact channel interpretation for any additive correction, sent then subtracted. -/
theorem channels (B : Module.End F V) :
    IsLeast {k : ℕ | ∃ (E : V →ₗ[F] (Fin k → F)) (D : (Fin k → F) →ₗ[F] V),
      ∀ x, D (E x) = B x} (price B) := by
  refine ⟨⟨packet B,unpack B,roundtrip B⟩,?_⟩
  rintro k ⟨E,D,h⟩
  exact width _ E ⟨D.comp (range E).subtype,h⟩

/-- Visible dimension of a difference after quotienting by the invisible space. -/
def visible (K : Submodule F V) (B : V →ₗ[F] V) := price (K.mkQ.comp B)

/-- Enlarging the invisible space can only decrease the visible rank. -/
theorem dimmer {K L : Submodule F V} (h : K ≤ L) (B : Module.End F V) :
    visible L B ≤ visible K B := by
  apply lower _ _ ((factor _ _).mpr ?_)
  rw [ker_comp,ker_comp,Submodule.ker_mkQ,Submodule.ker_mkQ]
  exact Submodule.comap_mono h

variable (K : Submodule F V) (H : V ≃ₗ[F] V)

/-- Replacement acts trivially after observation. -/
def fixes (G : V ≃ₗ[F] V) := ∀ x, K.mkQ (G x) = K.mkQ x

/-- A feasible edit supplies the whole visible discrepancy. -/
theorem unavoidable (G : V ≃ₗ[F] V) (h : fixes K G) :
    visible K (H.toLinearMap - LinearMap.id) ≤ price (H.toLinearMap - G.toLinearMap) := by
  apply lower _ _ ((factor _ _).mpr ?_)
  intro x hx
  have e : H x = G x := sub_eq_zero.mp (mem_ker.mp hx)
  exact mem_ker.mpr (by change K.mkQ (H x - x) = 0; rw [map_sub,e,h,sub_self])

/-- Lift the projected discrepancy along a common complement. If the repaired
output vanishes, the input is in K and its image is in both H(K) and the complement. -/
theorem repair : IsLeast {n | ∃ G : V ≃ₗ[F] V, fixes K G ∧
    price (H.toLinearMap - G.toLinearMap) = n} (visible K (H.toLinearMap - LinearMap.id)) := by
  obtain ⟨C,a,b⟩ := common K (K.map H.toLinearMap) (H.finrank_map_eq K).symm
  let S := C.subtype.comp (K.quotientEquivOfIsCompl C a.symm).toLinearMap
  let D := K.mkQ.comp (H.toLinearMap - LinearMap.id)
  let G := H.toLinearMap - S.comp D
  have f (x : V) : K.mkQ (G x) = K.mkQ x := by
    change K.mkQ (H x - S (D x)) = _
    have split : K.mkQ (S (D x)) = D x :=
      Submodule.mk_quotientEquivOfIsCompl_apply a.symm _
    rw [map_sub,split]
    change K.mkQ (H x) - K.mkQ (H x - x) = _
    rw [map_sub,sub_sub_cancel]
  have inj : Function.Injective G := by
    apply ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    have z := mem_ker.mp hx
    have m : x ∈ K := (Submodule.Quotient.mk_eq_zero K).mp
      ((f x).symm.trans (by rw [z,map_zero]))
    have hc : H x ∈ C := by
      have eq : H x = S (D x) := sub_eq_zero.mp z
      rw [eq]
      exact (K.quotientEquivOfIsCompl C a.symm (D x)).property
    exact H.injective ((Submodule.disjoint_def.mp b.disjoint _ hc ⟨x,m,rfl⟩).trans
      (map_zero H).symm)
  let U := LinearEquiv.ofInjectiveEndo G inj
  refine ⟨⟨U,f,le_antisymm ?_ (unavoidable K H U f)⟩,?_⟩
  · change price (H.toLinearMap - (H.toLinearMap - S.comp D)) ≤ price D
    rw [sub_sub_cancel]
    exact lower _ _ ⟨S.comp (range D).subtype,fun _ => rfl⟩
  · rintro _ ⟨U,h,rfl⟩
    exact unavoidable K H U h

/-- A zero visible rank is exactly complete invisibility, also at singular quotients. -/
theorem hidden (B : Module.End F V) : visible K B = 0 ↔ range B ≤ K := by
  have supply : Supplies (K.mkQ.comp B) (0 : V →ₗ[F] V) :=
    ⟨0,fun _ => rfl⟩
  unfold visible
  rw [← silent (F := F) (V := V) (Y := V),tight _ _ supply,ker_zero,ker_comp,
    Submodule.ker_mkQ,eq_top_iff]
  constructor
  · rintro h _ ⟨x,rfl⟩
    exact h (show x ∈ (⊤ : Submodule F V) from trivial)
  · exact fun h x _ => h ⟨x,rfl⟩

variable {E : Type} [Fintype E]

/-- Exact optimum with independent correction channels. Allow a different observation
space per comparison, as happens under a common total experiment cap. -/
theorem independent (N : E → Submodule F V) (M : E → V ≃ₗ[F] V) :
    IsLeast {n | ∃ G : E → V ≃ₗ[F] V, (∀ e, fixes (N e) (G e)) ∧
      ∑ e, price ((M e).toLinearMap - (G e).toLinearMap) = n}
      (∑ e, visible (N e) ((M e).toLinearMap - LinearMap.id)) := by
  have attain (e : E) := (repair (N e) (M e)).1
  simp only [Set.mem_ofPred_eq] at attain
  choose G good cost using attain
  refine ⟨⟨G,good,Finset.sum_congr rfl fun e _ => cost e⟩,?_⟩
  rintro _ ⟨U,h,rfl⟩
  exact Finset.sum_le_sum fun e _ => unavoidable _ _ _ (h e)

omit [FiniteDimensional F V] [Fintype E] in
/-- In fixed tree coordinates, checking single arrows suffices for every walk word.
Tree identities require no edits. No update-stability hypothesis is used. -/
theorem allWalks {I : Type} (s t : E → I) (M : E → V ≃ₗ[F] V) :
    (∀ e, fixes K (M e)) ↔ ∀ i j (w : Walk s t i j), fixes K (carry M w) := by
  constructor
  · intro h i j w x
    induction w generalizing x with
    | stay => rfl
    | edge e => exact h e x
    | join _ _ f g => exact (g _).trans (f x)
    | back p f => simpa [carry] using (f ((carry M p).symm x)).symm
  · exact fun h e => h _ _ (.edge e)

end Incidence.Connection
