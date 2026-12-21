module

public import CRT.Representations.Feedback.ChargedImage
public import CRT.Representations.Feedback.PersistentMessage

/-!
# Linear packets for partial charged experiments

An optional fee specifies permission and price together. Keep linear
underlying generators even at disabled points. Initial queries permit
arbitrary decoding. Persistent packets additionally intertwine *total*
generators. This distinction determines which kernel can be discarded.
-/

@[expose] public section
noncomputable section
namespace Incidence.LinearMessage
open LinearMap Module

variable {F V M Y α : Type} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup M] [Module F M]
  [AddCommGroup Y] [Module F Y]
  (T : α → V →ₗ[F] V) (A : V →ₗ[F] Y) (fee : V → α → Option ℕ)

/-- No charge is consulted on a disabled edge. -/
def licensed : ChargedRunner V α Y ℕ :=
  ⟨A,fun x a => (fee x a).map fun c => (c,T a x)⟩

/-- External tests recover the entire optional price schedule at the root. -/
theorem fees {x y} (h : (licensed T A fee).Same (licensed T A fee) x y) (a : α) :
    fee x a = fee y a := by
  have e := congrFun h [a]
  cases p : fee x a <;> cases q : fee y a <;> simp [ChargedRunner.view,licensed,p,q] at e ⊢
  exact e.1

/-- The old persistent quotient supports the new experiment exactly
when each letter has a well-defined optional price on every coset. -/
theorem descent :
    (licensed T A fee).Compatible (ker (future T A)).mkQ ↔
    ∀ x y, (ker (future T A)).mkQ x = (ker (future T A)).mkQ y →
      ∀ a, fee x a = fee y a := by
  constructor
  · intro h x y e
    exact fees T A fee ((licensed T A fee).sound _ _ h e)
  · intro h x y e
    refine ⟨congrArg (observe T A) e,fun a => ?_⟩
    have t := congrArg (advance T A a) e
    rw [square,square] at t
    simp only [licensed,h x y e a]
    cases fee y a with
    | none => exact Or.inl ⟨rfl,rfl⟩
    | some c => exact Or.inr ⟨c,_,_,rfl,rfl,t⟩

/-- Total letters with fixed per-letter charges recover exactly ordinary
persistent invisibility. -/
theorem ordinary (p : α → ℕ) (x y : V) :
    let P := licensed T A (fun _ a => some (p a))
    P.Same P x y ↔ x - y ∈ ker (future T A) := by
  intro P
  constructor
  · intro h
    apply (invisible T A _).mpr
    intro w
    rw [map_sub,map_sub,sub_eq_zero]
    induction w generalizing x y with
    | nil => exact (P.greatest P P.cancel h).1
    | cons a w ih =>
      have m := (P.greatest P P.cancel h).2 a
      simp [P,licensed] at m
      exact ih _ _ m
  · intro h
    have c := (descent T A (fun _ a => some (p a))).mpr (fun _ _ _ _ => rfl)
    apply P.sound P _ c
    exact Submodule.Quotient.eq _ |>.mpr h

variable (P : ChargedRunner V α Y ℕ) (E : V →ₗ[F] M)

/-- Directions preserving all tests from every base, for every scalar. -/
def safe (F : Type) [Field F] [Module F V] : Submodule F V where
  carrier := {v | ∀ x : V, ∀ c : F, P.Same P (x + c • v) x}
  zero_mem' := by intro x c; simp [ChargedRunner.Same]
  add_mem' := by
    intro u v hu hv x c
    rw [smul_add,← add_assoc]
    exact Eq.trans (hv _ c) (hu x c)
  smul_mem' := by
    intro a v hv x c
    rw [← mul_smul]
    exact hv x _

/-- A decoder on reachable packets answering every word, including rejection. -/
def Answers : Prop :=
  ∃ D : range E → List α → Option (ℕ × Y), ∀ x, D (E.rangeRestrict x) = P.view x

omit [AddCommGroup Y] [Module F Y] in
/-- Exact initial sufficiency, with no linearity assumption on the decoder. -/
theorem answers : Answers P E ↔ ker E ≤ safe P F := by
  constructor
  · rintro ⟨D,h⟩ v hv x c
    have e : E.rangeRestrict (x + c • v) = E.rangeRestrict x :=
      Subtype.ext (by simp [mem_ker.mp hv])
    unfold ChargedRunner.Same
    rw [← h,← h,e]
  · intro h
    refine ⟨fun z => P.view z.property.choose,fun x => ?_⟩
    let y := (E.rangeRestrict x).property.choose
    have e : E y = E x := (E.rangeRestrict x).property.choose_spec
    have m := h (show y - x ∈ ker E by rw [mem_ker,map_sub,e,sub_self]) x 1
    simpa [ChargedRunner.Same,y] using m

omit [AddCommGroup Y] [Module F Y] in
/-- The equivalent linear readout used to apply the packet rank theorems. -/
theorem via_safe : Answers P E ↔ Supplies E (safe P F).mkQ := by
  rw [answers,factor,Submodule.ker_mkQ]

omit [AddCommGroup Y] [Module F Y] in
/-- Total linear packet updates require precisely stability in addition
to query sufficiency. Taking future observations computes the largest such kernel. -/
theorem repair :
    Answers P E ∧ Stable T (ker E) ↔
      ker E ≤ ker (future T (safe P F).mkQ) ∧ Stable T (ker E) := by
  rw [via_safe,factor]
  exact ⟨fun h => ⟨largest T _ _ h.1 h.2,h.2⟩,
    fun h => ⟨h.1.trans (now T _),h.2⟩⟩

/-- For a stable query packet, optional prices and encoded successors descend. -/
theorem legal_steps (h : Answers (licensed T A fee) E) (s : Stable T (ker E)) :
    (licensed T A fee).Compatible E := by
  obtain ⟨D,d⟩ := h
  intro x y e
  have eq : E.rangeRestrict x = E.rangeRestrict y := Subtype.ext e
  have r : (licensed T A fee).Same (licensed T A fee) x y := by
    unfold ChargedRunner.Same
    rw [← d,← d,eq]
  refine ⟨(ChargedRunner.greatest _ _ (ChargedRunner.cancel _) r).1,fun a => ?_⟩
  obtain ⟨U,u⟩ := (updates T E).mpr s a
  have t := congrArg U eq
  rw [u,u] at t
  simp only [licensed,fees T A fee r a]
  cases fee y a with
  | none => exact Or.inl ⟨rfl,rfl⟩
  | some c => exact Or.inr ⟨c,_,_,rfl,rfl,congrArg Subtype.val t⟩

/-- Fixed prices on total actions give the old safe kernel, already stable. -/
theorem old_safe (p : α → ℕ) :
    safe (licensed T A (fun _ a => some (p a))) F = ker (future T A) := by
  ext v
  constructor
  · intro h
    simpa using (ordinary T A p _ _).mp (h 0 1)
  · intro h x c
    apply (ordinary T A p _ _).mpr
    simpa using (ker (future T A)).smul_mem c h

variable [FiniteDimensional F V]

omit [AddCommGroup Y] [Module F Y] in
/-- Both optimal coordinate counts, with total updates required only in the second case. -/
theorem bounds {k : ℕ} (B : V →ₗ[F] (Fin k → F)) (h : Answers P B) :
    price (safe P F).mkQ ≤ k ∧
    (Stable T (ker B) → price (future T (safe P F).mkQ) ≤ k) :=
  ⟨width _ B ((via_safe P B).mp h),fun s =>
    width _ B ((factor _ _).mpr (((repair T P B).mp ⟨h,s⟩).1))⟩

omit [AddCommGroup Y] [Module F Y] in
/-- Attain both widths. Apply `tuple_update` to the second packet for
intertwiners on all coordinate tuples. -/
theorem attain :
    Answers P (packet (safe P F).mkQ) ∧
    Answers P (packet (future T (safe P F).mkQ)) ∧
    Stable T (ker (packet (future T (safe P F).mkQ))) := by
  rw [via_safe,via_safe]
  exact ⟨(factor _ _).mpr (packet_ker _).le,persistent_packet T _⟩

omit [FiniteDimensional F V] in
/-- Requiring retention of the old packet as well amounts to intersecting
before taking the invariant core. -/
theorem retain (h : Answers P E) (s : Stable T (ker E))
    (old : Supplies E (future T A)) :
    ker E ≤ ker (future T (safe P F ⊓ ker (future T A)).mkQ) := by
  apply largest T _ _ _ s
  rw [Submodule.ker_mkQ]
  exact le_inf ((answers P E).mp h) ((factor _ _).mp old)

section Controls
open Classical

/-- Identity dynamics with a zero readout and a price sensitive to zero. -/
def zeroFee (F V : Type) [Field F] [AddCommGroup V] [Module F V] :=
  licensed (fun _ : Unit => (LinearMap.id : V →ₗ[F] V)) (0 : V →ₗ[F] F)
    (fun x _ => some (if x = 0 then 0 else 1))

omit [FiniteDimensional F V] in
/-- The Boolean test for zero is a complete summary. Both values occur
as soon as the space contains a nonzero vector. -/
theorem two_classes (x y : V) :
    (zeroFee F V).Same (zeroFee F V) x y ↔ (x = 0 ↔ y = 0) := by
  constructor
  · intro h
    unfold zeroFee at h
    have e := fees _ _ _ h ()
    by_cases a : x = 0 <;> by_cases b : y = 0 <;> simp_all
  · intro h
    refine ChargedRunner.sound _ _ (fun u v => u = 0 ↔ v = 0) ?_ h
    intro u v e
    refine ⟨rfl,fun a => Or.inr ⟨_,u,v,rfl,?_,e⟩⟩
    simp [zeroFee,licensed,e]

omit [FiniteDimensional F V] in
/-- Even one nonzero kernel vector would merge two different fees. -/
theorem no_translation : safe (zeroFee F V) F = ⊥ := by
  apply eq_bot_iff.mpr
  intro v h
  have e := (two_classes (F := F) _ _).mp (h 0 1)
  simpa using e

/-- A linear initial packet already pays the full dimension. Identity
updates therefore cannot impose any further loss. -/
theorem full_width {k : ℕ} (B : V →ₗ[F] (Fin k → F)) (h : Answers (zeroFee F V) B) :
    finrank F V ≤ k := by
  have b := (answers _ _).mp h
  rw [no_translation,le_bot_iff] at b
  have e := B.finrank_range_add_finrank_ker
  rw [b,finrank_bot,add_zero] at e
  rw [← e]
  simpa using (Submodule.finrank_le (range B))

/-- Dropping the second coordinate survives every fixed letter price
when all updates are identities. -/
theorem compression (p : α → ℕ) (x y z : F) :
    let R := licensed (fun _ : α => (LinearMap.id : F × F →ₗ[F] F × F))
      (LinearMap.fst F F F) (fun _ a => some (p a))
    R.Same R (x,y) (x,z) := by
  intro R
  refine R.sound R (fun u v => u.1 = v.1) ?_ rfl
  exact fun u v h => ⟨h,fun a => Or.inr ⟨_,u,v,rfl,rfl,h⟩⟩

omit [FiniteDimensional F V] in
/-- Disabling every letter hides even a linear difference exposed after
one step by the unrestricted dynamics. -/
theorem blocked (a : α) (x y : V) (e : A x = A y) (d : A (T a x) ≠ A (T a y)) :
    let R := licensed T A (fun _ _ => none)
    R.Same R x y ∧ x - y ∉ ker (future T A) := by
  intro R
  refine ⟨R.sound R (fun u v => A u = A v)
    (fun _ _ h => ⟨h,fun _ => Or.inl ⟨rfl,rfl⟩⟩) e,fun h => d ?_⟩
  have k := (invisible T A _).mp h [a]
  simpa [run,map_sub,sub_eq_zero] using k

end Controls
end Incidence.LinearMessage
