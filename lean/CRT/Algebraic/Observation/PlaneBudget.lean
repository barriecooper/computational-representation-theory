module

public import CRT.Algebraic.Observation.PlaneDesign

/-!
# Point budgets for complete standard orbits

Use one representative per free orbit and one scale per nonzero
three-point orbit. Redundant labels can be removed before applying
the bound, and the origin gives only the zero functional.
-/

@[expose] public section
noncomputable section
namespace Incidence.Three.Design
open Module Representation Spectrum

/-- The three standard copies exhaust the six coefficients. -/
theorem copies : counts action = (0,0,3) := by
  refine read_counts (plane_table.add (plane_table.add plane_table)) _ _ _ ?_ ?_ ?_ <;>
    norm_num

/-- Specialise the intrinsic stack theorem to the marked differential. -/
theorem loss {I : Type} (v : I → Plane) :
    finrank ℂ (observe v).ker =
      2 * finrank ℂ (stack standard action (fun i => probe (v i))).ker := by
  let σ : Unit → Representation ℂ G Plane := fun _ => standard
  have h : Separated (U := fun _ => Plane) σ := by
    intro i j n; exact (n (Subsingleton.elim i j)).elim
  have f : Full (U := fun _ => Plane) σ action := by
    have e : finrank ℂ (IntertwiningMap standard action) = 3 :=
      congrArg (fun z : ℕ × ℕ × ℕ => z.2.2) copies
    simp [Full,Copies,σ,dims.1,dims.2,e]
  simpa [observe,σ,dims.1] using! sample_nullity action (fun i => probe (v i)) σ h f

/-- Combine the two sorts of representatives. -/
def pool (F : Finset Plane) (S : Finset ℂ) : (↥F) ⊕ (↥S) → Plane :=
  Sum.elim Subtype.val (fun s => ![s.val,s.val])

/-- If there are no free representatives, two scales cannot suffice. -/
theorem need_three (F : Finset Plane) (S : Finset ℂ) (empty : F.card = 0)
    (inj : Function.Injective (observe (pool F S))) : 3 ≤ S.card := by
  classical
  by_contra! e
  obtain ⟨x,y,h⟩ : ∃ x y : ℂ, ∀ s ∈ S, s = x ∨ s = y := by
    by_cases a : S.card = 2
    · obtain ⟨x,y,_,rfl⟩ := Finset.card_eq_two.mp a
      exact ⟨x,y,by simp⟩
    obtain ⟨x,h⟩ := Finset.card_le_one_iff_subset_singleton.mp
      (show S.card ≤ 1 by omega)
    exact ⟨x,x,fun s m => .inl (Finset.mem_singleton.mp (h m))⟩
  let s : (↥F) ⊕ (↥S) → ℂ := Sum.elim (fun _ => 0) Subtype.val
  have eq : pool F S = fun i => ![s i,s i] := by
    funext i
    cases i with
    | inl j => exact (Finset.card_pos.mpr ⟨_,j.property⟩).ne' empty |>.elim
    | inr => rfl
  rw [eq] at inj
  refine two_scales s x y ?_ inj
  rintro (i|i)
  · exact .inl rfl
  exact .inr (h _ i.property)

/-- Distinct-point lower bounds in reduced orbit coordinates. -/
theorem budget (F : Finset Plane) (S : Finset ℂ) (freeF : ∀ v ∈ F, D v ≠ 0)
    (inj : Function.Injective (observe (pool F S))) :
    9 ≤ 6*F.card + 3*S.card ∧ (S.card = 0 → 12 ≤ 6*F.card) := by
  by_cases a : F.card = 0
  · have := need_three F S a inj
    omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero a)
  have d : D (pool F S (.inl ⟨x,hx⟩)) ≠ 0 := freeF x hx
  obtain ⟨j,_,e⟩ := (select _ _ d).mp inj
  cases j with
  | inl y =>
    have n : 1 < F.card := by
      by_contra! h
      exact e (congrArg Q (Finset.card_le_one.mp h _ y.property _ hx))
    omega
  | inr y =>
    have := Finset.card_pos.mpr ⟨_,y.property⟩
    omega

/-- The mixed free and triple design attains nine points. -/
theorem mixed : Function.Injective
    (observe (fun i : Bool => if i then good else ![1,1])) := by
  rw [select _ true (by norm_num [values.1])]
  refine ⟨false,?_,by norm_num [Q,good]⟩
  intro e
  simpa using congrFun e 0


/-- The origin adds no information, even with repeated group labels. -/
theorem origin (u : Coeff) : probe 0 u = 0 := by
  simp [formula,dot,W,Q]

/-- One nonzero repeated-coordinate orbit detects exactly two dimensions. -/
theorem triple_rank (s : ℂ) (a : s ≠ 0) :
    finrank ℂ (observe (fun _ : Unit => ![s,s])).range = 2 := by
  let T := observe (fun _ : Unit => ![s,s])
  let p : T.ker →ₗ[ℂ] Plane × Plane :=
    (LinearMap.snd ℂ Plane (Plane × Plane)).comp T.ker.subtype
  have bij : Function.Bijective p := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro u z
      change u.val.2 = 0 at z
      have h := (triple s u.val).mp (((vanish _ _).mp u.property) ())
      have e : u.val.1 = 0 := by
        funext i
        simpa [z] using (mul_eq_zero.mp (h i)).resolve_left a
      exact Subtype.ext (Prod.ext e z)
    rintro ⟨y,w⟩
    let x : Plane := fun i => s*y i-6*s^2*w i
    have e : T (x,y,w) = 0 := by
      unfold T
      rw [vanish]
      intro j
      apply (triple s _).mpr
      intro i
      dsimp [x]
      ring
    exact ⟨⟨_,e⟩,rfl⟩
  have h := T.finrank_range_add_finrank_ker
  rw [(LinearEquiv.ofBijective p bij).finrank_eq,finrank_prod,dims.1,dims.2] at h
  change finrank ℂ T.range = 2
  omega
end Incidence.Three.Design
