module

public import CRT.Homological.Quivers.Results.Diamond.ImageSpecialization

@[expose] public section

namespace Incidence.DiamondRepresentation

open Matrix Polynomial

noncomputable section

/-- The two weighted branches share the source, sink, and terminal
matrix coordinate. Both starting arrows carry unit weight. -/
def sharedWeights {R : Type*} [One R] (a b : R) : Fin 4 → R := ![1,1,a,b]

def sharedTerminalImage {R : Type*} [CommRing R] (a b : R) : Subalgebra R (MatrixFour R) :=
  algebraFromPaths (actionLinear (sharedWeights a b))
    (action_one _) (action_mul _)

/-- The interacting action itself commutes with coefficient change. -/
theorem shared_action_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b : R) (q : PathCoordinatesOver R) :
    φ.mapMatrix (action (sharedWeights a b) q) =
      action (sharedWeights (φ a) (φ b)) (mapPaths φ q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sharedWeights,action,mapPaths]

/-- Functorial coefficient change on the actual shared image. -/
def mapSharedImage {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b : R) :
    sharedTerminalImage a b →+* sharedTerminalImage (φ a) (φ b) :=
  (φ.mapMatrix.comp (sharedTerminalImage a b).subtype).codRestrict
    (sharedTerminalImage (φ a) (φ b)).toSubsemiring (by
      rintro ⟨m,q,rfl⟩
      exact ⟨mapPaths φ q,(shared_action_map φ a b q).symm⟩)

theorem mapSharedImage_surjective {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (hφ : Function.Surjective φ) (a b : R) : Function.Surjective (mapSharedImage φ a b) := by
  rintro ⟨_,q,rfl⟩
  choose d hd using fun i => hφ (q.1 i)
  choose e he using fun i => hφ (q.2.1 i)
  choose t ht using fun i => hφ (q.2.2 i)
  let u : PathCoordinatesOver R := (d,e,t)
  have hu : mapPaths φ u = q := Prod.ext (funext hd) (Prod.ext (funext he) (funext ht))
  refine ⟨⟨action (sharedWeights a b) u,u,rfl⟩,Subtype.ext ?_⟩
  exact (shared_action_map φ a b u).trans (congrArg _ hu)

abbrev SharedCoordinates {R : Type*} [CommRing R] (a b : R) :=
  (Fin 4 → R) × (Fin 2 → R) ×
    Ideal.span ({a} : Set R) × Ideal.span ({b} : Set R) × Ideal.span ({a,b} : Set R)

def sharedPack {R : Type*} [CommRing R] {a b : R} (q : SharedCoordinates a b) :
    MatrixFour R :=
  Matrix.of ![![q.1 0,0,0,0],![q.2.1 0,q.1 1,0,0],![q.2.1 1,0,q.1 2,0],
    ![q.2.2.2.2.val,q.2.2.1.val,q.2.2.2.1.val,q.1 3]]

def sharedPathCoords {R : Type*} [CommRing R] (a b : R) (q : PathCoordinatesOver R) :
    SharedCoordinates a b :=
  (q.1, ![q.2.1 0,q.2.1 1],
    ⟨a*q.2.1 2, Ideal.mem_span_singleton.mpr ⟨q.2.1 2,rfl⟩⟩,
    ⟨b*q.2.1 3, Ideal.mem_span_singleton.mpr ⟨q.2.1 3,rfl⟩⟩,
    ⟨a*q.2.2 0+b*q.2.2 1, Ideal.mem_span_pair.mpr
      ⟨q.2.2 0,q.2.2 1,by ring⟩⟩)

theorem sharedPack_coords {R : Type*} [CommRing R] (a b : R)
    (q : PathCoordinatesOver R) :
    sharedPack (sharedPathCoords a b q) = action (sharedWeights a b) q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sharedPack,sharedPathCoords,action,sharedWeights]

theorem sharedPathCoords_surjective {R : Type*} [CommRing R] (a b : R) :
    Function.Surjective (sharedPathCoords a b) := by
  rintro ⟨d,e,α,β,γ⟩
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp α.property
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp β.property
  obtain ⟨p,q,hpq⟩ := Ideal.mem_span_pair.mp γ.property
  refine ⟨(d,![e 0,e 1,u,v],![p,q]), ?_⟩
  refine Prod.ext rfl ?_
  apply Prod.ext
  · funext i
    fin_cases i <;> rfl
  apply Prod.ext
  · exact Subtype.ext hu.symm
  apply Prod.ext
  · exact Subtype.ext hv.symm
  · apply Subtype.ext
    change a*p+b*q = γ.val
    rw [mul_comm a p,mul_comm b q,hpq]

/-- Coordinates of the actual image. The terminal coordinate is an ideal
sum, while the two incoming arrow coordinates each retain their own ideal. -/
noncomputable def sharedImageCoordinates {R : Type*} [CommRing R] (a b : R) :
    SharedCoordinates a b ≃ₗ[R] sharedTerminalImage a b := by
  let L : SharedCoordinates a b →ₗ[R] MatrixFour R := {
    toFun := sharedPack
    map_add' u v := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [sharedPack]
    map_smul' c u := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [sharedPack,smul_eq_mul]
  }
  have hmem (x : SharedCoordinates a b) : L x ∈ sharedTerminalImage a b := by
    obtain ⟨q,rfl⟩ := sharedPathCoords_surjective a b x
    exact ⟨q,(sharedPack_coords a b q).symm⟩
  refine LinearEquiv.ofBijective (L.codRestrict (sharedTerminalImage a b).toSubmodule hmem) ⟨?_,?_⟩
  · intro u v hv
    have he (i j : Fin 4) : sharedPack u i j = sharedPack v i j :=
      congrFun (congrFun (congrArg Subtype.val hv) i) j
    apply Prod.ext
    · funext i
      fin_cases i
      · exact he 0 0
      · exact he 1 1
      · exact he 2 2
      · exact he 3 3
    apply Prod.ext
    · funext i
      fin_cases i
      · exact he 1 0
      · exact he 2 0
    exact Prod.ext (Subtype.ext (he 3 1)) (Prod.ext (Subtype.ext (he 3 2)) (Subtype.ext (he 3 0)))
  · rintro ⟨_,q,rfl⟩
    exact ⟨sharedPathCoords a b q, Subtype.ext (sharedPack_coords a b q)⟩

private theorem field_ideal_finrank {K : Type*} [Field K] (I : Ideal K) :
    Module.finrank K I = if I = ⊥ then 0 else 1 := by
  classical
  by_cases h : I = ⊥
  · subst I
    simp
  · have ht := I.eq_bot_or_top.resolve_left h
    rw [ite_eq_right h,ht]
    simp

private theorem field_span_singleton_eq_bot {K : Type*} [Field K] (a : K) :
    Ideal.span ({a} : Set K) = ⊥ ↔ a = 0 := by
  rw [Ideal.span_eq_bot]
  simp

private theorem field_span_pair_eq_bot {K : Type*} [Field K] (a b : K) :
    Ideal.span ({a,b} : Set K) = ⊥ ↔ a = 0 ∧ b = 0 := by
  rw [Ideal.span_eq_bot]
  simp

theorem sharedTerminalImage_finrank {K : Type*} [Field K] [DecidableEq K] (a b : K) :
    Module.finrank K (sharedTerminalImage a b) =
      6 + (if a = 0 then 0 else 1) + (if b = 0 then 0 else 1) +
        (if a = 0 ∧ b = 0 then 0 else 1) := by
  classical
  rw [← (sharedImageCoordinates a b).finrank_eq]
  change Module.finrank K (SharedCoordinates a b) = _
  simp only [SharedCoordinates, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin,
    field_ideal_finrank, field_span_singleton_eq_bot, field_span_pair_eq_bot]
  omega

def sharedMinus : ParameterRing := X*(X-1)
def sharedPlus : ParameterRing := X*(X+1)

theorem shared_terminal_ideal :
    Ideal.span ({sharedMinus,sharedPlus} : Set ParameterRing) = Ideal.span {X} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro u hu
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl
    · exact Ideal.mem_span_singleton.mpr ⟨X-1,rfl⟩
    · exact Ideal.mem_span_singleton.mpr ⟨X+1,rfl⟩
  · apply Ideal.span_le.mpr
    intro u hu
    obtain rfl := Set.mem_singleton_iff.mp hu
    apply Ideal.mem_span_pair.mpr
    refine ⟨-C (1/2),C (1/2),?_⟩
    unfold sharedMinus sharedPlus
    calc
      _ = (C (1/2) : ParameterRing) * X + C (1/2) * X := by ring
      _ = _ := by rw [← add_mul,← C_add]; norm_num

/-- The terminal coordinate has a single torsion point even though the
two incoming arrows also have opposite simple exceptional points. -/
noncomputable def shared_terminal_quotient :
    ParameterRing ⧸ Ideal.span ({sharedMinus,sharedPlus} : Set ParameterRing) ≃+* ℂ := by
  have hker : Ideal.span ({X} : Set ParameterRing) = RingHom.ker (evalRingHom (0 : ℂ)) := by
    ext f
    rw [Ideal.mem_span_singleton,RingHom.mem_ker]
    simpa [IsRoot] using (dvd_iff_isRoot (p := f) (a := (0 : ℂ)))
  rw [shared_terminal_ideal,hker]
  exact RingHom.quotientKerEquivOfSurjective (fun c => ⟨C c,eval_C⟩)

theorem sharedTerminal_specialized_rank (z : ℂ) :
    Module.finrank ℂ (sharedTerminalImage (sharedMinus.eval z) (sharedPlus.eval z)) =
      if z = 0 then 6 else if z = 1 ∨ z = -1 then 8 else 9 := by
  rw [sharedTerminalImage_finrank]
  have hm : sharedMinus.eval z = 0 ↔ z = 0 ∨ z = 1 := by
    simp [sharedMinus,mul_eq_zero,sub_eq_zero]
  have hp : sharedPlus.eval z = 0 ↔ z = 0 ∨ z = -1 := by
    rw [sharedPlus, eval_mul, eval_X, eval_add, eval_X, eval_one, mul_eq_zero]
    exact or_congr_right add_eq_zero_iff_eq_neg
  rcases eq_or_ne z 0 with rfl | h0
  · simp [hm,hp]
  rcases eq_or_ne z 1 with rfl | h1
  · norm_num [hm,hp]
  rcases eq_or_ne z (-1) with rfl | hn
  · norm_num [hm,hp]
  · simp [hm,hp,h0,h1,hn]
private def principalImageEquiv {R : Type*} [CommRing R] [IsDomain R] (a : R) (ha : a ≠ 0) :
    R ≃ₗ[R] Ideal.span ({a} : Set R) := by
  let L : R →ₗ[R] R := LinearMap.mulRight R a
  refine LinearEquiv.ofBijective (L.codRestrict (Ideal.span {a}) (fun x =>
    Ideal.mem_span_singleton.mpr ⟨x,mul_comm _ _⟩)) ⟨?_,?_⟩
  · intro x y h
    exact mul_right_cancel₀ ha (congrArg Subtype.val h)
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := Ideal.mem_span_singleton.mp hy
    exact ⟨x,Subtype.ext (mul_comm _ _)⟩

theorem sharedTerminal_polynomial_rank :
    Module.finrank ParameterRing (sharedTerminalImage sharedMinus sharedPlus) = 9 := by
  have hm : (X-1 : ParameterRing) ≠ 0 := by
    intro h
    have hh := congrArg (eval 0) h
    norm_num at hh
  have hp : (X+1 : ParameterRing) ≠ 0 := by
    intro h
    have hh := congrArg (eval 0) h
    norm_num at hh
  let terminal : ParameterRing ≃ₗ[ParameterRing] Ideal.span ({sharedMinus,sharedPlus} : Set ParameterRing) := by
    rw [shared_terminal_ideal]
    exact principalImageEquiv X X_ne_zero
  let e := (LinearEquiv.refl ParameterRing (Fin 4 → ParameterRing)).prodCongr
    ((LinearEquiv.refl ParameterRing (Fin 2 → ParameterRing)).prodCongr
      ((principalImageEquiv sharedMinus (mul_ne_zero X_ne_zero hm)).prodCongr
        ((principalImageEquiv sharedPlus (mul_ne_zero X_ne_zero hp)).prodCongr terminal)))
  let E := e.trans (sharedImageCoordinates sharedMinus sharedPlus)
  rw [← E.finrank_eq]
  simp [Module.finrank_prod]

/-- The common terminal relation is generated by this syzygy over the
polynomial base. Cancelling the common factor uses the integral domain. -/
theorem shared_terminal_syzygy (p q : ParameterRing) :
    sharedMinus*p+sharedPlus*q = 0 ↔
      ∃ c : ParameterRing, p = (X+1)*c ∧ q = -(X-1)*c := by
  constructor
  · intro h
    have hh : (X-1)*p+(X+1)*q = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left X_ne_zero
      unfold sharedMinus sharedPlus at h
      linear_combination h
    let hlf : ParameterRing := C (1/2)
    have h2 : hlf+hlf = 1 := by dsimp [hlf]; rw [← C_add]; norm_num
    refine ⟨hlf*(p+q), ?_, ?_⟩
    · linear_combination -(hlf*hh) - p*h2
    · linear_combination hlf*hh - q*h2
  · rintro ⟨c,rfl,rfl⟩
    unfold sharedMinus sharedPlus
    ring

/-- At the common root, the whole terminal domain lies in the numerical
kernel, including a direction outside the specialized polynomial kernel. -/
theorem shared_terminal_kernel_specialization_strict :
    (sharedMinus.eval 0 : ℂ)*1+sharedPlus.eval 0*0 = 0 ∧
    ¬ ∃ p q : ParameterRing, sharedMinus*p+sharedPlus*q = 0 ∧ p.eval 0 = 1 ∧ q.eval 0 = 0 := by
  refine ⟨by simp [sharedMinus,sharedPlus], ?_⟩
  rintro ⟨p,q,h,hp,hq⟩
  obtain ⟨c,rfl,rfl⟩ := (shared_terminal_syzygy p q).mp h
  simp at hp hq
  rw [hp] at hq
  norm_num at hq


end

end Incidence.DiamondRepresentation
