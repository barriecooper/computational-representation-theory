module

public import CRT.Homological.Quivers.Results.Diamond.Representation

/-!
# When paths cancel in a diamond

Matrices take the target as row and the source as column. The two paths from 0 to 3
contribute to the same entry. Their sum tests cancellation, while the separate entry from 2
to 3 tests survival of the last arrow. The Diamond lab reads both before passing to a
quotient.
-/

@[expose] public section

namespace Incidence.DiamondRepresentation

open Matrix

/-- Four trivial paths, the four arrows, and the two paths from 0 to 3. -/
abbrev PathCoordinatesOver (S : Type*) := (Fin 4 → S) × (Fin 4 → S) × (Fin 2 → S)
abbrev PathCoordinates := PathCoordinatesOver ℂ

/-- A path acts by its weight times the matrix unit from its source to
its target. The two length-two paths share the same matrix position. -/
def action {S : Type*} [CommSemiring S] (M : Fin 4 → S) (u : PathCoordinatesOver S) : Matrix (Fin 4) (Fin 4) S :=
  Matrix.of ![![u.1 0, 0, 0, 0],
    ![M 0 * u.2.1 0, u.1 1, 0, 0],
    ![M 1 * u.2.1 1, 0, u.1 2, 0],
    ![M 0 * M 2 * u.2.2 0 + M 1 * M 3 * u.2.2 1, M 2 * u.2.1 2, M 3 * u.2.1 3, u.1 3]]

/-- Concatenation of paths, extended by distributivity. In a product the
right path is followed first. -/
def concatenate {S : Type*} [Semiring S] (u v : PathCoordinatesOver S) : PathCoordinatesOver S :=
  (fun i => u.1 i * v.1 i,
    fun e => u.1 (target e) * v.2.1 e + u.2.1 e * v.1 (source e),
    ![u.1 3 * v.2.2 0 + u.2.1 2 * v.2.1 0 + u.2.2 0 * v.1 0,
      u.1 3 * v.2.2 1 + u.2.1 3 * v.2.1 1 + u.2.2 1 * v.1 0])

def pathsOne {S : Type*} [Semiring S] : PathCoordinatesOver S := (1, 0, 0)

theorem action_one {S : Type*} [CommSemiring S] (M : Fin 4 → S) : action M pathsOne = 1 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [action, pathsOne]

theorem action_mul {S : Type*} [CommSemiring S] (M : Fin 4 → S) (u v : PathCoordinatesOver S) :
    action M (concatenate u v) = action M u * action M v := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [action, concatenate, source, target] <;> ring

def actionLinear {S : Type*} [CommSemiring S] (M : Fin 4 → S) : PathCoordinatesOver S →ₗ[S] Matrix (Fin 4) (Fin 4) S where
  toFun := action M
  map_add' u v := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [action, mul_add]; ring
  map_smul' a u := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [action, smul_eq_mul]
    all_goals ring

theorem action_zero_iff {S : Type*} [CommSemiring S] (M : Fin 4 → S) (u : PathCoordinatesOver S) :
    action M u = 0 ↔ u.1 = 0 ∧ (∀ e, M e * u.2.1 e = 0) ∧
       M 0 * M 2 * u.2.2 0 + M 1 * M 3 * u.2.2 1 = 0 := by
  constructor
  · intro h
    have atEntry (i j : Fin 4) := congrFun (congrFun h i) j
    refine ⟨funext fun i => ?_, fun e => ?_, atEntry 3 0⟩
    · fin_cases i
      · exact atEntry 0 0
      · exact atEntry 1 1
      · exact atEntry 2 2
      · exact atEntry 3 3
    · fin_cases e
      · exact atEntry 1 0
      · exact atEntry 2 0
      · exact atEntry 3 1
      · exact atEntry 3 2
  · rintro ⟨hd, he, hp⟩
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [action, hd, he, hp]

theorem actual_action_zero_iff (a : ℂ) (u : PathCoordinates) :
    action (actual a) u = 0 ↔
      u.1 = 0 ∧ u.2.1 = ![0, 0, 0, u.2.1 3] ∧ a * u.2.1 3 = 0 ∧
        u.2.2 0 = a * u.2.2 1 := by
  rw [action_zero_iff, actual_eq a]
  constructor
  · rintro ⟨hd, he, hp⟩
    refine ⟨hd, funext fun i => ?_, ?_, ?_⟩
    · fin_cases i
      · simpa using he 0
      · simpa using he 1
      · simpa using he 2
      · rfl
    · simpa using he 3
    · apply sub_eq_zero.mp
      simpa [sub_eq_add_neg] using hp
  · rintro ⟨hd, he, h3, hp⟩
    refine ⟨hd, fun i => ?_, ?_⟩
    · fin_cases i
      · simpa using congrFun he 0
      · simpa using congrFun he 1
      · simpa using congrFun he 2
      · simpa using h3
    · change 1 * 1 * u.2.2 0 + 1 * -a * u.2.2 1 = 0
      rw [hp]
      ring

/-- The two length-two paths in order through vertices one and two. -/
def pPath : PathCoordinates := (0, 0, ![1, 0])
def qPath : PathCoordinates := (0, 0, ![0, 1])

def lastArrow : PathCoordinates := (0, ![0, 0, 0, 1], 0)

/-- When the parameter is nonzero the terminal arrow remains detectable. Only the combination of
long paths with coefficients `a` and `1` disappears, up to scaling. -/
theorem actual_kernel_line {a : ℂ} (ha : a ≠ 0) (u : PathCoordinates) :
    action (actual a) u = 0 ↔ ∃ z : ℂ, u = z • (a • pPath + qPath) := by
  rw [actual_action_zero_iff]
  constructor
  · rintro ⟨hd, he, h3, hp⟩
    refine ⟨u.2.2 1, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · simpa [pPath, qPath] using hd
    · have h0 := (mul_eq_zero.mp h3).resolve_left ha
      funext i
      fin_cases i
      · simpa [pPath, qPath] using congrFun he 0
      · simpa [pPath, qPath] using congrFun he 1
      · simpa [pPath, qPath] using congrFun he 2
      · simpa [pPath, qPath] using h0
    · funext i
      fin_cases i
      · simpa [pPath, qPath, mul_comm] using hp
      · simp [pPath, qPath]
  · rintro ⟨z, rfl⟩
    refine ⟨by simp [pPath, qPath], ?_, by simp [pPath, qPath], ?_⟩
    · funext i
      fin_cases i <;> simp [pPath, qPath]
    · simp [pPath, qPath, mul_comm]

/-- At zero the last arrow and the path through it vanish independently. Substituting zero into
the generic kernel generator would miss one of these directions. -/
theorem actual_zero_kernel (u : PathCoordinates) :
    action (actual 0) u = 0 ↔ ∃ b q : ℂ, u = b • lastArrow + q • qPath := by
  rw [actual_action_zero_iff]
  constructor
  · rintro ⟨hd, he, _, hp⟩
    refine ⟨u.2.1 3, u.2.2 1, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · simpa [lastArrow, qPath] using hd
    · funext i
      fin_cases i
      · simpa [lastArrow, qPath] using congrFun he 0
      · simpa [lastArrow, qPath] using congrFun he 1
      · simpa [lastArrow, qPath] using congrFun he 2
      · simp [lastArrow, qPath]
    · funext i
      fin_cases i
      · simpa [lastArrow, qPath] using hp
      · simp [lastArrow, qPath]
  · rintro ⟨b, q, rfl⟩
    refine ⟨by simp [lastArrow, qPath], ?_, by simp, ?_⟩
    · funext i
      fin_cases i <;> simp [lastArrow, qPath]
    · simp [lastArrow, qPath]

/-- Path cancellation is different from arrow loss. The two paths have weights 1 and −a, so their
sum vanishes exactly at one. At zero the terminal arrow disappears but the path sum survives. -/
theorem actual_sum_relation_iff (a : ℂ) : action (actual a) (pPath + qPath) = 0 ↔ a = 1 := by
  rw [actual_action_zero_iff]
  constructor
  · rintro ⟨_, _, _, h⟩
    simpa [pPath, qPath, eq_comm] using h
  · rintro rfl
    refine ⟨by simp [pPath, qPath], ?_, by simp [pPath, qPath], by simp [pPath, qPath]⟩
    funext i
    fin_cases i <;> simp [pPath, qPath]

abbrev ActionMatrix := Matrix (Fin 4) (Fin 4) ℂ

/-- The actions at zero and one together retain all ten path coordinates. -/
noncomputable def encode : PathCoordinates →ₗ[ℂ] ActionMatrix × ActionMatrix :=
  (actionLinear (actual 0)).prod (actionLinear (actual 1))

@[simp] theorem encode_apply (u : PathCoordinates) :
    encode u = (action (actual 0) u, action (actual 1) u) := rfl

theorem encode_injective : Function.Injective encode := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro u hu
  rw [LinearMap.mem_ker, encode_apply] at hu
  have h0 : action (actual 0) u = 0 := congrArg Prod.fst hu
  have h1 : action (actual 1) u = 0 := congrArg Prod.snd hu
  obtain ⟨hd, he, hlast, hpq⟩ := (actual_action_zero_iff 1 u).mp h1
  have hp := (actual_action_zero_iff 0 u).mp h0 |>.2.2.2
  have hlast0 : u.2.1 3 = 0 := by simpa using hlast
  have hp0 : u.2.2 0 = 0 := by simpa using hp
  have hq0 : u.2.2 1 = 0 := by simpa [hp0] using hpq.symm
  apply Prod.ext hd
  apply Prod.ext
  · funext i
    fin_cases i
    · simpa using congrFun he 0
    · simpa using congrFun he 1
    · simpa using congrFun he 2
    · exact hlast0
  · funext i
    fin_cases i
    · exact hp0
    · exact hq0

theorem encode_mul (u v : PathCoordinates) : encode (concatenate u v) = encode u * encode v := by
  exact Prod.ext (action_mul _ _ _) (action_mul _ _ _)

@[simp] theorem encode_one : encode pathsOne = 1 := by
  exact Prod.ext (action_one _) (action_one _)

/-- Realize this finite path algebra as a subalgebra of a pair of matrix
algebras. The injective coordinates identify its inherited product with
concatenation, so associativity and the unit are inherited. -/
noncomputable def pathAlgebra : Subalgebra ℂ (ActionMatrix × ActionMatrix) where
  carrier := Set.range encode
  add_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u + v, map_add encode u v⟩
  mul_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨concatenate u v, encode_mul u v⟩
  algebraMap_mem' a := by
    refine ⟨a • pathsOne, ?_⟩
    rw [map_smul, encode_one, Algebra.algebraMap_eq_smul_one]

noncomputable def coordinates : PathCoordinates ≃ₗ[ℂ] pathAlgebra :=
  LinearEquiv.ofBijective (encode.codRestrict pathAlgebra.toSubmodule
    (fun u => ⟨u, rfl⟩)) ⟨fun _ _ h => encode_injective (congrArg Subtype.val h),
      fun z => by
        obtain ⟨u, hu⟩ := z.property
        exact ⟨u, Subtype.ext hu⟩⟩

theorem coordinates_mul (u v : PathCoordinates) :
    coordinates (concatenate u v) = coordinates u * coordinates v :=
  Subtype.ext (encode_mul u v)

@[simp] theorem coordinates_one : coordinates pathsOne = 1 := Subtype.ext encode_one

theorem pathAlgebra_finrank : Module.finrank ℂ pathAlgebra = 10 := by
  rw [← coordinates.finrank_eq]
  simp [PathCoordinates, Module.finrank_prod]

instance : Module.Finite ℂ pathAlgebra := Module.Finite.equiv coordinates

/-- The action on the fixed path algebra, with the same four vertex spaces
and arrow weights as the original scalar representation. -/
noncomputable def pathAction (M : Representation) : pathAlgebra →ₐ[ℂ] ActionMatrix where
  toFun z := action M (coordinates.symm z)
  map_add' := ((actionLinear M).comp coordinates.symm.toLinearMap).map_add
  map_zero' := ((actionLinear M).comp coordinates.symm.toLinearMap).map_zero
  map_mul' u v := by
    change action M (coordinates.symm (u * v)) =
      action M (coordinates.symm u) * action M (coordinates.symm v)
    obtain ⟨u, rfl⟩ := coordinates.surjective u
    obtain ⟨v, rfl⟩ := coordinates.surjective v
    rw [← coordinates_mul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, action_mul]
  map_one' := by
    change action M (coordinates.symm 1) = 1
    rw [← coordinates_one, LinearEquiv.symm_apply_apply, action_one]
  commutes' a := by
    change action M (coordinates.symm (algebraMap ℂ pathAlgebra a)) = algebraMap ℂ ActionMatrix a
    rw [Algebra.algebraMap_eq_smul_one, ← coordinates_one, map_smul, LinearEquiv.symm_apply_apply,
      Algebra.algebraMap_eq_smul_one]
    exact (map_smul (actionLinear M) a pathsOne).trans (congrArg (a • ·) (action_one M))

@[simp] theorem pathAction_coordinates (M : Representation) (u : PathCoordinates) :
    pathAction M (coordinates u) = action M u := by
  change action M (coordinates.symm (coordinates u)) = _
  rw [LinearEquiv.symm_apply_apply]

noncomputable def annihilator (M : Representation) : Ideal pathAlgebra :=
  RingHom.ker (pathAction M).toRingHom

instance (M : Representation) : (annihilator M).IsTwoSided :=
  inferInstanceAs (RingHom.ker (pathAction M).toRingHom).IsTwoSided

theorem mem_annihilator (M : Representation) (u : PathCoordinates) :
    coordinates u ∈ annihilator M ↔ action M u = 0 := by
  change pathAction M (coordinates u) = 0 ↔ _
  rw [pathAction_coordinates]

theorem actual_annihilator_line {a : ℂ} (ha : a ≠ 0) (u : PathCoordinates) :
    coordinates u ∈ annihilator (actual a) ↔ ∃ z : ℂ, u = z • (a • pPath + qPath) :=
  (mem_annihilator _ _).trans (actual_kernel_line ha u)

theorem actual_annihilator_at_zero (u : PathCoordinates) :
    coordinates u ∈ annihilator (actual 0) ↔ ∃ b q : ℂ, u = b • lastArrow + q • qPath :=
  (mem_annihilator _ _).trans (actual_zero_kernel u)

theorem actual_annihilator_distinguishes (a b : ℂ) :
    annihilator (actual a) = annihilator (actual b) ↔ a = b := by
  constructor
  · intro h
    have ha : action (actual a) (a • pPath + qPath) = 0 := by
      rw [actual_action_zero_iff]
      refine ⟨by simp [pPath, qPath], ?_, by simp [pPath, qPath], by simp [pPath, qPath]⟩
      funext i
      fin_cases i <;> simp [pPath, qPath]
    have hb := (mem_annihilator (actual a) (a • pPath + qPath)).mpr ha
    rw [h] at hb
    have hb' := (mem_annihilator (actual b) (a • pPath + qPath)).mp hb
    simpa [pPath, qPath] using ((actual_action_zero_iff b _).mp hb').2.2.2
  · rintro rfl
    rfl

theorem annihilator_preserved {M N : Representation} (h : Isomorphic M N) :
    annihilator M = annihilator N := by
  obtain ⟨f, hf, hc⟩ := h
  obtain ⟨hp, hq⟩ := path_squares hc
  have hzero e := isomorphic_zero_iff (show Isomorphic M N from ⟨f, hf, hc⟩) e
  ext u
  obtain ⟨u, rfl⟩ := coordinates.surjective u
  rw [mem_annihilator, mem_annihilator, action_zero_iff, action_zero_iff]
  have harrow : (∀ e, M e * u.2.1 e = 0) ↔ (∀ e, N e * u.2.1 e = 0) := by
    simp only [mul_eq_zero, hzero]
  have hre :
      (N 0 * N 2 * u.2.2 0 + N 1 * N 3 * u.2.2 1) * f 0 =
      f 3 * (M 0 * M 2 * u.2.2 0 + M 1 * M 3 * u.2.2 1) := by
    linear_combination u.2.2 0 * hp + u.2.2 1 * hq
  have hpaths : M 0 * M 2 * u.2.2 0 + M 1 * M 3 * u.2.2 1 = 0 ↔
      N 0 * N 2 * u.2.2 0 + N 1 * N 3 * u.2.2 1 = 0 := by
    constructor
    · intro h
      rw [h, mul_zero] at hre
      exact (mul_eq_zero.mp hre).resolve_right (hf 0)
    · intro h
      rw [h, zero_mul] at hre
      exact (mul_eq_zero.mp hre.symm).resolve_left (hf 3)
  rw [harrow, hpaths]

private noncomputable def relationCoordinates (a : ℂ) : ℂ × ℂ →ₗ[ℂ] PathCoordinates :=
  ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight lastArrow).coprod
    ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (a • pPath + qPath))

private theorem relationCoordinates_injective (a : ℂ) : Function.Injective (relationCoordinates a) := by
  intro u v h
  apply Prod.ext
  · have he := congrArg (fun z : PathCoordinates => z.2.1 3) h
    simpa [relationCoordinates, lastArrow, pPath, qPath] using he
  · have he := congrArg (fun z : PathCoordinates => z.2.2 1) h
    simpa [relationCoordinates, lastArrow, pPath, qPath] using he

private noncomputable def relationMap (a : ℂ) : ℂ × ℂ →ₗ[ℂ] pathAlgebra :=
  coordinates.toLinearMap.comp (relationCoordinates a)

private theorem relationMap_injective (a : ℂ) : Function.Injective (relationMap a) :=
  coordinates.injective.comp (relationCoordinates_injective a)

/-- The path action's kernel as a complex submodule of the fixed algebra. -/
noncomputable abbrev relationSpace (M : Representation) := LinearMap.ker (pathAction M).toLinearMap

theorem relationSpace_eq_annihilator (M : Representation) :
    relationSpace M = (annihilator M).restrictScalars ℂ := rfl

theorem relationSpace_finrank (a : ℂ) :
    Module.finrank ℂ (relationSpace (actual a)) = if a = 0 then 2 else 1 := by
  by_cases ha : a = 0
  · subst a
    have he : LinearMap.range (relationMap 0) = relationSpace (actual 0) := by
      ext x
      obtain ⟨u, rfl⟩ := coordinates.surjective x
      rw [LinearMap.mem_range, LinearMap.mem_ker, AlgHom.toLinearMap_apply,
        pathAction_coordinates, actual_zero_kernel]
      constructor
      · rintro ⟨⟨b, q⟩, h⟩
        refine ⟨b, q, ?_⟩
        have h' := coordinates.injective h
        simpa [relationCoordinates, zero_smul] using h'.symm
      · rintro ⟨b, q, rfl⟩
        refine ⟨(b, q), congrArg coordinates ?_⟩
        simp [relationCoordinates]
    rw [ite_eq_left rfl, ← he, LinearMap.finrank_range_of_inj (relationMap_injective 0),
      Module.finrank_prod, Module.finrank_self]
  · let f := (relationMap a).comp (LinearMap.inr ℂ ℂ ℂ)
    have hf : Function.Injective f := (relationMap_injective a).comp
      (fun x y h => congrArg Prod.snd h)
    have he : LinearMap.range f = relationSpace (actual a) := by
      ext x
      obtain ⟨u, rfl⟩ := coordinates.surjective x
      rw [LinearMap.mem_range, LinearMap.mem_ker, AlgHom.toLinearMap_apply,
        pathAction_coordinates, actual_kernel_line ha]
      constructor
      · rintro ⟨z, h⟩
        refine ⟨z, ?_⟩
        have h' : relationCoordinates a (0, z) = u := coordinates.injective h
        simpa [relationCoordinates] using h'.symm
      · rintro ⟨z, rfl⟩
        refine ⟨z, congrArg coordinates ?_⟩
        change relationCoordinates a (0, z) = _
        simp [relationCoordinates]
    rw [ite_eq_right ha, ← he, LinearMap.finrank_range_of_inj hf, Module.finrank_self]

theorem pathRelationQuotient_finrank (a : ℂ) :
    Module.finrank ℂ (pathAlgebra ⧸ relationSpace (actual a)) = if a = 0 then 8 else 9 := by
  have h := (relationSpace (actual a)).finrank_quotient_add_finrank
  rw [relationSpace_finrank, pathAlgebra_finrank] at h
  split_ifs at * <;> omega

end Incidence.DiamondRepresentation
