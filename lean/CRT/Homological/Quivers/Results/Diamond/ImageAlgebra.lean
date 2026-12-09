module

public import CRT.Homological.Quivers.Results.Diamond.ImageSpecialization

@[expose] public section

namespace Incidence.DiamondRepresentation

open Matrix

def incidenceLinear : QuotientCoordinates ℂ →ₗ[ℂ] MatrixFour ℂ :=
  (actionLinear (weights (-1))).comp representatives

def readCoordinates (m : MatrixFour ℂ) : QuotientCoordinates ℂ :=
  (fun i => m i i, fun e => m (target e) (source e), m 3 0)

theorem incidence_entries (u : QuotientCoordinates ℂ) :
    incidenceLinear u = Matrix.of ![![u.1 0, 0, 0, 0],
      ![u.2.1 0, u.1 1, 0, 0], ![u.2.1 1, 0, u.1 2, 0],
      ![u.2.2, u.2.1 2, u.2.1 3, u.1 3]] := by
  apply Matrix.ext
  intro i j
  change action (weights (-1)) (representatives u) i j = _
  fin_cases i <;> fin_cases j <;> simp [action, weights]

theorem read_incidence (u : QuotientCoordinates ℂ) : readCoordinates (incidenceLinear u) = u := by
  rw [incidence_entries]
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun e => ?_) rfl)
  · fin_cases i <;> rfl
  · fin_cases e <;> rfl

theorem weighted_image_entries (a : ℂ) (u : PathCoordinates) :
    action (weights a) u =
      incidenceLinear (u.1, ![u.2.1 0, u.2.1 1, u.2.1 2, -a * u.2.1 3],
        u.2.2 0 - a * u.2.2 1) := by
  rw [incidence_entries]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [action, weights, sub_eq_add_neg]

/-- Exactly the independent entries of the diamond incidence pattern, with
the terminal right-arrow entry forced to zero only at zero parameter. -/
theorem image_support_iff (a : ℂ) (m : MatrixFour ℂ) :
    m ∈ imageAlgebra a ↔ m = incidenceLinear (readCoordinates m) ∧ (a = 0 → m 3 2 = 0) := by
  constructor
  · rintro ⟨u, hu⟩
    change action (weights a) u = m at hu
    obtain rfl := hu
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [weighted_image_entries]
      conv_rhs => rw [weighted_image_entries, read_incidence]
    · intro ha
      subst a
      simp [action, weights]
  · rintro ⟨hm, h0⟩
    let w := readCoordinates m
    have hmw : m = incidenceLinear w := hm
    rw [hmw]
    let c := if a = 0 then 0 else w.2.1 3 / -a
    have hc : -a * c = w.2.1 3 := by
      by_cases ha : a = 0
      · simp [c, ha, show w.2.1 3 = 0 from h0 ha]
      · unfold c
        rw [ite_eq_right ha, mul_comm, div_mul_cancel₀ _ (neg_ne_zero.mpr ha)]
    refine ⟨representatives (w.1, ![w.2.1 0, w.2.1 1, w.2.1 2, c], w.2.2), ?_⟩
    change action (weights a) (representatives _) = _
    rw [weighted_image_entries]
    congr 1
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) ?_)
    · fin_cases i
      · rfl
      · rfl
      · rfl
      · exact hc
    · change w.2.2 - a * 0 = w.2.2
      simp

theorem image_nonzero_eq {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    imageAlgebra a = imageAlgebra b := by
  ext m
  rw [image_support_iff, image_support_iff]
  simp [ha, hb]

theorem image_is_actual (a : ℂ) : imageAlgebra a = (pathAction (actual a)).range := by
  ext m
  constructor
  · rintro ⟨u, hu⟩
    change action (weights a) u = m at hu
    refine ⟨coordinates u, ?_⟩
    change pathAction (actual a) (coordinates u) = m
    rw [pathAction_coordinates, ← weights_complex]
    exact hu
  · rintro ⟨u, rfl⟩
    obtain ⟨v, rfl⟩ := coordinates.surjective u
    refine ⟨v, ?_⟩
    change action (weights a) v = pathAction (actual a) (coordinates v)
    rw [pathAction_coordinates, weights_complex]

/-- The actual image is the algebra quotient by the accepted annihilator. -/
noncomputable def actualQuotientEquiv (a : ℂ) :
    (pathAlgebra ⧸ annihilator (actual a)) ≃ₐ[ℂ] (pathAction (actual a)).range :=
  Ideal.quotientKerEquivRange (pathAction (actual a))

theorem vertex_mem_image (a : ℂ) (i : Fin 4) :
    Matrix.single i i (1 : ℂ) ∈ imageAlgebra a := by
  refine ⟨(Pi.single i 1, 0, 0), ?_⟩
  change action (weights a) (Pi.single i 1, 0, 0) = _
  rw [weighted_image_entries, incidence_entries]
  apply Matrix.ext
  intro j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Matrix.single]

/-- Corner projection onto the matrix entry with the indicated target and source. -/
theorem image_corner_entry (i j : Fin 4) (m : MatrixFour ℂ) :
    Matrix.single j j 1 * m * Matrix.single i i 1 = Matrix.single j i (m j i) := by
  simp

theorem image_corner_exists_iff (a : ℂ) (i j : Fin 4) (c : ℂ) :
    (∃ m : imageAlgebra a, Matrix.single j j 1 * m.val * Matrix.single i i 1 =
      Matrix.single j i c) ↔ Matrix.single j i c ∈ imageAlgebra a := by
  constructor
  · rintro ⟨m, hm⟩
    rw [← hm]
    exact (imageAlgebra a).mul_mem
      ((imageAlgebra a).mul_mem (vertex_mem_image a j) m.property) (vertex_mem_image a i)
  · intro hc
    refine ⟨⟨_, hc⟩, ?_⟩
    rw [image_corner_entry]
    change Matrix.single j i (Matrix.single j i c j i) = Matrix.single j i c
    rw [Matrix.single_apply_same]

abbrev ZeroCoordinates := (Fin 4 → ℂ) × (Fin 3 → ℂ) × ℂ

def zeroEmbed : ZeroCoordinates →ₗ[ℂ] QuotientCoordinates ℂ where
  toFun u := (u.1, ![u.2.1 0, u.2.1 1, u.2.1 2, 0], u.2.2)
  map_add' u v := by
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
    fin_cases i <;> simp
  map_smul' c u := by
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
    fin_cases i <;> simp

def zeroImageLinear : ZeroCoordinates →ₗ[ℂ] imageAlgebra (0 : ℂ) :=
  (comparison 0).toLinearMap.comp ((familyLinear 0).comp zeroEmbed)

theorem zeroImage_bijective : Function.Bijective zeroImageLinear := by
  constructor
  · apply (injective_iff_map_eq_zero zeroImageLinear).mpr
    intro u hu
    have h := (comparison_coords_zero_iff 0 (zeroEmbed u)).mp hu
    refine Prod.ext h.1 (Prod.ext (funext fun j => ?_) h.2.2.2.2.2)
    fin_cases j
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
  · intro m
    obtain ⟨v, rfl⟩ := comparison_surjective (0 : ℂ) m
    obtain ⟨u, rfl⟩ := familyLinear_surjective 0 v
    refine ⟨(u.1, (fun i => u.2.1 i.castSucc), u.2.2), Subtype.ext ?_⟩
    change action (weights 0) (representatives (zeroEmbed _)) =
      action (weights 0) (representatives u)
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [weights, action, zeroEmbed]

noncomputable def zeroImageCoordinates : ZeroCoordinates ≃ₗ[ℂ] imageAlgebra (0 : ℂ) :=
  LinearEquiv.ofBijective zeroImageLinear zeroImage_bijective

theorem zeroImage_finrank : Module.finrank ℂ (imageAlgebra (0 : ℂ)) = 8 := by
  rw [← zeroImageCoordinates.finrank_eq]
  simp [ZeroCoordinates, Module.finrank_prod]

theorem activeImage_finrank {a : ℂ} (ha : a ≠ 0) : Module.finrank ℂ (imageAlgebra a) = 9 := by
  rw [← (comparisonEquiv ha).toLinearEquiv.finrank_eq, family_finrank]

/-- The explicit product in the family coordinates. The long paths from
both middle vertices contribute, with the right path identified with `-a p`. -/
def familyProduct {S : Type*} [CommRing S] (a : S) (u v : QuotientCoordinates S) : QuotientCoordinates S :=
  (fun i => u.1 i * v.1 i,
    fun e => u.1 (target e) * v.2.1 e + u.2.1 e * v.1 (source e),
    u.1 3 * v.2.2 + u.2.1 2 * v.2.1 0 - a * (u.2.1 3 * v.2.1 1) + u.2.2 * v.1 0)

theorem familyLinear_mul {S : Type*} [CommRing S] (a : S) (u v : QuotientCoordinates S) :
    familyLinear a (familyProduct a u v) = familyLinear a u * familyLinear a v := by
  have h : familyProduct a u v = normalize a (concatenate (representatives u) (representatives v)) := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp [familyProduct, normalize, concatenate]
    ring
  apply Subtype.ext
  rw [h, familyLinear_val, pair_normalize]
  exact Prod.ext (action_mul _ _ _) (rightEdge_mul _ _)

/-- A homogeneous element has coordinates only in its indicated path length. -/
def homogeneous {S : Type*} [CommRing S] (n : ℕ) (u : QuotientCoordinates S) : Prop :=
  (n ≠ 0 → u.1 = 0) ∧ (n ≠ 1 → u.2.1 = 0) ∧ (n ≠ 2 → u.2.2 = 0)

theorem homogeneous_decomposition {S : Type*} [CommRing S] (u : QuotientCoordinates S) :
    ∃ x y z, homogeneous 0 x ∧ homogeneous 1 y ∧ homogeneous 2 z ∧ x + y + z = u := by
  refine ⟨(u.1, 0, 0), (0, u.2.1, 0), (0, 0, u.2.2), ?_⟩
  simp [homogeneous]

theorem homogeneous_mul {S : Type*} [CommRing S] (a : S)
    {d e : ℕ} {u v : QuotientCoordinates S}
    (hu : homogeneous d u) (hv : homogeneous e v) :
    homogeneous (d + e) (familyProduct a u v) := by
  have term {i j : ℕ} {x y : S} (hx : d ≠ i → x = 0) (hy : e ≠ j → y = 0)
      (hn : d + e ≠ i + j) : x * y = 0 := by
    by_cases hd : d = i
    · have he : e ≠ j := fun h => hn (congrArg₂ (· + ·) hd h)
      rw [hy he, mul_zero]
    · rw [hx hd, zero_mul]
  have ud (i : Fin 4) (h : d ≠ 0) : u.1 i = 0 := congrFun (hu.1 h) i
  have vd (i : Fin 4) (h : e ≠ 0) : v.1 i = 0 := congrFun (hv.1 h) i
  have ue (i : Fin 4) (h : d ≠ 1) : u.2.1 i = 0 := congrFun (hu.2.1 h) i
  have ve (i : Fin 4) (h : e ≠ 1) : v.2.1 i = 0 := congrFun (hv.2.1 h) i
  refine ⟨fun h => funext fun i => term (ud i) (vd i) h, ?_, ?_⟩
  · intro h
    funext i
    change u.1 (target i) * v.2.1 i + u.2.1 i * v.1 (source i) = 0
    rw [term (ud _) (ve i) h, term (ue i) (vd _) h, zero_add]
  · intro h
    change u.1 3 * v.2.2 + u.2.1 2 * v.2.1 0 - a * (u.2.1 3 * v.2.1 1) +
      u.2.2 * v.1 0 = 0
    rw [term (ud 3) hv.2.2 h, term (ue 2) (ve 0) h, term (ue 3) (ve 1) h,
      term hu.2.2 (vd 0) h]
    simp

theorem positive_cube_zero {S : Type*} [CommRing S] (a : S)
    {u v w : QuotientCoordinates S} (hu : u.1 = 0) (hv : v.1 = 0) (hw : w.1 = 0) :
    familyProduct a (familyProduct a u v) w = 0 := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_)
  · simp [familyProduct, hu]
  · simp [familyProduct, hu, hv]
  · simp [familyProduct, hu, hv, hw]

theorem diagonal_surjective {S : Type*} [CommRing S] (a : S) :
    (∀ u v, (familyProduct a u v).1 = u.1 * v.1) ∧
      Function.Surjective (fun u : QuotientCoordinates S => u.1) :=
  ⟨fun _ _ => rfl, fun d => ⟨(d, 0, 0), rfl⟩⟩

end Incidence.DiamondRepresentation
