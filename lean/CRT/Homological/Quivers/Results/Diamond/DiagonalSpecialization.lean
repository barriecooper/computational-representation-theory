module

public import CRT.Homological.Quivers.Results.Diamond.TerminalResolution

@[expose] public section

namespace Incidence.DiamondRepresentation.Terminal

open Polynomial
noncomputable section

section Split

variable {K P F U V W : Type*} [Field K]
  [AddCommGroup P] [Module K P] [AddCommGroup F] [Module K F]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Specialization of a split presentation. A section need only carry
coordinates vanishing under reduction to lifts vanishing under reduction. -/
theorem reduce_kernel (p : P →ₗ[K] F) (q : U →ₗ[K] V)
    (α : P →ₗ[K] U) (β : F →ₗ[K] V) (s : F →ₗ[K] P)
    (ha : Function.Surjective α) (hs : ∀ f, p (s f) = f)
    (hc : ∀ x, q (α x) = β (p x)) (hz : ∀ f, β f = 0 → α (s f) = 0) :
    p.ker.map α = q.ker := by
  ext u
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [LinearMap.mem_ker,hc,LinearMap.mem_ker.mp hx,map_zero]
  · intro hu
    obtain ⟨x,rfl⟩ := ha u
    have he := (hc x).symm.trans (LinearMap.mem_ker.mp hu)
    exact ⟨x-s (p x),LinearMap.mem_ker.mpr (by rw [map_sub,hs,sub_self]),
      by rw [map_sub,hz _ he,sub_zero]⟩

/-- On numerical relations, the frame coordinate is precisely the
obstruction to lifting. -/
def defectMap (q : U →ₗ[K] V) (d : V →ₗ[K] W) :
    (d.comp q).ker →ₗ[K] d.ker :=
  (q.comp (d.comp q).ker.subtype).codRestrict _ fun u => u.property

theorem defectMap_surjective (q : U →ₗ[K] V) (d : V →ₗ[K] W)
    (hq : Function.Surjective q) : Function.Surjective (defectMap q d) := by
  intro v
  obtain ⟨u,hu⟩ := hq v.val
  refine ⟨⟨u,LinearMap.mem_ker.mpr ?_⟩,Subtype.ext hu⟩
  rw [LinearMap.comp_apply,hu]
  exact v.property

def defectEquiv (q : U →ₗ[K] V) (d : V →ₗ[K] W)
    (hq : Function.Surjective q) :
    ((d.comp q).ker ⧸ (defectMap q d).ker) ≃ₗ[K] d.ker :=
  (defectMap q d).quotKerEquivOfSurjective (defectMap_surjective q d hq)

theorem lift_iff (p : P →ₗ[K] F) (q : U →ₗ[K] V) (d : V →ₗ[K] W)
    (α : P →ₗ[K] U) (β : F →ₗ[K] V) (s : F →ₗ[K] P)
    (ha : Function.Surjective α) (hs : ∀ f, p (s f) = f)
    (hc : ∀ x, q (α x) = β (p x)) (hz : ∀ f, β f = 0 → α (s f) = 0)
    (u : (d.comp q).ker) :
    u ∈ (defectMap q d).ker ↔ ∃ x, p x = 0 ∧ α x = u.val := by
  rw [LinearMap.mem_ker,← Subtype.val_inj]
  change u.val ∈ q.ker ↔ _
  rw [← reduce_kernel p q α β s ha hs hc hz]
  exact exists_congr fun _ => and_congr_left' LinearMap.mem_ker

end Split

variable {ι R : Type*} [CommRing R]

def diagonalMap (d : ι → R) : (ι → R) →ₗ[R] (ι → R) where
  toFun x i := d i*x i
  map_add' x y := by ext; simp [mul_add]
  map_smul' c x := by ext; simp [mul_left_comm]

abbrev Cyclic (x : R) := R ⧸ Ideal.span ({x} : Set R)

def residue (d : ι → R) : (ι → R) →ₗ[R] (∀ i, Cyclic (d i)) :=
  LinearMap.pi fun i => (Ideal.span {d i}).mkQ.comp (LinearMap.proj i)

theorem diagonal_exact [IsDomain R] (d : ι → R) (hd : ∀ i, d i ≠ 0) :
    Function.Injective (diagonalMap d) ∧ (diagonalMap d).range = (residue d).ker ∧
      Function.Surjective (residue d) := by
  refine ⟨fun x y h => funext fun i => mul_left_cancel₀ (hd i) (congrFun h i),?_,?_⟩
  · ext y
    have he : y ∈ (residue d).ker ↔ ∀ i, d i ∣ y i := by
      rw [LinearMap.mem_ker,funext_iff]
      apply forall_congr'
      intro i
      change (Ideal.span {d i}).mkQ (y i) = 0 ↔ _
      rw [← LinearMap.mem_ker,Submodule.ker_mkQ,Ideal.mem_span_singleton]
    rw [he]
    constructor
    · rintro ⟨x,rfl⟩ i
      exact ⟨x i,rfl⟩
    · intro h
      choose x hx using h
      exact ⟨x,funext fun i => (hx i).symm⟩
  · intro y
    choose x hx using fun i => (Ideal.span ({d i} : Set R)).mkQ_surjective (y i)
    exact ⟨x,funext hx⟩

/-- Degree-one homology of the evaluated two-term diagonal complex. -/
def supportEquiv (d : ι → ℂ) :
    (diagonalMap d).ker ≃ₗ[ℂ] ({i // d i = 0} → ℂ) := by
  classical
  exact {
    toFun := fun x i => x.val i.val
    invFun := fun y => ⟨fun i => if h : d i = 0 then y ⟨i,h⟩ else 0, by
      rw [LinearMap.mem_ker]
      ext i
      by_cases hi : d i = 0 <;> simp [diagonalMap,hi]⟩
    left_inv := by
      intro x
      apply Subtype.ext
      funext i
      have he : d i*x.val i = 0 := congrFun (LinearMap.mem_ker.mp x.property) i
      by_cases hi : d i = 0
      · simp [hi]
      · simp [hi,(mul_eq_zero.mp he).resolve_left hi]
    right_inv := by intro y; funext i; simp [i.property]
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

theorem defect_dimension [Fintype ι] (d : ι → ParameterRing) (z : ℂ) :
    Module.finrank ℂ (diagonalMap (fun i => (d i).eval z)).ker =
      Fintype.card {i // (d i).eval z = 0} := by
  rw [(supportEquiv _).finrank_eq,Module.finrank_pi]

/-- Repeated powers retain the same pointwise kernel, while the
presentation remembers the power in the cyclic quotient. -/
theorem power_support (d : ι → ParameterRing) (m : ι → ℕ) (hm : ∀ i, m i ≠ 0) (z : ℂ) :
    (diagonalMap (fun i => ((d i)^(m i)).eval z)).ker =
      (diagonalMap (fun i => (d i).eval z)).ker := by
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_ker,funext_iff,funext_iff]
  apply forall_congr'
  intro i
  simp [diagonalMap,mul_eq_zero,pow_eq_zero_iff (hm i)]

abbrev DiamondCokernel (z : R) :=
  (Fin 7 → R) × Cyclic (z*(z-1)) × Cyclic (z*(z+1)) × Cyclic z

def modFactor (a : R) : R →ₗ[R] Cyclic a := (Ideal.span {a}).mkQ

theorem modFactor_zero (a x : R) : modFactor a x = 0 ↔ a ∣ x := by
  rw [modFactor,← LinearMap.mem_ker,Submodule.ker_mkQ,Ideal.mem_span_singleton]

/-- Seven unsupported entries and the residues of the three weighted
entries, in the same order as the free frame. -/
def ambientResidue (z : R) : MatrixFour R →ₗ[R] DiamondCokernel z where
  toFun M := (![M 0 1,M 0 2,M 0 3,M 1 2,M 1 3,M 2 1,M 2 3],
    modFactor (z*(z-1)) (M 3 1),modFactor (z*(z+1)) (M 3 2),modFactor z (M 3 0))
  map_add' M N := by
    refine Prod.ext ?_ (Prod.ext (map_add (modFactor (z*(z-1))) (M 3 1) (N 3 1))
      (Prod.ext (map_add (modFactor (z*(z+1))) (M 3 2) (N 3 2)) (map_add (modFactor z) (M 3 0) (N 3 0))))
    funext i; fin_cases i <;> rfl
  map_smul' a M := by
    refine Prod.ext ?_ (Prod.ext (map_smul (modFactor (z*(z-1))) a (M 3 1))
      (Prod.ext (map_smul (modFactor (z*(z+1))) a (M 3 2)) (map_smul (modFactor z) a (M 3 0))))
    funext i; fin_cases i <;> rfl

theorem ambient_surjective (z : R) : Function.Surjective (ambientResidue z) := by
  rintro ⟨f,x,y,w⟩
  obtain ⟨a,ha⟩ := (Ideal.span ({z*(z-1)} : Set R)).mkQ_surjective x
  obtain ⟨b,hb⟩ := (Ideal.span ({z*(z+1)} : Set R)).mkQ_surjective y
  obtain ⟨c,hc⟩ := (Ideal.span ({z} : Set R)).mkQ_surjective w
  refine ⟨Matrix.of ![![0,f 0,f 1,f 2],![0,0,f 3,f 4],![0,f 5,0,f 6],![c,a,b,0]],
    Prod.ext ?_ (Prod.ext ha (Prod.ext hb hc))⟩
  funext i; fin_cases i <;> rfl

theorem ambient_kernel (z c : R) (hc : c+c = 1) :
    (ambientResidue z).ker = (sharedTerminalImage (z*(z-1)) (z*(z+1))).toSubmodule := by
  ext M
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have hf (i : Fin 7) := congrFun (congrArg Prod.fst h) i
    have a : M 0 1 = 0 := hf 0
    have b : M 0 2 = 0 := hf 1
    have e : M 0 3 = 0 := hf 2
    have f : M 1 2 = 0 := hf 3
    have g : M 1 3 = 0 := hf 4
    have h' : M 2 1 = 0 := hf 5
    have k : M 2 3 = 0 := hf 6
    obtain ⟨u,hu⟩ := (modFactor_zero (z*(z-1)) (M 3 1)).mp
      (congrArg (fun x : DiamondCokernel z => x.2.1) h)
    obtain ⟨v,hv⟩ := (modFactor_zero (z*(z+1)) (M 3 2)).mp
      (congrArg (fun x : DiamondCokernel z => x.2.2.1) h)
    obtain ⟨w,hw⟩ := (modFactor_zero z (M 3 0)).mp
      (congrArg (fun x : DiamondCokernel z => x.2.2.2) h)
    let p : Frame R := (fun i => M i i,![M 1 0,M 2 0],u,v,w)
    have he : M = (frameMap z c hc p).val := by
      rw [entries]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [p,a,b,e,f,g,h',k,hu,hv,hw]
    rw [he]
    exact (frameMap z c hc p).property
  · intro h
    obtain ⟨p,hp⟩ := frame_surjective z c hc ⟨M,h⟩
    have he : (frameMap z c hc p).val = M := congrArg Subtype.val hp
    rw [← he,entries]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext i; fin_cases i <;> rfl
    · exact (modFactor_zero _ _).mpr ⟨p.2.2.1,rfl⟩
    · exact (modFactor_zero _ _).mpr ⟨p.2.2.2.1,rfl⟩
    · exact (modFactor_zero _ _).mpr ⟨p.2.2.2.2,rfl⟩

def ambientEquiv (z c : R) (hc : c+c = 1) :
    (MatrixFour R ⧸ (sharedTerminalImage (z*(z-1)) (z*(z+1))).toSubmodule) ≃ₗ[R]
      DiamondCokernel z := by
  rw [← ambient_kernel z c hc]
  exact (ambientResidue z).quotKerEquivOfSurjective (ambient_surjective z)

def polynomialCokernel :
    (MatrixFour ParameterRing ⧸ (sharedTerminalImage sharedMinus sharedPlus).toSubmodule)
      ≃ₗ[ParameterRing] DiamondCokernel (X : ParameterRing) :=
  ambientEquiv X (C (1/2)) (by rw [← C_add]; norm_num)

end
end Incidence.DiamondRepresentation.Terminal
