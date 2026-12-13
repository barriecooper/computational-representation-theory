module

public import CRT.Homological.Quivers.Results.Diamond.SharedTerminal

@[expose] public section

namespace Incidence.DiamondRepresentation.Terminal

open Polynomial
noncomputable section

variable {R : Type*} [CommRing R]

def row (a b : R) : R × R →ₗ[R] R :=
  a • LinearMap.fst R R R + b • LinearMap.snd R R R

def relation (a b : R) : R →ₗ[R] R × R :=
  (LinearMap.mulLeft R b).prod (LinearMap.mulLeft R (-a))

/-- Split the contractible summand off the resolution. -/
def split (a b u v : R) (h : a*u+b*v = 1) : (R × R) ≃ₗ[R] (R × R) where
  toFun p := (v*p.1-u*p.2,a*p.1+b*p.2)
  invFun p := (b*p.1+u*p.2,-a*p.1+v*p.2)
  left_inv p := by
    apply Prod.ext <;> dsimp <;> [linear_combination p.1*h; linear_combination p.2*h]
  right_inv p := by
    apply Prod.ext <;> dsimp <;> [linear_combination p.1*h; linear_combination p.2*h]
  map_add' x y := by ext <;> simp <;> ring
  map_smul' c x := by ext <;> simp <;> ring

variable (d a b u v : R) (h : a*u+b*v = 1)
include h

theorem split_relation (c : R) : split a b u v h (relation a b c) = (c,0) := by
  change (v*(b*c)-u*(-a*c),a*(b*c)+b*(-a*c)) = _
  exact Prod.ext (by dsimp; linear_combination c*h) (by dsimp; ring)

theorem exact_resolution [IsDomain R] (hd : d ≠ 0) :
    Function.Injective (relation a b) ∧
    LinearMap.range (relation a b) = LinearMap.ker (row (d*a) (d*b)) ∧
    LinearMap.range (row (d*a) (d*b)) = LinearMap.ker (Ideal.span ({d} : Set R)).mkQ ∧
    Function.Surjective (Ideal.span ({d} : Set R)).mkQ := by
  refine ⟨fun x y e => ?_, ?_, ?_, Submodule.mkQ_surjective _⟩
  · have he := congrArg (split a b u v h) e
    rw [split_relation,split_relation] at he
    exact congrArg Prod.fst he
  · ext p
    rw [LinearMap.mem_ker]
    change _ ↔ d*a*p.1+d*b*p.2 = 0
    constructor
    · rintro ⟨x,rfl⟩
      change d*a*(b*x)+d*b*(-a*x) = 0
      ring
    · intro hp
      refine ⟨v*p.1-u*p.2,(split a b u v h).injective ?_⟩
      rw [split_relation]
      refine Prod.ext rfl ?_
      change 0 = a*p.1+b*p.2
      apply mul_left_cancel₀ hd
      linear_combination -hp
  · rw [Submodule.ker_mkQ]
    ext x
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨a*p.1+b*p.2,by change d*a*p.1+d*b*p.2 = _; ring⟩
    · rintro ⟨x,rfl⟩
      exact ⟨(u*x,v*x),by change d*a*(u*x)+d*b*(v*x) = _; linear_combination d*x*h⟩

/-- Projection of cycles onto the second split coordinate, also when d vanishes. -/
def compareCycles :
    LinearMap.ker (row (d*a) (d*b)) →ₗ[R] LinearMap.ker (LinearMap.mulLeft R d) :=
  ((row a b).comp (LinearMap.ker (row (d*a) (d*b))).subtype).codRestrict _ fun p => by
    have hp := LinearMap.mem_ker.mp p.property
    change d*a*p.val.1+d*b*p.val.2 = 0 at hp
    change d*(a*p.val.1+b*p.val.2) = 0
    linear_combination hp

theorem compare_exact :
    Function.Surjective (compareCycles d a b) ∧
    ∀ p, compareCycles d a b p = 0 ↔ p.val ∈ LinearMap.range (relation a b) := by
  constructor
  · intro x
    have hx : d*x.val = 0 := x.property
    refine ⟨⟨(u*x.val,v*x.val),?_⟩,Subtype.ext ?_⟩
    · change d*a*(u*x.val)+d*b*(v*x.val) = 0
      linear_combination d*x.val*h + hx
    · change a*(u*x.val)+b*(v*x.val) = x.val
      linear_combination x.val*h
  · intro p
    rw [← Subtype.val_inj]
    change a*p.val.1+b*p.val.2 = 0 ↔ _
    constructor
    · intro hp
      refine ⟨v*p.val.1-u*p.val.2,(split a b u v h).injective ?_⟩
      rw [split_relation]
      exact Prod.ext rfl hp.symm
    · rintro ⟨x,hx⟩
      rw [← hx]
      change a*(b*x)+b*(-a*x) = 0
      ring

omit h in
theorem shared_exact :
    Function.Injective (relation (X-1 : ParameterRing) (X+1)) ∧
    LinearMap.range (relation (X-1) (X+1)) = LinearMap.ker (row sharedMinus sharedPlus) ∧
    LinearMap.range (row sharedMinus sharedPlus) =
      LinearMap.ker (Ideal.span ({X} : Set ParameterRing)).mkQ ∧
    Function.Surjective (Ideal.span ({X} : Set ParameterRing)).mkQ := by
  apply exact_resolution X (X-1) (X+1) (-C (1/2)) (C (1/2)) _ X_ne_zero
  have hh : (C (1/2) : ParameterRing)+C (1/2) = 1 := by rw [← C_add]; norm_num
  linear_combination hh

/-- Homology modulo the boundaries characterized by compare_exact. -/
def homologyEquiv (h : a*u+b*v = 1) :
    (LinearMap.ker (row (d*a) (d*b)) ⧸ LinearMap.ker (compareCycles d a b)) ≃ₗ[R]
      LinearMap.ker (LinearMap.mulLeft R d) :=
  (compareCycles d a b).quotKerEquivOfSurjective (compare_exact d a b u v h).1

omit h in
theorem specialized (z p q : ℂ) :
    sharedMinus.eval z*p+sharedPlus.eval z*q = 0 ↔
      z = 0 ∨ ∃ c, (p,q) = relation (z-1) (z+1) c := by
  simp only [sharedMinus,sharedPlus,eval_mul,eval_sub,eval_add,eval_X,eval_one]
  by_cases hz : z = 0
  · simp [hz]
  rw [or_iff_right hz]
  have he := (exact_resolution z (z-1) (z+1) (-1/2) (1/2) (by ring) hz).2.1
  change (p,q) ∈ LinearMap.ker (row (z*(z-1)) (z*(z+1))) ↔ _
  rw [← he]
  exact exists_congr fun _ => eq_comm

/-- At zero the difference induces the isomorphism, with generator (1,0). -/
def difference : ℂ × ℂ →ₗ[ℂ] ℂ := row 1 (-1)

omit h in
theorem diagonal :
    Function.Injective (relation (-1 : ℂ) 1) ∧
    LinearMap.range (relation (-1 : ℂ) 1) = LinearMap.ker difference ∧
    difference (1,0) = 1 := by
  have he := exact_resolution (1 : ℂ) (-1) 1 0 1 (by ring) one_ne_zero
  refine ⟨he.1,?_,by change (1:ℂ)*1+(-1)*0 = 1; ring⟩
  rw [he.2.1]
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  change 1*(-1)*x.1+1*1*x.2 = 0 ↔ 1*x.1+(-1)*x.2 = 0
  constructor <;> intro hx <;> linear_combination -hx

def zeroHomology : ((ℂ × ℂ) ⧸ LinearMap.range (relation (-1 : ℂ) 1)) ≃ₗ[ℂ] ℂ := by
  rw [diagonal.2.1]
  exact difference.quotKerEquivOfSurjective fun x =>
    ⟨(x,0),by change 1*x+(-1)*0 = x; ring⟩

/-- Coefficients of the six unit entries and three principal generators.
These coordinates remain free even when a generator evaluates to zero. -/
abbrev Frame (S : Type*) := (Fin 4 → S) × (Fin 2 → S) × S × S × S

def generate (I : Ideal R) (x : R) (hx : x ∈ I) : R →ₗ[R] I :=
  (LinearMap.mulLeft R x).codRestrict I fun y => I.mul_mem_right y hx

def frameMap (z c : R) (hc : c+c = 1) :
    Frame R →ₗ[R] sharedTerminalImage (z*(z-1)) (z*(z+1)) :=
  let m := z*(z-1)
  let p := z*(z+1)
  let f := generate (Ideal.span {m}) m (Ideal.subset_span (by simp))
  let g := generate (Ideal.span {p}) p (Ideal.subset_span (by simp))
  let l := generate (Ideal.span {m,p}) z (by
    apply Ideal.mem_span_pair.mpr
    exact ⟨-c,c,by dsimp [m,p]; linear_combination z*hc⟩)
  (sharedImageCoordinates m p).toLinearMap.comp
    (LinearMap.id.prodMap (LinearMap.id.prodMap (f.prodMap (g.prodMap l))))

omit h in
theorem frame_surjective (z c : R) (hc : c+c = 1) : Function.Surjective (frameMap z c hc) := by
  intro y
  obtain ⟨⟨f,g,i,j,k⟩,rfl⟩ := (sharedImageCoordinates (z*(z-1)) (z*(z+1))).surjective y
  obtain ⟨x,hx⟩ := Ideal.mem_span_singleton.mp i.property
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp j.property
  obtain ⟨p,q,hpq⟩ := Ideal.mem_span_pair.mp k.property
  refine ⟨(f,g,x,y,p*(z-1)+q*(z+1)),?_⟩
  apply congrArg (sharedImageCoordinates (z*(z-1)) (z*(z+1)))
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext (Subtype.ext hx.symm)
    (Prod.ext (Subtype.ext hy.symm) (Subtype.ext ?_))))
  change z*(p*(z-1)+q*(z+1)) = k.val
  linear_combination hpq

omit h in
theorem frame_kernel (z c : R) (hc : c+c = 1) (x : Frame R) :
    frameMap z c hc x = 0 ↔ x.1 = 0 ∧ x.2.1 = 0 ∧
      z*(z-1)*x.2.2.1 = 0 ∧ z*(z+1)*x.2.2.2.1 = 0 ∧ z*x.2.2.2.2 = 0 := by
  unfold frameMap
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]
  simp only [LinearMap.prodMap_apply, LinearMap.id_apply, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  simp only [← Subtype.val_inj,ZeroMemClass.coe_zero]
  rfl

def polynomialFrame : Frame ParameterRing ≃ₗ[ParameterRing] sharedTerminalImage sharedMinus sharedPlus :=
  let c : ParameterRing := C (1/2)
  have hc : c+c = 1 := by unfold c; rw [← C_add]; norm_num
  LinearEquiv.ofBijective (frameMap X c hc) ⟨by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hm : (X-1 : ParameterRing) ≠ 0 := fun e => by
      have := congrArg (eval 0) e
      norm_num at this
    have hp : (X+1 : ParameterRing) ≠ 0 := fun e => by
      have := congrArg (eval 0) e
      norm_num at this
    simpa [frame_kernel, mul_eq_zero,hm,hp,X_ne_zero,Prod.ext_iff] using hx,
    frame_surjective X c hc⟩

omit h in
theorem defect (z : ℂ) :
    Module.finrank ℂ (frameMap z (1/2) (by norm_num)).ker =
      if z = 0 then 3 else if z = 1 ∨ z = -1 then 1 else 0 := by
  let f := frameMap z (1/2) (by norm_num)
  have hd := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (frame_surjective _ _ _), finrank_top] at hd
  have hr := sharedTerminal_specialized_rank z
  rw [show sharedMinus.eval z = z*(z-1) by simp [sharedMinus],
    show sharedPlus.eval z = z*(z+1) by simp [sharedPlus]] at hr
  rw [hr,show Module.finrank ℂ (Frame ℂ) = 9 by simp [Frame,Module.finrank_prod]] at hd
  change Module.finrank ℂ f.ker = _
  split_ifs at * <;> omega

def mapFrame {S : Type*} [CommRing S] (φ : R →+* S) (x : Frame R) : Frame S :=
  (φ ∘ x.1,φ ∘ x.2.1,φ x.2.2.1,φ x.2.2.2.1,φ x.2.2.2.2)

omit h in
theorem entries (z c : R) (hc : c+c = 1) (x : Frame R) :
    (frameMap z c hc x).val = Matrix.of
      ![![x.1 0,0,0,0],![x.2.1 0,x.1 1,0,0],![x.2.1 1,0,x.1 2,0],
        ![z*x.2.2.2.2,z*(z-1)*x.2.2.1,z*(z+1)*x.2.2.2.1,x.1 3]] := rfl

omit h in
/-- Evaluation of polynomial image elements factors through reduction
of their free coordinates, followed by the numerical comparison. -/
theorem comparison_square (z : ℂ) (x : Frame ParameterRing) :
    (mapSharedImage (evalRingHom z) sharedMinus sharedPlus (polynomialFrame x)).val =
      (frameMap z (1/2) (by norm_num) (mapFrame (evalRingHom z) x)).val := by
  have hc : (C (1/2) : ParameterRing)+C (1/2) = 1 := by rw [← C_add]; norm_num
  change (evalRingHom z).mapMatrix (frameMap X (C (1/2)) hc x).val = _
  rw [entries,entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mapFrame,RingHom.mapMatrix_apply]

/-- The path action in free image coordinates, before evaluation can
collapse any of the principal generators. -/
def pathFrame (z : R) : PathCoordinatesOver R →ₗ[R] Frame R where
  toFun q := (q.1,![q.2.1 0,q.2.1 1],q.2.1 2,q.2.1 3,(z-1)*q.2.2 0+(z+1)*q.2.2 1)
  map_add' q p := by
    simp only [Prod.mk_add_mk,Prod.fst_add,Prod.snd_add,Pi.add_apply,mul_add]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl ?_)))
    · funext i; fin_cases i <;> rfl
    · ring
  map_smul' c q := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl ?_)))
    · funext i; fin_cases i <;> rfl
    · simp [smul_eq_mul]; ring

omit h in
theorem path_surjective (z c : R) (hc : c+c = 1) : Function.Surjective (pathFrame z) := by
  rintro ⟨f,g,x,y,w⟩
  refine ⟨(f,![g 0,g 1,x,y],![-c*w,c*w]),Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl ?_)))⟩
  · funext i; fin_cases i <;> rfl
  · change (z-1)*(-c*w)+(z+1)*(c*w) = w
    linear_combination w*hc

omit h in
theorem path_factor (z c : R) (hc : c+c = 1) (q : PathCoordinatesOver R) :
    (frameMap z c hc (pathFrame z q)).val = action (sharedWeights (z*(z-1)) (z*(z+1))) q := by
  rw [entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [action,sharedWeights,pathFrame]
  ring

omit h in
theorem polynomial_path_kernel (q : PathCoordinatesOver ParameterRing) :
    action (sharedWeights sharedMinus sharedPlus) q = 0 ↔ pathFrame X q = 0 := by
  have he : (polynomialFrame (pathFrame X q)).val = action (sharedWeights sharedMinus sharedPlus) q :=
    path_factor X (C (1/2)) (by rw [← C_add]; norm_num) q
  rw [← he,← LinearEquiv.map_eq_zero_iff polynomialFrame]
  exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩

omit h in
theorem lifted_relations (z : ℂ) (q : PathCoordinatesOver ℂ) :
    pathFrame z q = 0 ↔ ∃ p : PathCoordinatesOver ParameterRing,
      action (sharedWeights sharedMinus sharedPlus) p = 0 ∧ mapPaths (evalRingHom z) p = q := by
  have natural (p : PathCoordinatesOver ParameterRing) :
      pathFrame z (mapPaths (evalRingHom z) p) = mapFrame (evalRingHom z) (pathFrame X p) := by
    simp [pathFrame,mapFrame,mapPaths,Function.comp_def]
    funext i; fin_cases i <;> rfl
  constructor
  · intro hq
    let p : PathCoordinatesOver ParameterRing := mapPaths C q
    have hp : mapPaths (evalRingHom z) p = q := by
      simp [p,mapPaths,Function.comp_def]
    -- A linear section is needed to correct the lift without changing its evaluation.
    let w := pathFrame X p
    let c : ParameterRing := C (1/2)
    let r : PathCoordinatesOver ParameterRing :=
      (w.1,![w.2.1 0,w.2.1 1,w.2.2.1,w.2.2.2.1],![-c*w.2.2.2.2,c*w.2.2.2.2])
    have hr : pathFrame X r = w := by
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl ?_)))
      · funext i; fin_cases i <;> rfl
      · change (X-1)*(-c*w.2.2.2.2)+(X+1)*(c*w.2.2.2.2) = w.2.2.2.2
        have hc : c+c = 1 := by unfold c; rw [← C_add]; norm_num
        linear_combination w.2.2.2.2*hc
    have hw : mapFrame (evalRingHom z) w = 0 := (natural p).symm.trans (hp ▸ hq)
    simp only [mapFrame,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero] at hw
    refine ⟨p-r,(polynomial_path_kernel _).mpr (by rw [map_sub,hr]; exact sub_self _),?_⟩
    conv => rhs; rw [← hp]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i; simp [mapPaths,r,Function.comp_def,show (w.1 i).eval z = 0 from congrFun hw.1 i]
    · have h0 : eval z (w.2.1 0) = 0 := congrFun hw.2.1 0
      have h1 : eval z (w.2.1 1) = 0 := congrFun hw.2.1 1
      have h2 : eval z w.2.2.1 = 0 := hw.2.2.1
      have h3 : eval z w.2.2.2.1 = 0 := hw.2.2.2.1
      funext i
      change eval z (p.2.1 i-r.2.1 i) = eval z (p.2.1 i)
      rw [eval_sub,sub_eq_self]
      fin_cases i <;> [exact h0; exact h1; exact h2; exact h3]
    · have hl : eval z w.2.2.2.2 = 0 := hw.2.2.2.2
      funext i
      change eval z (p.2.2 i-r.2.2 i) = eval z (p.2.2 i)
      rw [eval_sub,sub_eq_self]
      fin_cases i <;> simp [r,hl]
  · rintro ⟨p,hp,rfl⟩
    rw [natural,(polynomial_path_kernel p).mp hp]
    simp [mapFrame,Function.comp_def]
    exact ⟨rfl,rfl⟩

abbrev numericalKernel (z : ℂ) :=
  LinearMap.ker (actionLinear (sharedWeights (z*(z-1)) (z*(z+1))))

def obstruction (z : ℂ) :
    numericalKernel z →ₗ[ℂ] (frameMap z (1/2) (by norm_num)).ker :=
  ((pathFrame z).comp (numericalKernel z).subtype).codRestrict _ fun q => by
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    exact (path_factor z (1/2) (by norm_num) q.val).trans (LinearMap.mem_ker.mp q.property)

omit h in
theorem obstruction_surjective (z : ℂ) : Function.Surjective (obstruction z) := by
  intro x
  obtain ⟨q,hq⟩ := path_surjective z (1/2) (by norm_num) x.val
  refine ⟨⟨q,?_⟩,Subtype.ext hq⟩
  change action (sharedWeights (z*(z-1)) (z*(z+1))) q = 0
  rw [← path_factor z (1/2) (by norm_num),hq,LinearMap.mem_ker.mp x.property]
  rfl

omit h in
theorem obstruction_zero (z : ℂ) (q : numericalKernel z) :
    q ∈ (obstruction z).ker ↔ ∃ p : PathCoordinatesOver ParameterRing,
      action (sharedWeights sharedMinus sharedPlus) p = 0 ∧ mapPaths (evalRingHom z) p = q.val := by
  rw [LinearMap.mem_ker,← Subtype.val_inj]
  exact lifted_relations z q.val

omit h in
theorem action_defect (z : ℂ) :
    Module.finrank ℂ (numericalKernel z ⧸ (obstruction z).ker) =
      if z = 0 then 3 else if z = 1 ∨ z = -1 then 1 else 0 :=
  ((obstruction z).quotKerEquivOfSurjective (obstruction_surjective z)).finrank_eq.trans (defect z)

/-- Evaluation on the entire ambient matrix module. -/
def evaluate (z : ℂ) : MatrixFour ParameterRing →ₗ[ℂ] MatrixFour ℂ where
  toFun M := (evalRingHom z).mapMatrix M
  map_add' := map_add _
  map_smul' c M := by
    ext i j
    simp [RingHom.mapMatrix_apply, Polynomial.smul_eq_C_mul]

abbrev polynomialImage :=
  (sharedTerminalImage sharedMinus sharedPlus).toSubmodule.restrictScalars ℂ

abbrev targetImage (z : ℂ) :=
  (sharedTerminalImage (sharedMinus.eval z) (sharedPlus.eval z)).toSubmodule

omit h in
theorem evaluate_image (z : ℂ) :
    polynomialImage.map (evaluate z) = targetImage z := by
  ext M
  constructor
  · rintro ⟨N,hN,rfl⟩
    exact (mapSharedImage (evalRingHom z) sharedMinus sharedPlus ⟨N,hN⟩).property
  · intro hM
    obtain ⟨N,hN⟩ := mapSharedImage_surjective (evalRingHom z)
      (fun x => ⟨C x,eval_C⟩) sharedMinus sharedPlus ⟨M,hM⟩
    exact ⟨N.val,N.property,congrArg Subtype.val hN⟩

/-- Reduce the full ambient cokernel modulo matrices vanishing at z.
This includes the seven positions outside the path support. -/
def cokernelEquiv (z : ℂ) :
    (MatrixFour ParameterRing ⧸ (polynomialImage ⊔ (evaluate z).ker)) ≃ₗ[ℂ]
      (MatrixFour ℂ ⧸ targetImage z) := by
  let f := (targetImage z).mkQ.comp (evaluate z)
  have he : f.ker = polynomialImage ⊔ (evaluate z).ker := by
    unfold f
    rw [LinearMap.ker_comp,Submodule.ker_mkQ,← evaluate_image,
      Submodule.comap_map_eq]
  have hs : Function.Surjective (evaluate z) := fun M =>
    ⟨C.mapMatrix M,by ext i j; simp [evaluate,RingHom.mapMatrix_apply]⟩
  rw [← he]
  exact f.quotKerEquivOfSurjective ((targetImage z).mkQ_surjective.comp hs)

end
end Incidence.DiamondRepresentation.Terminal
