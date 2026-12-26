module

public import CRT.Algebraic.Deformation.Lifting.ContractionFlags

/-!
Repeated diagonal weights in a square compression give a common determinant root and cofactor
divisor. Projective coordinates for the quotient and its denominator keep divisibility closed
at a nonzero root polynomial.
-/

@[expose] public section

namespace Incidence.BilinearTensor

open ProductWitnessTangent ProjectiveProductPrograms MvPolynomial Matrix
noncomputable section

/-- Two copies of the product index set. -/
abbrev Double (t : ℕ) := Fin t ⊕ Fin t

def compressed (P : Matrix (Double t) (Fin m) ℂ) (Q : Matrix (Fin n) (Double t) ℂ)
    (T : Tensor m n k) (a : Fin k → ℂ) := P * mixedContraction T a * Q

/-- Repeat each product weight on its two rank-one contributions. -/
def repeated (z : Fin t → ℂ) : Double t → ℂ := Sum.elim z z

theorem paired_compression (P : Matrix (Double t) (Fin m) ℂ) (Q : Matrix (Fin n) (Double t) ℂ)
    (p : TupleProgram (m+n) t (Fin k)) :
    ∃ (L R : Matrix (Double t) (Double t) ℂ) (w : Fin t → Fin k → ℂ),
      ∀ a, compressed P Q (tensorOfOutput p) a =
        L * diagonal (repeated (fun j => ∑ i, a i * w j i)) * R := by
  obtain ⟨c,u,v,h⟩ := (actual_mixed_iff_paired _).mp ⟨p,rfl⟩
  let A : Matrix (Fin m) (Double t) ℂ := fun x =>
    Sum.elim (fun j => u j (Fin.castAdd n x)) (fun j => v j (Fin.castAdd n x))
  let B : Matrix (Double t) (Fin n) ℂ :=
    Sum.elim (fun j y => v j (Fin.natAdd m y)) (fun j y => u j (Fin.natAdd m y))
  refine ⟨P*A,B*Q,fun j i => c i j,fun a => ?_⟩
  unfold compressed
  rw [Matrix.mul_assoc P A,← Matrix.mul_assoc _ B Q,Matrix.mul_assoc P _ B]
  apply congrArg (fun Z : Matrix (Fin m) (Fin n) ℂ => P * Z * Q)
  ext x y
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  simp only [mixedContraction,h,Finset.mul_sum,
    Fintype.sum_sum_type,A,B,repeated,Sum.elim_inl,Sum.elim_inr,Finset.sum_mul]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  ring


abbrev Forms (k d : ℕ) := homogeneousSubmodule (Fin k) ℂ d

local instance finiteForms : Module.Finite ℂ (Forms k d) :=
  Module.Finite.of_fg (homogeneousSubmodule_fg _ _ _)

def linForm (w : Fin k → ℂ) : Forms k 1 := by
  refine ⟨∑ i, C (w i) * X i, IsHomogeneous.sum _ _ _ fun i _ => ?_⟩
  exact (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)

theorem eval_linForm (w a : Fin k → ℂ) :
    eval a (linForm w).val = ∑ i, a i*w i := by simp [linForm,mul_comm]

def splitForm (w : Fin t → Fin k → ℂ) : Forms k t := by
  refine ⟨∏ j, (linForm (w j)).val,?_⟩
  simpa using IsHomogeneous.prod Finset.univ (fun j => (linForm (w j)).val)
    (fun _ => 1) (fun j _ => (linForm (w j)).property)

def omitForm (w : Fin t → Fin k → ℂ) (i : Fin t) : Forms k (t-1) := by
  refine ⟨∏ j ∈ Finset.univ.erase i, (linForm (w j)).val,?_⟩
  simpa using IsHomogeneous.prod (Finset.univ.erase i) (fun j => (linForm (w j)).val)
    (fun _ => 1) (fun j _ => (linForm (w j)).property)

theorem repeated_cofactor (w : Fin t → Fin k → ℂ) (a : Fin k → ℂ) (i : Double t) :
    (∏ j ∈ Finset.univ.erase i, repeated (fun b => ∑ l, a l * w b l) j) =
    eval a (splitForm w).val * eval a (omitForm w (Sum.elim id id i)).val := by
  have he {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (f : ι → ℂ) :
      (∏ j ∈ Finset.univ.erase i, f j) = ∏ j, if j = i then 1 else f j := by
    rw [← Finset.prod_erase Finset.univ (a := i) (f := fun j => if j = i then 1 else f j)
      (by simp)]
    exact Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
  rw [he,Fintype.prod_sum_type]
  cases i <;> simp [splitForm,omitForm,eval_linForm,repeated,he,mul_comm]

theorem paired_minors (P : Matrix (Double t) (Fin m) ℂ) (Q : Matrix (Fin n) (Double t) ℂ)
    (p : TupleProgram (m+n) t (Fin k)) :
    ∃ (w : Fin t → Fin k → ℂ) (c : ℂ),
      (∀ a, (compressed P Q (tensorOfOutput p) a).det = c*(eval a (splitForm w).val)^2) ∧
      ∀ i j, ∃ q : Forms k (t-1), ∀ a, (compressed P Q (tensorOfOutput p) a).adjugate i j =
        eval a (splitForm w).val * eval a q.val := by
  obtain ⟨L,R,w,h⟩ := paired_compression P Q p
  refine ⟨w,L.det*R.det,fun a => ?_,fun i j => ?_⟩
  · rw [h,det_mul,det_mul,det_diagonal,Fintype.prod_sum_type]
    simp only [repeated,Sum.elim_inl,Sum.elim_inr,splitForm,map_prod,eval_linForm]
    ring
  · refine ⟨∑ b : Double t, (R.adjugate i b * L.adjugate b j) •
      omitForm w (Sum.elim id id b),fun a => ?_⟩
    rw [h,adjugate_mul_distrib,adjugate_mul_distrib,adjugate_diagonal,
      ← Matrix.mul_assoc,Matrix.mul_apply]
    simp only [mul_diagonal,repeated_cofactor,Submodule.coe_sum,Submodule.coe_smul_of_tower,
      smul_eq_C_mul,map_sum,map_mul,eval_C,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring

section Direction
variable (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

abbrev UnitFrame := Metric.sphere (0 : Fin (Module.finrank ℂ V) → ℂ) 1

def decode (u : UnitFrame V) : V := (Module.finBasis ℂ V).equivFun.symm u.val

theorem decode_ne (u : UnitFrame V) : decode V u ≠ 0 := by
  have hu := u.property
  simp only [Metric.mem_sphere,dist_zero_right] at hu
  intro h
  have hz : u.val = 0 := (Module.finBasis ℂ V).equivFun.symm.injective (h.trans (map_zero _).symm)
  rw [hz,norm_zero] at hu
  exact zero_ne_one hu

theorem represent {v : V} (hv : v ≠ 0) :
    ∃ (u : UnitFrame V) (z : ℂ), z ≠ 0 ∧ decode V u = z • v := by
  let e := (Module.finBasis ℂ V).equivFun
  have hp : 0 < ‖e v‖ := norm_pos_iff.mpr (by simpa using hv)
  let z := (‖e v‖ : ℂ)⁻¹
  refine ⟨⟨e (z • v),?_⟩,z,inv_ne_zero (by exact_mod_cast hp.ne'),e.symm_apply_apply _⟩
  simp [norm_smul,z,inv_mul_cancel₀ hp.ne']

theorem continuous_decode (l : V →ₗ[ℂ] ℂ) : Continuous (fun u => l (decode V u)) :=
  (l.comp (Module.finBasis ℂ V).equivFun.symm.toLinearMap).continuous_of_finiteDimensional.comp
    continuous_subtype_val
end Direction

def sample (a : Fin k → ℂ) : Forms k d →ₗ[ℂ] ℂ where
  toFun h := eval a h.val
  map_add' _ _ := by simp
  map_smul' _ _ := by simp [smul_eq_C_mul]

theorem project_closed {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {R : X → Y → Prop} (h : IsClosed {p : X × Y | R p.1 p.2}) :
    IsClosed {x | ∃ y, R x y} := by
  convert isClosedMap_fst_of_compactSpace _ h using 1
  ext x
  exact ⟨fun ⟨y,hy⟩ => ⟨(x,y),hy,rfl⟩,fun ⟨⟨_,y⟩,hy,rfl⟩ => ⟨y,hy⟩⟩


private theorem all_closed {X I : Type} [TopologicalSpace X] {R : X → I → Prop}
    (h : ∀ i, IsClosed {x | R x i}) : IsClosed {x | ∀ i, R x i} := by
  simpa only [Set.ofPred_forall] using isClosed_iInter (fun i => h i)

theorem continuous_compressed (P : Matrix (Double t) (Fin m) ℂ) (Q : Matrix (Fin n) (Double t) ℂ)
    (a : Fin k → ℂ) : Continuous (fun T => compressed P Q T a) :=
  (continuous_const.matrix_mul (continuous_mixedContraction.comp
    (continuous_id.prodMk (continuous_const (y := a))))).matrix_mul continuous_const

abbrev CofactorData (k t : ℕ) := ℂ × Forms k (t-1)

/-- Compactify each linear factor individually. The product never
vanishes identically, even if some directions coincide. -/
def rootForm (u : Fin t → UnitFrame (Forms k 1)) : Forms k t := by
  refine ⟨∏ i, (decode _ (u i)).val,?_⟩
  simpa using IsHomogeneous.prod Finset.univ (fun i => (decode _ (u i)).val)
    (fun _ => 1) (fun i _ => (decode _ (u i)).property)

theorem root_ne (u : Fin t → UnitFrame (Forms k 1)) : (rootForm u).val ≠ 0 :=
  by
    change (∏ i, (decode _ (u i)).val) ≠ 0
    exact Finset.prod_ne_zero_iff.mpr fun i _ h => decode_ne _ (u i) (Subtype.ext h)

theorem represent_root (w : Fin t → Fin k → ℂ) (h : splitForm w ≠ 0) :
    ∃ (u : Fin t → UnitFrame (Forms k 1)) (z : ℂ), z ≠ 0 ∧ rootForm u = z • splitForm w := by
  have hn (i) : linForm (w i) ≠ 0 := by
    intro hi
    apply h
    apply Subtype.ext
    exact Finset.prod_eq_zero (Finset.mem_univ i) (congrArg Subtype.val hi)
  choose u c hc he using fun i => represent _ (hn i)
  refine ⟨u,∏ i, c i,Finset.prod_ne_zero_iff.mpr fun i _ => hc i,Subtype.ext ?_⟩
  simp [rootForm,he,splitForm,smul_eq_C_mul,Finset.prod_mul_distrib]

theorem continuous_root (a : Fin k → ℂ) :
    Continuous (fun u : Fin t → UnitFrame (Forms k 1) => sample a (rootForm u)) := by
  simp only [rootForm,sample,LinearMap.coe_mk,AddHom.coe_mk,map_prod]
  exact continuous_finsetProd _ fun i _ =>
    (continuous_decode _ (sample a)).comp (continuous_apply i)

def FactorTest (P : Matrix (Double t) (Fin m) ℂ) (Q : Matrix (Fin n) (Double t) ℂ)
    (T : Tensor m n k) :=
  ∃ u : Fin t → UnitFrame (Forms k 1),
    (∀ a b, (compressed P Q T a).det * (sample b (rootForm u))^2 =
      (compressed P Q T b).det * (sample a (rootForm u))^2) ∧
    ∀ i j, ∃ v : UnitFrame (CofactorData k t), ∀ a,
      (compressed P Q T a).adjugate i j * (decode _ v).1 =
        sample a (rootForm u) * sample a (decode _ v).2

theorem closed_factorTest (P : Matrix (Double t) (Fin m) ℂ) (Q : Matrix (Fin n) (Double t) ℂ) :
    IsClosed {T : Tensor m n k | FactorTest P Q T} := by
  unfold FactorTest
  apply project_closed
  rw [Set.ofPred_and]
  apply IsClosed.inter
  · apply all_closed
    intro a
    apply all_closed
    intro b
    exact isClosed_eq (((continuous_compressed P Q a).comp continuous_fst).matrix_det.mul
      (((continuous_root (t := t) b).comp continuous_snd).pow 2))
      (((continuous_compressed P Q b).comp continuous_fst).matrix_det.mul
      (((continuous_root (t := t) a).comp continuous_snd).pow 2))
  · apply all_closed
    intro i
    apply all_closed
    intro j
    apply project_closed
    apply all_closed
    intro a
    exact isClosed_eq (((((continuous_compressed P Q a).comp
      (continuous_fst.comp continuous_fst)).matrix_adjugate).matrix_elem i j).mul
      ((continuous_decode (CofactorData k t) (LinearMap.fst ℂ ℂ (Forms k (t-1)))).comp continuous_snd))
      (((continuous_root (t := t) a).comp (continuous_snd.comp continuous_fst)).mul
      ((continuous_decode (CofactorData k t) ((sample (d := t-1) a).comp (LinearMap.snd ℂ ℂ (Forms k (t-1))))).comp continuous_snd))

theorem border_factorTest (P : Matrix (Double t) (Fin m) ℂ) (Q : Matrix (Fin n) (Double t) ℂ)
    (T : Tensor m n k) (ht : T ∈ closure (Set.range (@tensorOfOutput m n t k)))
    (b : Fin k → ℂ) (hb : (compressed P Q T b).det ≠ 0) : FactorTest P Q T := by
  have hc := (isClosed_eq (continuous_compressed P Q b).matrix_det
    (continuous_const (y := 0))).union (closed_factorTest (k := k) P Q)
  suffices (compressed P Q T b).det = 0 ∨ FactorTest P Q T from this.resolve_left hb
  refine closure_minimal ?_ hc ht
  rintro _ ⟨p,rfl⟩
  obtain ⟨w,c,hd,ha⟩ := paired_minors P Q p
  by_cases hz : splitForm w = 0
  · left
    simp [hd,hz]
  right
  obtain ⟨u,z,hz',hu⟩ := represent_root w hz
  refine ⟨u,fun a b => ?_,fun i j => ?_⟩
  · rw [hu,hd,hd,map_smul,map_smul]
    simp only [sample,LinearMap.coe_mk,AddHom.coe_mk,smul_eq_mul]
    ring
  · obtain ⟨q,hq⟩ := ha i j
    obtain ⟨v,r,_,hv⟩ := represent (CofactorData k t)
      (show (z,q) ≠ 0 from fun he => hz' (congrArg Prod.fst he))
    refine ⟨v,fun a => ?_⟩
    rw [hu,hv,hq]
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,sample,LinearMap.coe_mk,
      AddHom.coe_mk,smul_eq_mul]
    ring

theorem border_shared_factor (P : Matrix (Double t) (Fin m) ℂ) (Q : Matrix (Fin n) (Double t) ℂ)
    (T : Tensor m n k) (ht : T ∈ closure (Set.range (@tensorOfOutput m n t k)))
    (b : Fin k → ℂ) (hb : (compressed P Q T b).det ≠ 0) :
    ∃ (h : Forms k t) (c : ℂ), h ≠ 0 ∧ (∃ l : Fin t → Forms k 1, h.val = ∏ i, (l i).val) ∧ c ≠ 0 ∧
      (∀ a, (compressed P Q T a).det = c*(eval a h.val)^2) ∧
      ∀ i j, ∃ q : Forms k (t-1), ∀ a, (compressed P Q T a).adjugate i j =
        eval a h.val * eval a q.val := by
  obtain ⟨u,hd,ha⟩ := border_factorTest P Q T ht b hb
  let h := rootForm u
  have hn : h.val ≠ 0 := root_ne u
  have he : eval b h.val ≠ 0 := by
    intro hz
    apply hn
    apply MvPolynomial.funext
    intro a
    have hh := hd a b
    change _ * (eval b h.val)^2 = _ * (eval a h.val)^2 at hh
    rw [map_zero]
    apply eq_zero_of_pow_eq_zero (n := 2)
    exact (mul_eq_zero.mp (hh.symm.trans (by rw [hz,zero_pow (by decide : 2 ≠ 0),mul_zero]))).resolve_left hb
  refine ⟨h,_,(fun e => hn (congrArg Subtype.val e)),⟨fun i => decode _ (u i),rfl⟩,div_ne_zero hb (pow_ne_zero 2 he),fun a => ?_,fun i j => ?_⟩
  · rw [div_mul_eq_mul_div,eq_div_iff (pow_ne_zero 2 he)]
    exact hd a b
  obtain ⟨v,hv⟩ := ha i j
  let x := decode _ v
  have hx : x.1 ≠ 0 := by
    intro hz
    apply decode_ne _ v
    refine Prod.ext hz (Subtype.ext ?_)
    change x.2.val = 0
    apply (mul_eq_zero.mp (show h.val * x.2.val = 0 from ?_)).resolve_left hn
    apply MvPolynomial.funext
    intro a
    rw [map_mul,map_zero]
    exact (hv a).symm.trans (by rw [show (decode _ v).1 = 0 from hz,mul_zero])
  refine ⟨x.1⁻¹ • x.2,fun a => ?_⟩
  rw [Submodule.coe_smul_of_tower,smul_eq_C_mul,map_mul,eval_C,mul_left_comm,
    ← show _ = eval a h.val * eval a x.2.val from hv a]
  change _ = x.1⁻¹ * (_ * x.1)
  field_simp

def pencil (P : Matrix (Double t) (Fin m) ℂ) (Q : Matrix (Fin n) (Double t) ℂ)
    (T : Tensor m n k) : Matrix (Double t) (Double t) (MvPolynomial (Fin k) ℂ) :=
  (P.map C) * (Matrix.of fun i j => (linForm (fun a => T a i j)).val) * (Q.map C)

theorem eval_pencil (P : Matrix (Double t) (Fin m) ℂ) (Q : Matrix (Fin n) (Double t) ℂ)
    (T : Tensor m n k) (a : Fin k → ℂ) :
    (eval a).mapMatrix (pencil P Q T) = compressed P Q T a := by
  ext i j
  simp [RingHom.mapMatrix_apply,pencil,compressed,Matrix.mul_apply,eval_linForm,mixedContraction]

theorem border_determinantal_ideal (P : Matrix (Double t) (Fin m) ℂ)
    (Q : Matrix (Fin n) (Double t) ℂ) (T : Tensor m n k)
    (ht : T ∈ closure (Set.range (@tensorOfOutput m n t k)))
    (b : Fin k → ℂ) (hb : (compressed P Q T b).det ≠ 0) :
    ∃ (l : Fin t → Forms k 1) (c : ℂ), c ≠ 0 ∧
      let h := ∏ i, (l i).val
      h ≠ 0 ∧ (pencil P Q T).det = C c*h^2 ∧
      ∀ i j, h ∣ (pencil P Q T).adjugate i j := by
  obtain ⟨h,c,hn,⟨l,hl⟩,hc,hd,ha⟩ := border_shared_factor P Q T ht b hb
  refine ⟨l,c,hc,?_⟩
  dsimp only
  rw [← hl]
  refine ⟨fun e => hn (Subtype.ext e),MvPolynomial.funext fun a => ?_,fun i j => ?_⟩
  · rw [RingHom.map_det,eval_pencil,hd,map_mul,eval_C,map_pow]
  · obtain ⟨q,hq⟩ := ha i j
    refine ⟨q.val,MvPolynomial.funext fun a => ?_⟩
    rw [map_mul,← hq,← eval_pencil,← RingHom.map_adjugate]
    rfl

/-- Choosing a different square root cannot repair failed divisibility. -/
theorem root_unique {h g : MvPolynomial (Fin k) ℂ} {c d : ℂ}
    (he : C c*h^2 = C d*g^2) (b : Fin k → ℂ) (hb : c*(eval b h)^2 ≠ 0) :
    ∃ z : ℂ, z ≠ 0 ∧ g = C z*h := by
  have hh := congrArg (eval b) he
  simp only [map_mul,map_pow,eval_C] at hh
  have hx : eval b h ≠ 0 := fun e => hb (by simp [e])
  have hy : eval b g ≠ 0 := fun e => hb (by rw [hh,e]; ring)
  have hd := (mul_ne_zero_iff.mp (hh ▸ hb : d*(eval b g)^2 ≠ 0)).1
  let z := eval b g / eval b h
  have hz : z ≠ 0 := div_ne_zero hy hx
  have hz' : d*z^2 = c := by
    unfold z
    field_simp
    linear_combination -hh
  have hs : g^2 = (C z*h)^2 := by
    apply mul_left_cancel₀ (show (C d : MvPolynomial (Fin k) ℂ) ≠ 0 by simpa)
    rw [← he,mul_pow,← mul_assoc,← map_pow,← map_mul,hz']
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h1|h1
  · exact ⟨z,hz,h1⟩
  · exact ⟨-z,neg_ne_zero.mpr hz,by rw [map_neg,neg_mul,h1]⟩

end
end Incidence.BilinearTensor
