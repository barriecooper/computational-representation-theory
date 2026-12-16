module

public import CRT.Algebraic.Deformation.UnivariateJets
import Mathlib.Tactic.LinearCombination

/-! # Joint closure adds tangent directions precisely over the zero high block -/

@[expose] public section

namespace Incidence.ProductWitnessTangent.Univariate
open MvPolynomial MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
noncomputable section
variable {ι : Type}

def Linearized (u v : ι → Polynomials 1) :=
  ∀ i j, entry (v i) 3 * entry (u j) 4 + entry (u i) 3 * entry (v j) 4 =
    entry (v i) 4 * entry (u j) 3 + entry (u i) 4 * entry (v j) 3

def Flat (u : ι → Polynomials 1) := ∀ i, entry (u i) 3 = 0 ∧ entry (u i) 4 = 0

theorem chart (a b x y : ι → ℂ) (base : ∀ i j, a i*b j = b i*a j)
    (lin : ∀ i j, x i*b j + a i*y j = y i*a j + b i*x j) (j : ι) (nz : a j ≠ 0) :
    ∃ s t : ℂ, ∀ i, b i = a i*s ∧ y i = x i*s + a i*t := by
  let s := b j / a j
  have h (i) : b i = a i*s := by
    unfold s
    field_simp
    exact (base i j).symm
  refine ⟨s,(y j - x j*s)/a j,fun i => ⟨h i,?_⟩⟩
  have e := lin i j
  rw [h i,h j] at e
  field_simp
  linear_combination -e

theorem smooth {u v : ι → Polynomials 1} (base : rankOne u) (lin : Linearized u v)
    (nz : ¬ Flat u) : Factors u v := by
  by_cases h : ∃ i, entry (u i) 3 ≠ 0
  · obtain ⟨j,hj⟩ := h
    obtain ⟨s,t,h⟩ := chart (fun i => entry (u i) 3) (fun i => entry (u i) 4)
      (fun i => entry (v i) 3) (fun i => entry (v i) 4) base lin j hj
    exact ⟨1,s,0,t,(fun i => entry (u i) 3),(fun i => entry (v i) 3),
      fun i => ⟨by simp,(h i).1,by simp,(h i).2⟩⟩
  push Not at h
  obtain ⟨j,hj⟩ : ∃ i, entry (u i) 4 ≠ 0 := by
    by_contra! e
    exact nz (fun i => ⟨h i,e i⟩)
  obtain ⟨s,t,k⟩ := chart (fun i => entry (u i) 4) (fun i => entry (u i) 3)
    (fun i => entry (v i) 4) (fun i => entry (v i) 3) (fun i j => (base i j).symm)
    (fun i j => (lin i j).symm) j hj
  exact ⟨s,1,t,0,(fun i => entry (u i) 4),(fun i => entry (v i) 4),
    fun i => ⟨(k i).1,by simp,(k i).2,by simp⟩⟩

theorem flat_actual {u v : ι → Polynomials 1} (hu : ∀ i, (u i).totalDegree ≤ 4)
    (hv : ∀ i, (v i).totalDegree ≤ 4) (zero : Flat u) :
    Actual u v ↔ rankOne v := by
  rw [actual_iff,and_iff_right hu,and_iff_right hv]
  constructor
  · rintro ⟨a,b,x,y,c,d,h⟩ i j
    have vanish (i) : c i*a = 0 ∧ c i*b = 0 :=
      ⟨(h i).1.symm.trans (zero i).1,(h i).2.1.symm.trans (zero i).2⟩
    rw [(h i).2.2.1,(h j).2.2.2,(h i).2.2.2,(h j).2.2.1]
    by_cases e : ∀ i, c i = 0
    · rw [e i,e j]; ring
    push Not at e
    obtain ⟨l,hl⟩ := e
    rw [(mul_eq_zero.mp (vanish l).1).resolve_left hl,
      (mul_eq_zero.mp (vanish l).2).resolve_left hl]
    ring
  intro h
  obtain ⟨p,rfl⟩ := compile v hv h
  refine ⟨entry (p.program.registers 0) 3,entry (p.program.registers 0) 4,0,0,0,
    fun i => p.readout i newest,fun i => ?_⟩
  simp only [Pi.zero_apply,zero_mul,add_zero]
  exact ⟨(zero i).1,(zero i).2,high_slot p.program _ _ (by decide),high_slot p.program _ _ (by decide)⟩

abbrev Observation (ι : Type) := (ι → ℕ → ℂ) × (ι → ℕ → ℂ)

def joint (ι : Type) : Set (Observation ι) :=
  {z | ∃ p : TupleProgram 1 2 ι, ∃ d,
    z = (coefficients p.output,coefficients (J p d))}

theorem actual_mem {u v : ι → Polynomials 1} (h : Actual u v) :
    (coefficients u,coefficients v) ∈ joint ι := by
  obtain ⟨p,rfl,d,rfl⟩ := h
  exact ⟨p,d,rfl⟩

/-- A vanishing cubic column absorbs an arbitrary quartic velocity via
an inverse-scale slot. The velocity itself is fixed along the family. -/
theorem flat_border {u v : ι → Polynomials 1} (hu : ∀ i, (u i).totalDegree ≤ 4)
    (hv : ∀ i, (v i).totalDegree ≤ 4) (zero : Flat u) :
    (coefficients u,coefficients v) ∈ closure (joint ι) := by
  let w := fun (s : ℂ) i => u i + (s * entry (v i) 4) • X 0 ^ 3
  let f := fun s => (coefficients (w s),coefficients v)
  have hc : Continuous f := by
    apply Continuous.prodMk _ continuous_const
    apply continuous_pi
    intro i
    apply continuous_pi
    intro k
    simp [w,coefficients,entry]
    fun_prop
  have e : f 0 = (coefficients u,coefficients v) := by simp [f,w]
  rw [← e]
  apply closure_mono (s := f '' ({0}ᶜ : Set ℂ)) _
    (hc.continuousWithinAt.mem_closure_image (dense_compl_singleton 0 0))
  rintro _ ⟨s,hs,rfl⟩
  have ne : s ≠ 0 := hs
  apply actual_mem
  rw [actual_iff]
  refine ⟨?_,hv,1,0,0,s⁻¹,(fun i => s * entry (v i) 4),(fun i => entry (v i) 3),?_⟩
  · intro i
    exact (totalDegree_add ..).trans (max_le (hu i)
      ((totalDegree_smul_le ..).trans (by simp [totalDegree_X_pow])))
  intro i
  obtain ⟨l,r⟩ := zero i
  have diff : Finsupp.single (0 : Fin 1) 3 ≠ Finsupp.single 0 4 :=
    mt (Finsupp.single_injective 0).eq_iff.mp (by decide)
  simp [w,entry,coeff_X_pow,diff] at l r ⊢
  rw [l,r]
  simp [ne,mul_comm s]

theorem joint_iff (u v : ι → Polynomials 1) :
    (coefficients u,coefficients v) ∈ closure (joint ι) ↔
      (∀ i, (u i).totalDegree ≤ 4) ∧ (∀ i, (v i).totalDegree ≤ 4) ∧
        rankOne u ∧ Linearized u v := by
  constructor
  · intro h
    have proj : coefficients u ∈ closure (locus ι) := by
      apply closure_mono _ (continuous_fst.continuousWithinAt.mem_closure_image h)
      rintro _ ⟨_,⟨p,d,rfl⟩,rfl⟩
      exact ⟨p,rfl⟩
    obtain ⟨hu,base⟩ := (border_iff u).mp proj
    refine ⟨hu,?_,base,?_⟩
    · intro i
      unfold totalDegree
      apply Finset.sup_le
      intro m hm
      have eq : m = Finsupp.single 0 (m 0) := by
        apply DFunLike.ext; intro j
        rw [Subsingleton.elim j 0,Finsupp.single_eq_same]
      generalize hk : m 0 = k at eq
      subst m
      by_contra! lt
      simp at lt
      have cut : IsClosed {z : Observation ι | z.2 i k = 0} := isClosed_eq (by fun_prop) continuous_const
      have sub : joint ι ⊆ {z : Observation ι | z.2 i k = 0} := by
        rintro z ⟨p,d,rfl⟩
        exact high_power (n := 2) (0 : Fin 1) k lt _ (J_degree_le p d i)
      exact mem_support_iff.mp hm (closure_minimal sub cut h)
    intro i j
    have closed : IsClosed {z : Observation ι |
        z.2 i 3 * z.1 j 4 + z.1 i 3 * z.2 j 4 =
          z.2 i 4 * z.1 j 3 + z.1 i 4 * z.2 j 3} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    refine closure_minimal ?_ closed h
    rintro z ⟨p,d,rfl⟩
    exact tangent_minor _ _ (high_power (n := 1) (0 : Fin 1) 3 (by decide))
      (high_power 0 4 (by decide)) p d i j
  rintro ⟨hu,hv,base,lin⟩
  by_cases e : Flat u
  · exact flat_border hu hv e
  exact subset_closure (actual_mem ((actual_iff _ _).mpr ⟨hu,hv,smooth base lin e⟩))

theorem exact_vs_border (u v : ι → Polynomials 1) :
    Actual u v ↔ (coefficients u,coefficients v) ∈ closure (joint ι) ∧
      (Flat u → rankOne v) := by
  constructor
  · intro h
    obtain ⟨hu,hv,_⟩ := (actual_iff _ _).mp h
    exact ⟨subset_closure (actual_mem h),fun z => (flat_actual hu hv z).mp h⟩
  rintro ⟨h,k⟩
  obtain ⟨hu,hv,base,lin⟩ := (joint_iff _ _).mp h
  by_cases e : Flat u
  · exact (flat_actual hu hv e).mpr (k e)
  exact (actual_iff _ _).mpr ⟨hu,hv,smooth base lin e⟩

namespace Escape

def point : Fin 2 → Polynomials 1 := ![X 0 ^ 2,X 0]
def velocity : Fin 2 → Polynomials 1 := ![X 0 ^ 3,X 0 ^ 4]

theorem gap :
    (coefficients point,coefficients velocity) ∈ closure (joint (Fin 2)) ∧
    ¬ Actual point velocity := by
  have single (i j : ℕ) : Finsupp.single (0 : Fin 1) i = Finsupp.single 0 j ↔ i = j :=
    (Finsupp.single_injective 0).eq_iff
  have z : Flat point := by
    intro i
    have e : (point i).totalDegree ≤ 2^1 := by fin_cases i <;> simp [point,totalDegree_X_pow]
    exact ⟨high_power 0 3 (by decide) _ e,high_power 0 4 (by decide) _ e⟩
  refine ⟨flat_border (by intro i; fin_cases i <;> simp [point,totalDegree_X_pow])
    (by intro i; fin_cases i <;> simp [velocity,totalDegree_X_pow]) z,?_⟩
  intro h
  have e := ((exact_vs_border _ _).mp h).2 z 0 1
  simp [entry,velocity,coeff_X_pow,single] at e

theorem coefficients_inj : Function.Injective (coefficients (ι := ι)) := by
  intro u v h
  funext i
  apply MvPolynomial.ext
  intro m
  have eq : m = Finsupp.single 0 (m 0) := by
    apply DFunLike.ext; intro j
    rw [Subsingleton.elim j 0,Finsupp.single_eq_same]
  rw [eq]
  exact congrFun (congrFun h i) _

theorem not_closed : ¬ IsClosed (joint (Fin 2)) := by
  intro h
  obtain ⟨p,d,e⟩ := h.closure_subset gap.1
  obtain ⟨a,b⟩ := Prod.mk.inj e
  exact gap.2 ⟨p,(coefficients_inj a).symm,d,(coefficients_inj b).symm⟩

def witness : TupleProgram 1 3 (Fin 2) :=
  ⟨FourthPower.three.program,![registerForm 2,inputForm 3 0]⟩

theorem realizes : witness.output = point ∧ velocity ∈ (J witness).range := by
  constructor
  · funext i
    fin_cases i <;> simp [witness,FourthPower.three,FourthPower.two,point,
      TupleProgram.output,Program.output,Program.registers,
      show ∀ (a : Polynomials 1) (v : Fin 2 → Polynomials 1),
        Fin.cons (α := fun _ => Polynomials 1) a v (2 : Fin 3) = v 1 from fun _ _ => rfl]; ring
  apply readout_mem
  intro i
  apply (witness.program.mem_span_iff _).mpr
  refine ⟨registerForm (i.castLE (by decide)),?_⟩
  fin_cases i <;> simp [witness,FourthPower.three,FourthPower.two,velocity,
    Program.output,Program.registers] <;> ring

theorem lower {t : ℕ} (h : (coefficients point,coefficients velocity) ∈
    closure (FourthPower.jets t)) : 2 ≤ t := by
  by_contra! lt
  have bound : 2^t < 4 := by
    obtain rfl|rfl : t = 0 ∨ t = 1 := by omega
    all_goals decide
  have closed : IsClosed {z : Observation (Fin 2) | z.2 1 4 = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have sub : FourthPower.jets t ⊆ {z : Observation (Fin 2) | z.2 1 4 = 0} := by
    rintro z ⟨p,d,rfl⟩
    exact high_power (0 : Fin 1) 4 bound _ (J_degree_le p d 1)
  have e : entry (velocity 1) 4 = 0 := closure_minimal sub closed h
  simp [velocity,entry,coeff_X_pow] at e

theorem minima :
    IsLeast {t | (coefficients point,coefficients velocity) ∈ closure (FourthPower.jets t)} 2 ∧
    IsLeast {t | ∃ p : TupleProgram 1 t (Fin 2), p.output = point ∧ velocity ∈ (J p).range} 3 := by
  refine ⟨⟨gap.1,fun _ h => lower h⟩,⟨witness,realizes⟩,?_⟩
  rintro t ⟨p,h,d,e⟩
  have l : 2 ≤ t := lower (subset_closure
    (show (coefficients point,coefficients velocity) ∈ FourthPower.jets t from
      ⟨p,d,by rw [h,e]; rfl⟩))
  by_contra! lt
  have eq : t = 2 := by omega
  subst t
  exact gap.2 ⟨p,h,d,e⟩

end Escape
end
end Incidence.ProductWitnessTangent.Univariate
