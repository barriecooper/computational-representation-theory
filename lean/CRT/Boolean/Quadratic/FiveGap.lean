module

public import CRT.Boolean.Quadratic.RowGap
public import CRT.Boolean.Quadratic.Separation

/-!
# A full Plücker gap on five inputs

The plane of two quadratic polar tables has a bad extension by 01.
All five equations are used. Compare the whole and separate kernels
with the actual wedge span, then change the outside gate for the cost.
-/

@[expose] public section
namespace Incidence.BooleanQuadratic.FiveGap

open Module Submodule RowGap QuadraticTests

/-- Five independent Boolean inputs. -/
abbrev Input := Fin 5 → F

/-- Ambient binary tables, without imposing alternation on the type. -/
abbrev Table := Input → Input → F

/-- Free input wire. -/
def X (i : Fin 5) : Dual F Input := LinearMap.proj i

/-- The two readouts, with polar coordinates 04+13+23 and 02+04+34. -/
def outputs : Bool → Input → F
  | false => fun t => t 0*t 4 + t 1*t 3 + t 2*t 3
  | true => fun t => t 0*t 2 + t 0*t 4 + t 3*t 4

/-- First polar table. -/
def u : Table := pol (outputs false)

/-- Second polar table. -/
def v : Table := pol (outputs true)

/-- Target plane. -/
def T := required outputs

/-- The outside wedge 01 used in the negative control. -/
def s := wedge (X 0) (X 1)

/-- The five increasing quadruples in lexicographic order. -/
def indices : Fin 5 → Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  ![(0,1,2,3),(0,1,2,4),(0,1,3,4),(0,2,3,4),(1,2,3,4)]

/-- Every four-subset occurs, with its unique increasing ordering. -/
theorem complete : ∀ i j k l : Fin 5, i < j → j < k → k < l →
    ∃ n, indices n = (i,j,k,l) := by decide +kernel

/-- Evaluate at two coordinate vectors. -/
def entry (t : Table) (i j : Fin 5) := t (Pi.single i 1) (Pi.single j 1)

/-- All four-index Pfaffians, with plus signs over the binary field. -/
def pf (t : Table) (n : Fin 5) : F :=
  let (i,j,k,l) := indices n
  entry t i j * entry t k l + entry t i k * entry t j l + entry t i l * entry t j k

private theorem binary (i : F) : i = 0 ∨ i = 1 := by decide +revert

/-- The full system as a quadratic map on tables. -/
def Q : QuadraticMap F Table (Fin 5 → F) :=
  QuadraticMap.ofPolar pf (by
    intro c t
    rcases binary c with rfl | rfl
    · funext n
      simp [pf,entry]
    · simp) (by
    intro t j m
    funext n
    simp only [QuadraticMap.polar, Pi.sub_apply, Pi.add_apply, pf, entry]
    grind only) (by
    intro c t j
    rcases binary c with rfl | rfl
    · funext n
      simp [QuadraticMap.polar,pf,entry]
    · simp)

/-- Necessary equations for arbitrary operands, including zero wedges. -/
theorem vanishes (l m : Dual F Input) : Q (wedge l m) = 0 := by
  funext n
  change pf _ n = 0
  simp only [pf,entry,wedge]
  grind only

/-- The seven nontrivial combinations in the order u, v, u+v, s,
then the three translates. All five Pfaffian coordinates are retained. -/
theorem values :
    Q u = ![0,0,1,1,0] ∧ Q v = ![0,0,0,1,0] ∧ Q (u+v) = ![1,0,0,1,0] ∧
    Q s = 0 ∧ Q (u+s) = ![1,0,1,1,0] ∧ Q (v+s) = ![0,0,1,1,0] ∧
    Q (u+v+s) = ![0,0,1,1,0] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> funext n <;> fin_cases n <;> rfl

private theorem hu : u ∈ T := subset_span (Set.mem_range_self (f := fun i => pol (outputs i)) false)
private theorem hv : v ∈ T := subset_span (Set.mem_range_self (f := fun i => pol (outputs i)) true)

private theorem plane : T = span F {u} ⊔ span F {v} := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    cases i
    · exact mem_sup_left (subset_span (Set.mem_singleton _))
    · exact mem_sup_right (subset_span (Set.mem_singleton _))
  · exact sup_le ((span_singleton_le_iff_mem _ _).mpr hu) ((span_singleton_le_iff_mem _ _).mpr hv)

private theorem line {x y : Table} (h : x ∈ span F {y}) : x = 0 ∨ x = y := by
  obtain ⟨k,rfl⟩ := mem_span_singleton.mp h
  rcases binary k with rfl | rfl <;> simp

private theorem four {t : Table} (h : t ∈ T) : t = 0 ∨ t = u ∨ t = v ∨ t = u+v := by
  rw [plane] at h
  obtain ⟨_,hi,_,hj,rfl⟩ := mem_sup.mp h
  rcases line hi with rfl|rfl <;> rcases line hj with rfl|rfl <;> simp

private theorem unequal {i j : Table} (k l : Fin 5)
    (h : entry i k l ≠ entry j k l) : i ≠ j := by
  rintro rfl
  exact h rfl

private theorem un : u ≠ 0 := unequal 1 3 one_ne_zero
private theorem vn : v ≠ 0 := unequal 0 2 one_ne_zero
private theorem uv : v ≠ u := unequal 0 2 one_ne_zero

/-- The gate 01 cannot be recovered from the two readouts. -/
theorem outside : s ∉ T := by
  intro h
  rcases four h with e|e|e|e <;> exact unequal 0 1 one_ne_zero e

/-- The readouts are independent modulo free affine functions. -/
theorem dimension : finrank F T = 2 := by
  rw [plane, finrank_sup_span_singleton (K := F) (V := Table) (p := span F {u})
    (v := v) (by intro h; exact (line h).elim vn uv), finrank_span_singleton un]

/-- The target discards just the sum of coordinates 0123, 0134 and 0234. -/
theorem discarded : cross Q T = span F {![1,0,1,1,0]} := by
  have h : Q.polarBilin u v = ![1,0,1,1,0] := by funext n; fin_cases n <;> rfl
  rw [← h]
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i,hi,j,hj,rfl⟩
    have diag (x : Table) : Q.polarBilin x x = 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, twice, map_zero,
        sub_sub, twice, sub_zero]
    have sym : Q.polarBilin v u = Q.polarBilin u v := QuadraticMap.polar_comm _ _ _
    rcases four hi with rfl|rfl|rfl|rfl <;> rcases four hj with rfl|rfl|rfl|rfl <;>
      simp [map_add, diag, sym, twice]
  · exact (span_singleton_le_iff_mem _ _).mpr (cross_mem Q T hu hv)

private theorem invisible (t : T) :
    delta Q T t = 0 ↔ Q t = 0 ∨ Q t = ![1,0,1,1,0] := by
  change (cross Q T).mkQ (Q t) = 0 ↔ _
  rw [mkQ_apply, Quotient.mk_eq_zero, discarded]
  constructor
  · rintro h
    obtain ⟨i,e⟩ := mem_span_singleton.mp h
    rcases binary i with rfl|rfl <;> simp_all
  · rintro (h|h)
    · rw [h]; exact zero_mem _
    · rw [h]; exact subset_span (Set.mem_singleton _)

/-- No nonzero target vector escapes the internal equations. -/
theorem internal : (delta Q T).ker = ⊥ := by
  apply eq_bot_iff.mpr
  rintro ⟨t,ht⟩ h
  rw [LinearMap.mem_ker,invisible] at h
  change Q t = 0 ∨ Q t = _ at h
  obtain ⟨i,j,k,_⟩ := values
  rcases four ht with rfl|rfl|rfl|rfl
  · rfl
  · rw [i] at h; exact absurd h (by decide +kernel)
  · rw [j] at h; exact absurd h (by decide +kernel)
  · rw [k] at h; exact absurd h (by decide +kernel)

/-- The target vector represented by the first readout. -/
def U : T := ⟨u,subset_span (Set.mem_range_self (f := fun i => pol (outputs i)) false)⟩

/-- Separate testing leaves exactly the first readout direction. -/
theorem separate_kernel : separate (delta Q T) (mixed Q T s) = span F {U} := by
  change (delta Q T).ker ⊔ (shift Q T s).ker = _
  rw [internal, bot_sup_eq]
  have h : U ∈ (shift Q T s).ker := by
    rw [LinearMap.mem_ker, shift_apply Q T (show Q s = 0 from vanishes _ _), mkQ_apply, Quotient.mk_eq_zero,
      discarded]
    change Q (u+s) ∈ _
    rw [values.2.2.2.2.1]
    exact subset_span (Set.mem_singleton _)
  refine le_antisymm ?_ ((span_singleton_le_iff_mem _ _).mpr h)
  rintro ⟨t,ht⟩ e
  rw [LinearMap.mem_ker, shift_apply Q T (show Q s = 0 from vanishes _ _), mkQ_apply, Quotient.mk_eq_zero,
    discarded] at e
  change Q (t+s) ∈ _ at e
  obtain ⟨_,_,_,_,_,j,k⟩ := values
  have bad : ![0,0,1,1,0] ∉ span F {(![1,0,1,1,0] : Fin 5 → F)} := by
    intro p
    obtain ⟨i,q⟩ := mem_span_singleton.mp p
    exact (by decide +kernel : ¬ ∃ i : F, i • (![1,0,1,1,0] : Fin 5 → F) = ![0,0,1,1,0]) ⟨i,q⟩
  rcases four ht with rfl|rfl|rfl|rfl
  · exact zero_mem _
  · exact subset_span (Set.mem_singleton _)
  · exact (bad (j ▸ e)).elim
  · exact (bad (k ▸ e)).elim

/-- All target values disappear in the larger quotient. -/
theorem whole_kernel : whole (delta Q T) (mixed Q T s) = ⊤ := by
  have inside : T ≤ T ⊔ span F {s} := le_sup_left
  have m : s ∈ T ⊔ span F {s} := mem_sup_right (subset_span (Set.mem_singleton _))
  let J := cross Q (T ⊔ span F {s})
  have i : Q u ∈ J := by
    have e : Q u = Q.polarBilin u v + Q.polarBilin s u := by funext n; fin_cases n <;> rfl
    rw [e]
    exact J.add_mem (cross_mem _ _ (inside hu) (inside hv)) (cross_mem _ _ m (inside hu))
  have j : Q v ∈ J := by
    have e : Q v = Q u + Q.polarBilin s v := by funext n; fin_cases n <;> rfl
    rw [e]
    exact J.add_mem i (cross_mem _ _ m (inside hv))
  apply top_unique
  rintro ⟨t,ht⟩ _
  rw [whole_apply]
  change J.mkQ (Q t) = 0
  rw [mkQ_apply,Quotient.mk_eq_zero]
  rcases four ht with rfl|rfl|rfl|rfl
  · rw [map_zero]; exact J.zero_mem
  · exact i
  · exact j
  · have e : Q (u+v) = Q u + Q v + Q.polarBilin u v := by funext n; fin_cases n <;> rfl
    rw [e]
    exact J.add_mem (J.add_mem i j) (cross_mem _ _ (inside hu) (inside hv))

private theorem no_internal {t : Table} (ht : t ∈ T) (h : Q t = 0) : t = 0 := by
  have e : (⟨t,ht⟩ : T) ∈ (delta Q T).ker := (invisible _).mpr (.inl h)
  rw [internal, mem_bot] at e
  exact congrArg Subtype.val e

/-- Extension by the failed candidate. -/
def E := T ⊔ span F {s}

/-- Only the outside direction survives all five necessary relations. -/
theorem only_zero_or_gate (t : Table) (ht : t ∈ E) (h : Q t = 0) : t = 0 ∨ t = s := by
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_sup.mp ht
  rcases line hj with rfl|rfl
  · rw [add_zero] at h ⊢
    exact .inl (no_internal hi h)
  obtain ⟨_,_,_,_,a,b,c⟩ := values
  rcases four hi with rfl|rfl|rfl|rfl
  · exact .inr (zero_add _)
  · rw [a] at h; exact absurd h (by decide +kernel)
  · rw [b] at h; exact absurd h (by decide +kernel)
  · rw [c] at h; exact absurd h (by decide +kernel)

/-- The actual span uses arbitrary decomposable wedges in the extension. -/
def actual : Space Input :=
  span F {t | t ∈ E ∧ ∃ l m : Dual F Input, t = wedge l m}

/-- Actual generation loses two dimensions, even though separate
testing detects only one of them. -/
theorem actual_span : actual = span F {s} := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨h,l,m,rfl⟩
    rcases only_zero_or_gate _ h (vanishes l m) with e|e
    · rw [e]; exact zero_mem _
    · rw [e]; exact subset_span (Set.mem_singleton _)
  · apply (span_singleton_le_iff_mem _ _).mpr
    exact subset_span ⟨mem_sup_right (subset_span (Set.mem_singleton _)), X 0,X 1,rfl⟩

/-- Full-system decision gap and genuine deficiency. The whole kernel
fills the plane, the separate kernel has rank one and only one of the
three dimensions in the extension is generated by wedges. -/
theorem full_gap :
    whole (delta Q T) (mixed Q T s) = ⊤ ∧
    finrank F (separate (delta Q T) (mixed Q T s)) = 1 ∧
    finrank F E = 3 ∧ finrank F actual = 1 ∧ ¬ Generated E := by
  have hn : U ≠ 0 := fun e => un (congrArg Subtype.val e)
  have small : separate (delta Q T) (mixed Q T s) < ⊤ := by
    rw [separate_kernel]
    exact lt_of_le_of_ne le_top fun e => by
      have h := finrank_span_singleton (K := F) hn
      rw [e, finrank_top, dimension] at h
      contradiction
  refine ⟨whole_kernel,?_,?_,?_,Separation.reject_kernels Q vanishes T s
    (.inr outside) (vanishes _ _) small⟩
  · rw [separate_kernel,finrank_span_singleton hn]
  · rw [E,finrank_sup_span_singleton (K := F) (V := Table) (p := T) (v := s) outside,dimension]
  · rw [actual_span,finrank_span_singleton (show s ≠ 0 from fun h => outside (h ▸ T.zero_mem))]

/-- All internal values have mixed lifts, but some cannot use the same
input for both maps. This is the general silent-test criterion in action. -/
theorem missing_lift :
    (delta Q T).range ≤ (mixed Q T s).range ∧
    (shift Q T s).ker.map (delta Q T) ≠ (delta Q T).range := by
  apply (silent_iff (delta Q T) (mixed Q T s)).mp
  refine ⟨whole_kernel,fun h => ?_⟩
  have e := full_gap.2.1
  rw [h, finrank_top,dimension] at e
  contradiction

/-- Shared outside gate of the successful bank. -/
def w := wedge (X 0 + X 3) (X 4)

/-- The successful gate selects a different extension of the plane. -/
theorem other : w ∉ E := by
  intro h
  rcases only_zero_or_gate w h (vanishes _ _) with e|e <;> exact unequal 0 4 one_ne_zero e

/-- Exact readouts by three products of linear operands. No additional
affine correction is needed for these representatives. -/
theorem readouts :
    outputs false = (⇑(X 0 + X 3) * ⇑(X 4)) +
      (⇑(X 1 + X 2 + X 4) * ⇑(X 3)) ∧
    outputs true = (⇑(X 0 + X 3) * ⇑(X 4)) + (⇑(X 0) * ⇑(X 2)) := by
  constructor <;> funext t <;>
    simp only [outputs, Pi.add_apply, Pi.mul_apply, LinearMap.add_apply, X, LinearMap.proj_apply] <;>
    grind only

/-- A common parallel bank supplies both outputs simultaneously. -/
theorem bank : Computes true outputs 3 := by
  let B := wedge (X 1 + X 2 + X 4) (X 3)
  let C := wedge (X 0) (X 2)
  let S : Space Input := ((⊥ ⊔ span F {w}) ⊔ span F {B}) ⊔ span F {C}
  have h : Wedges 3 S := ((Wedges.nil.cons (X 0 + X 3) (X 4)).cons
    (X 1 + X 2 + X 4) (X 3)).cons (X 0) (X 2)
  have hw : w ∈ S := mem_sup_left (mem_sup_left (mem_sup_right (subset_span (Set.mem_singleton _))))
  have hb : B ∈ S := mem_sup_left (mem_sup_right (subset_span (Set.mem_singleton _)))
  have hc : C ∈ S := mem_sup_right (subset_span (Set.mem_singleton _))
  refine ⟨S,parallel_iff.mpr h,span_le.mpr ?_⟩
  rintro _ ⟨i,rfl⟩
  change pol (outputs i) ∈ S
  cases i
  · rw [readouts.1, map_add, pol_mul, pol_mul]
    exact S.add_mem hw hb
  · rw [readouts.2, map_add, pol_mul, pol_mul]
    exact S.add_mem hw hc

/-- The parallel bank also establishes degree at most two. -/
theorem quadratic (i : Bool) : Quad (outputs i) := by
  obtain ⟨_,h,e⟩ := bank
  exact (mem_additive _).mp (bank_low (parallel_iff.mp h) (e (subset_span (Set.mem_range_self i))))

private theorem lower {n : ℕ} (h : Computes false outputs n) : 3 ≤ n := by
  have d := dimension_bound h
  change finrank F T ≤ n at d
  rw [dimension] at d
  by_contra! k
  have eq : n = finrank F (required outputs) := by change n = finrank F T; rw [dimension]; omega
  rw [eq] at h
  have gen := (tight_iff quadratic).mp h
  apply un
  exact gen ⊥ (fun l m hm => no_internal hm (vanishes l m)) hu

private theorem sequential {n : ℕ} (h : Computes true outputs n) : Computes false outputs n := by
  obtain ⟨S,t,e⟩ := h
  exact ⟨S,forget_parallel t,e⟩

/-- Despite the failed extension by 01, the exact simultaneous AND
minimum is three both chronologically and in parallel. -/
theorem three_each :
    IsLeast {n | Computes false outputs n} 3 ∧ IsLeast {n | Computes true outputs n} 3 :=
  ⟨⟨sequential bank,fun _ h => lower h⟩,⟨bank,fun _ h => lower (sequential h)⟩⟩

end Incidence.BooleanQuadratic.FiveGap
