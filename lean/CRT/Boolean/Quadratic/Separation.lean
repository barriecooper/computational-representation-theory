module

public import CRT.Boolean.Quadratic.PrefixCover

/-!
# Six chronological ANDs versus seven parallel ANDs

The same five outputs admit a cancellation through a nonquadratic register.
Two sums of Plücker relations obstruct every one-wedge extension of their
polar space. Only necessary tests on coordinate pairs are used.
Start with `six_vs_seven` for the minima and `reject` for the general test.
Affine readouts are free and each stored AND costs one.
-/

@[expose] public section

namespace Incidence.BooleanQuadratic.Separation

open Module Submodule

/-- Six independent bits, ordered x, y, z, a, b, c. -/
abbrev Input := Fin 6 → F

/-- Coordinate projection. -/
def X (i : Fin 6) : Dual F Input := LinearMap.proj i
local notation "x" => X 0
local notation "y" => X 1
local notation "z" => X 2
local notation "a" => X 3
local notation "b" => X 4
local notation "c" => X 5

/-- First prefix gate. -/
def u := ⇑x * ⇑(y+z)
/-- Second prefix gate. -/
def v := ⇑(x+a) * ⇑z
/-- Third prefix gate. -/
def w := ⇑a * ⇑y

/-- The product with two free linear offsets over the shared prefix. -/
def product (l m : Dual F Input) :=
  (u + v + ⇑(b+l)) * (u + w + ⇑(c+m))

/-- First high register. -/
def anchor := product 0 0

/-- Second high gate. -/
def p := product (z+a) (x+y+z+a)
/-- Third high gate. -/
def r := product (x+a) x

/-- The prefix followed by the two cancellations, in chronological order. -/
def outputs : Fin 5 → Input → F := ![u, v, w, p+anchor, r+anchor]

private theorem bitSq (t : F) : t*t=t := by decide +revert

/-- Exact first cancellation, including its linear remainder. -/
theorem first (t : Input) : outputs 3 t =
    y t*z t+x t*a t+b t*(x t+y t+z t+a t)+c t*(z t+a t)+(z t+a t) := by
  change (p+anchor) t = _
  simp only [p, anchor, product, u, v, w, Pi.add_apply, Pi.mul_apply,
    LinearMap.add_apply, add_zero]
  have := bitSq (x t)
  have := bitSq (y t)
  have := bitSq (z t)
  have := bitSq (a t)
  grind

/-- Exact second cancellation, including its linear remainder. -/
theorem second (t : Input) : outputs 4 t =
    x t*z t+x t*a t+y t*a t+b t*x t+c t*(x t+a t)+x t := by
  change (r+anchor) t = _
  simp only [r, anchor, product, u, v, w, Pi.add_apply, Pi.mul_apply,
    LinearMap.add_apply, add_zero]
  have := bitSq (x t)
  have := bitSq (y t)
  have := bitSq (z t)
  have := bitSq (a t)
  grind

private def pt (i : Fin 6) : Input := Pi.single i 1

/-- The first high register fails additivity of its polar table. -/
theorem high : ¬ Quad anchor := by
  intro h
  exact (by decide +kernel : pol anchor (pt 0 + pt 1) (pt 5) ≠
    pol anchor (pt 0) (pt 5) + pol anchor (pt 1) (pt 5))
    ((quad_iff _).mp h _ _ _)

private abbrev Table := Input → Input → F
private def atPair (s : Table) (i j : Fin 6) := s (pt i) (pt j)

private def pf (s : Table) (i j : Fin 6) :=
  atPair s i j * atPair s 4 5 + atPair s i 4 * atPair s j 5 +
    atPair s i 5 * atPair s j 4

private theorem plucker (l m : Dual F Input) (i j : Fin 6) :
    pf (wedge l m) i j = 0 := by
  simp only [pf, atPair, wedge]
  grind

private def mix (g : Fin 5 → F) := ∑ i, g i • pol (outputs i)

private theorem entry (g : Fin 5 → F) (i j : Fin 6) :
    atPair (mix g) i j =
    g 0 * atPair (pol (outputs 0)) i j + (g 1 * atPair (pol (outputs 1)) i j +
    (g 2 * atPair (pol (outputs 2)) i j + (g 3 * atPair (pol (outputs 3)) i j +
    g 4 * atPair (pol (outputs 4)) i j))) := by
  simp only [mix, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero, atPair, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rfl

-- Rows in lexicographic order. Each change reduces five concrete polar
-- entries definitionally, leaving only the coefficients symbolic.
private theorem coords (g : Fin 5 → F) :
    atPair (mix g) 0 1 = g 0 ∧
    atPair (mix g) 0 2 = g 0 + g 1 + g 4 ∧
    atPair (mix g) 0 3 = g 3 + g 4 ∧
    atPair (mix g) 0 4 = g 3 + g 4 ∧
    atPair (mix g) 0 5 = g 4 ∧
    atPair (mix g) 1 2 = g 3 ∧
    atPair (mix g) 1 3 = g 2 + g 4 ∧
    atPair (mix g) 1 4 = g 3 ∧
    atPair (mix g) 1 5 = 0 ∧
    atPair (mix g) 2 3 = g 1 ∧
    atPair (mix g) 2 4 = g 3 ∧
    atPair (mix g) 2 5 = g 3 ∧
    atPair (mix g) 3 4 = g 3 ∧
    atPair (mix g) 3 5 = g 3 + g 4 ∧
    atPair (mix g) 4 5 = 0 := by
  simp only [entry]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change g 0 * 1 + (g 1 * 0 + (g 2 * 0 + (g 3 * 0 + (g 4 * 0)))) = _
    simp
  · change g 0 * 1 + (g 1 * 1 + (g 2 * 0 + (g 3 * 0 + (g 4 * 1)))) = _
    simp [add_assoc]
  · change g 0 * 0 + (g 1 * 0 + (g 2 * 0 + (g 3 * 1 + (g 4 * 1)))) = _
    simp
  · change g 0 * 0 + (g 1 * 0 + (g 2 * 0 + (g 3 * 1 + (g 4 * 1)))) = _
    simp
  · change g 0 * 0 + (g 1 * 0 + (g 2 * 0 + (g 3 * 0 + (g 4 * 1)))) = _
    simp
  · change g 0 * 0 + (g 1 * 0 + (g 2 * 0 + (g 3 * 1 + (g 4 * 0)))) = _
    simp
  · change g 0 * 0 + (g 1 * 0 + (g 2 * 1 + (g 3 * 0 + (g 4 * 1)))) = _
    simp
  · change g 0 * 0 + (g 1 * 0 + (g 2 * 0 + (g 3 * 1 + (g 4 * 0)))) = _
    simp
  · change g 0 * 0 + (g 1 * 0 + (g 2 * 0 + (g 3 * 0 + (g 4 * 0)))) = _
    simp
  · change g 0 * 0 + (g 1 * 1 + (g 2 * 0 + (g 3 * 0 + (g 4 * 0)))) = _
    simp
  · change g 0 * 0 + (g 1 * 0 + (g 2 * 0 + (g 3 * 1 + (g 4 * 0)))) = _
    simp
  · change g 0 * 0 + (g 1 * 0 + (g 2 * 0 + (g 3 * 1 + (g 4 * 0)))) = _
    simp
  · change g 0 * 0 + (g 1 * 0 + (g 2 * 0 + (g 3 * 1 + (g 4 * 0)))) = _
    simp
  · change g 0 * 0 + (g 1 * 0 + (g 2 * 0 + (g 3 * 1 + (g 4 * 1)))) = _
    simp
  · change g 0 * 0 + (g 1 * 0 + (g 2 * 0 + (g 3 * 0 + (g 4 * 0)))) = _
    simp

private theorem independent : LinearIndependent F (fun i => pol (outputs i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g h
  change mix g = 0 at h
  have k := coords g
  rw [h] at k
  simp only [atPair, Pi.zero_apply] at k
  intro i
  fin_cases i <;> simp_all <;> grind only

/-- The five outputs remain independent modulo affine functions. -/
theorem dimension : finrank F (required outputs) = 5 := by
  exact (finrank_span_eq_card independent).trans (Fintype.card_fin _)

-- Values deciding which target functional survives translation by s.
private def L (s : Table) :=
  atPair s 1 4 + atPair s 1 5 + atPair s 2 5 + atPair s 4 5

private def M (s : Table) :=
  1 + atPair s 0 4 + atPair s 1 5 + atPair s 2 4 + atPair s 3 4 + atPair s 3 5

private theorem pair_add (s t : Table) (i j : Fin 6) :
    atPair (s+t) i j = atPair s i j + atPair t i j := rfl

-- Translation by a target vector linearises these Plücker tests over F₂.
private theorem tests (s : Table) (g : Fin 5 → F) :
    pf (mix g+s) 1 2 + pf s 1 2 = g 3 * (1 + L s) ∧
    pf (mix g+s) 0 1 + pf (mix g+s) 0 2 + pf (mix g+s) 2 3 +
      pf s 0 1 + pf s 0 2 + pf s 2 3 = g 3 * M s + g 4 * L s := by
  obtain ⟨h01,h02,h03,h04,h05,h12,h13,h14,h15,h23,h24,h25,h34,h35,h45⟩ := coords g
  simp only [pf, pair_add, h01,h02,h04,h05,h12,h14,h15,h23,h24,h25,h34,h35,h45,L,M]
  have := bitSq (g 3)
  have := bitSq (g 4)
  constructor <;> grind only

-- The yzbc and xabc equations successively eliminate both differences.
private theorem internal (g : Fin 5 → F) (l m : Dual F Input)
    (h : mix g = wedge l m) : g 3 = 0 ∧ g 4 = 0 := by
  have e := plucker l m 1 2
  have f := plucker l m 0 3
  rw [← h] at e f
  obtain ⟨_,_,h03,h04,h05,h12,_,h14,h15,_,h24,h25,h34,h35,h45⟩ := coords g
  simp only [pf,h03,h04,h05,h12,h14,h15,h24,h25,h34,h35,h45] at e f
  have := bitSq (g 3)
  have := bitSq (g 4)
  grind only

private theorem binary (t : F) : t = 0 ∨ t = 1 := by decide +revert

/-- A functional on the target suffices to reject a binary extension.
Test the target parts of wedges in both cosets. The zero direction
specialises this criterion to the unextended target. -/
theorem reject {V : Type} [AddCommGroup V] [Module F V]
    (T : Space V) (s : V → V → F) (hs : s = 0 ∨ s ∉ T)
    (φ : (V → V → F) →ₗ[F] F) (bad : ∃ t ∈ T, φ t ≠ 0)
    (kill : ∀ t ∈ T, ∀ l m : Dual F V, t = wedge l m ∨ t+s = wedge l m → φ t = 0) :
    ¬ Generated (T ⊔ span F {s}) := by
  intro gen
  have sub : T ⊔ span F {s} ≤ (T ⊓ LinearMap.ker φ) ⊔ span F {s} := by
    apply gen
    intro l m hm
    obtain ⟨t,ht,j,hj,e⟩ := mem_sup.mp hm
    refine mem_sup.mpr ⟨t,⟨ht,kill t ht l m ?_⟩,j,hj,e⟩
    obtain ⟨k,rfl⟩ := mem_span_singleton.mp hj
    rcases binary k with rfl | rfl
    · left
      simpa using e
    · right
      simpa using e
  obtain ⟨t,ht,hφ⟩ := bad
  obtain ⟨q,hq,j,hj,e⟩ := mem_sup.mp (sub (mem_sup_left ht))
  have hz : j = 0 := by
    obtain ⟨k,rfl⟩ := mem_span_singleton.mp hj
    rcases binary k with rfl | rfl
    · exact zero_smul _ _
    rw [one_smul] at *
    rcases hs with hz | hn
    · exact hz
    · exact (hn ((T.add_mem_iff_right hq.1).mp (e.symm ▸ ht))).elim
  rw [hz, add_zero] at e
  exact hφ (e ▸ (LinearMap.mem_ker.mp hq.2))

-- On the target, yb reads the first difference and xc reads the second.
private def detector (s : Table) : Table →ₗ[F] F where
  toFun t := if L s = 0 then atPair t 1 4 else atPair t 0 5 + M s * atPair t 1 4
  map_add' t j := by split <;> simp only [pair_add]; grind
  map_smul' k t := by
    simp only [atPair, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split <;> grind

private theorem hit (s : Table) : ∃ t ∈ required outputs, detector s t ≠ 0 := by
  by_cases h : L s = 0
  · refine ⟨_, subset_span (Set.mem_range_self (f := fun i => pol (outputs i)) 3), ?_⟩
    change (if L s = 0 then _ else _) ≠ _
    rw [ite_eq_left h]
    exact one_ne_zero
  · refine ⟨_, subset_span (Set.mem_range_self (f := fun i => pol (outputs i)) 4), ?_⟩
    change (if L s = 0 then _ else _) ≠ _
    rw [ite_eq_right h]
    change (1:F) + M s * 0 ≠ 0
    simp

private theorem killed (s : Table) (g : Fin 5 → F) (h : g 3 = 0 ∧ g 4 = 0) :
    detector s (mix g) = 0 := by
  obtain ⟨_,_,_,_,h05,_,_,h14,_⟩ := coords g
  simp [detector,h05,h14,h.1,h.2]

/-- No internal wedge can carry either cancellation direction. -/
theorem deficient : ¬ Generated (required outputs) := by
  have h := reject (required outputs) 0 (.inl rfl) (detector 0) (hit 0) (by
    intro t ht l m e
    obtain ⟨g,rfl⟩ := (mem_span_range_iff_exists_fun F).mp ht
    exact killed _ g (internal g l m (by simpa [mix] using e)))
  simpa using h

/-- Every outside wedge leaves a nonzero functional killing all
available generators, regardless of the choice of parallel basis. -/
theorem extension (l m : Dual F Input) (out : wedge l m ∉ required outputs) :
    ¬ Generated (required outputs ⊔ span F {wedge l m}) := by
  apply reject _ _ (.inr out) (detector (wedge l m)) (hit (wedge l m))
  intro t ht i j e
  obtain ⟨g,rfl⟩ := (mem_span_range_iff_exists_fun F).mp ht
  rcases e with e | e
  · exact killed (wedge l m) g (internal g i j e)
  change mix g + wedge l m = _ at e
  have h := tests (wedge l m) g
  simp only [e, plucker, zero_add] at h
  obtain ⟨_,_,_,_,h05,_,_,h14,_⟩ := coords g
  change detector (wedge l m) (mix g) = 0
  simp only [detector, LinearMap.coe_mk, AddHom.coe_mk, h05, h14]
  rcases binary (L (wedge l m)) with hL | hL <;> grind

private theorem flat {mode : Bool} {n : ℕ} {S : Space Input}
    (h : Trace mode n S) (l m : Dual F Input) :
    ∃ T, Trace mode (n+1) T ∧ S ≤ T ∧ pol (⇑l * ⇑m) ∈ T := by
  exact ⟨_, h.gate l m (by rw [affine_of_linear]; exact S.zero_mem)
    (by rw [affine_of_linear]; exact S.zero_mem)
    (fun _ => ⟨affine_of_linear l,affine_of_linear m⟩),
    le_sup_left,mem_sup_right (subset_span (Set.mem_singleton _))⟩

private theorem three (mode : Bool) :
    ∃ T, Trace mode 3 T ∧ pol u ∈ T ∧ pol v ∈ T ∧ pol w ∈ T := by
  obtain ⟨_,h,_,hu⟩ := flat (Trace.nil (parallel := mode)) x (y+z)
  obtain ⟨_,k,i,hv⟩ := flat h (x+a) z
  obtain ⟨_,j,o,hw⟩ := flat k a y
  exact ⟨_,j,o (i hu),o hv,hw⟩

private theorem store {n : ℕ} {S : Space Input} (h : Trace false n S)
    (hu : pol u ∈ S) (hv : pol v ∈ S) (hw : pol w ∈ S) (l m : Dual F Input) :
    ∃ T, Trace false (n+1) T ∧ S ≤ T ∧ pol (product l m) ∈ T := by
  refine ⟨_,h.gate (u+v+⇑(b+l)) (u+w+⇑(c+m)) ?_ ?_ (by simp),
    le_sup_left,mem_sup_right (subset_span (Set.mem_singleton _))⟩
  · rw [map_add, map_add, affine_of_linear, add_zero]
    exact S.add_mem hu hv
  · rw [map_add, map_add, affine_of_linear, add_zero]
    exact S.add_mem hu hw

private theorem read {S : Space Input} (hu : pol u ∈ S) (hv : pol v ∈ S)
    (hw : pol w ∈ S) (hd : pol (outputs 3) ∈ S) (he : pol (outputs 4) ∈ S) :
    required outputs ≤ S := by
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact hu
  · exact hv
  · exact hw
  · exact hd
  · exact he

/-- The three offset products all read from the same three-gate prefix. -/
theorem chronological : Computes false outputs 6 := by
  obtain ⟨_,h,hu,hv,hw⟩ := three false
  obtain ⟨_,j,i,h0⟩ := store h hu hv hw 0 0
  obtain ⟨_,k,o,h1⟩ := store j (i hu) (i hv) (i hw) (z+a) (x+y+z+a)
  obtain ⟨S,t,f,h2⟩ := store k (o (i hu)) (o (i hv)) (o (i hw)) (x+a) x
  refine ⟨S,t,read (f (o (i hu))) (f (o (i hv))) (f (o (i hw))) ?_ ?_⟩
  · change pol (p+anchor) ∈ S
    rw [map_add]
    exact S.add_mem (f h1) (f (o h0))
  · change pol (r+anchor) ∈ S
    rw [map_add]
    exact S.add_mem h2 (f (o h0))

private def shared := ⇑(y+z) * ⇑(x+a)
private def leftGate := ⇑(x+y+b+c) * ⇑(z+a+b)
private def rightGate := ⇑(x+a+b) * ⇑(x+c)
private def common := u + v + shared + (⇑b * ⇑c)

private theorem leftRead : outputs 3 = common + leftGate + ⇑(z+a+b) := by
  funext t
  rw [first]
  simp only [common,u,v,shared,leftGate,Pi.add_apply,Pi.mul_apply,LinearMap.add_apply]
  have := bitSq (b t)
  grind

private theorem rightRead : outputs 4 = common + rightGate := by
  funext t
  rw [second]
  simp only [common,u,v,shared,rightGate,Pi.add_apply,Pi.mul_apply,LinearMap.add_apply]
  have := bitSq (x t)
  grind

/-- A single bank of seven products serves all five simultaneous readouts. -/
theorem parallel : Computes true outputs 7 := by
  obtain ⟨_,h,hu,hv,hw⟩ := three true
  obtain ⟨_,j,i,hs⟩ := flat h (y+z) (x+a)
  obtain ⟨_,k,o,hl⟩ := flat j (x+y+b+c) (z+a+b)
  obtain ⟨_,t,f,hr⟩ := flat k (x+a+b) (x+c)
  obtain ⟨S,q,d,hbc⟩ := flat t b c
  have U := d (f (o (i hu)))
  have V := d (f (o (i hv)))
  have hc : pol common ∈ S := by
    unfold common
    rw [map_add, map_add, map_add]
    exact S.add_mem (S.add_mem (S.add_mem U V) (d (f (o hs)))) hbc
  refine ⟨S,q,read U V (d (f (o (i hw)))) ?_ ?_⟩
  · rw [leftRead, map_add, affine_of_linear, add_zero, map_add]
    exact S.add_mem hc (d (f hl))
  · rw [rightRead, map_add]
    exact S.add_mem hc (d hr)

/-- All five readouts are quadratic even though the anchor is not. -/
theorem quadratic (i : Fin 5) : Quad (outputs i) := by
  obtain ⟨_,h,e⟩ := parallel
  exact (mem_additive _).mp (bank_low (parallel_iff.mp h)
    (e (subset_span (Set.mem_range_self i))))

/-- Exact AND costs of the same five quadratic outputs on six bits.
Affine operations and reuse are free in both models. -/
theorem six_vs_seven :
    IsLeast {n | Computes false outputs n} 6 ∧ IsLeast {n | Computes true outputs n} 7 := by
  refine ⟨⟨chronological,?_⟩,⟨parallel,?_⟩⟩
  · intro n hn
    change Computes false outputs n at hn
    have h := dimension_bound hn
    rw [dimension] at h
    by_contra! k
    have eq : n = finrank F (required outputs) := by rw [dimension]; omega
    rw [eq] at hn
    exact deficient ((tight_iff quadratic).mp hn)
  · intro n hn
    by_contra! k
    exact no_parallel_extension deficient extension (by rw [dimension]; omega) hn

end Incidence.BooleanQuadratic.Separation
