module

public import CRT.Algebraic.Observation.SixQueries

/-!
# Exact global optimum for six fixed raw queries

Count the locations at or above 1.7. At most one such query leaves
a large ambiguity. With at least two, the quadratic tangent at the
optimized interior location certifies the sharp lower bound.
-/

@[expose] public section
noncomputable section
namespace Incidence.ProductWitnessTangent.Experiment.IntegerRisk.Six
open Capped

/-- Vertex, slope and depth of a quadratic with matching residuals.
The endpoint residual is v times the depth. -/
structure Match (v s z : ℝ) : Prop where
  /-- Location bracket inside the spatial interval. -/
  vertex : v ∈ Set.Icc (909/1000 : ℝ) (91/100)
  /-- Rational enclosure for the minimum error. -/
  radius : s ∈ Set.Icc (16544613/10000000 : ℝ) (16544614/10000000)
  /-- Negative of the residual at the vertex. -/
  depth : z = s*v^2 - 41/121
  /-- Least-squares normal equation for this split. -/
  endpoint : 41/121 + 4*s*(1-v) = v*z
  /-- Saturation of the joint noise budget. -/
  energy : (2*v^2+4)*z^2 = 6

/-- Existence with a rational isolating bracket for the risk. -/
theorem exists_match : ∃ v s z, Match v s z := by
  let a : ℝ := 90961896970/100000000000
  let b : ℝ := 90961896971/100000000000
  let d (v : ℝ) := v^3 + 4*v - 4
  let f (v : ℝ) := (1+v)*(41/121)
  let g (v : ℝ) := 6*d v^2 - (2*v^2+4)*(f v*v^2 - 41/121*d v)^2
  obtain ⟨v,⟨ha,hb⟩,he⟩ := intermediate_value_Icc (f := g)
    (show a ≤ b by norm_num [a,b]) (by unfold g d f; fun_prop)
    (show (0 : ℝ) ∈ Set.Icc (g a) (g b) by constructor <;> norm_num [g,d,f,a,b])
  have va : 0 ≤ a := by norm_num [a]
  have dl : d a ≤ d v := by unfold d; gcongr
  have du : d v ≤ d b := by unfold d; gcongr
  have dp : 0 < d v := lt_of_lt_of_le (by norm_num [d,a]) dl
  refine ⟨v,f v / d v, f v / d v * v^2 - 41/121, ?_, ?_, rfl, ?_, ?_⟩
  · exact ⟨le_trans (by norm_num [a]) ha,le_trans hb (by norm_num [b])⟩
  · constructor
    · rw [le_div_iff₀ dp]
      unfold a at ha
      unfold f
      norm_num [d,b] at du
      linarith
    · rw [div_le_iff₀ dp]
      unfold b at hb
      unfold f
      norm_num [d,a] at dl
      linarith
  · field_simp
    unfold d f
    ring
  · unfold g at he
    field_simp
    linarith

variable {v s z : ℝ}

private theorem depth_bounds (h : Match v s z) : 1 ≤ z ∧ z ≤ 11/10 := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e,_,_⟩ := h
  have vp : 0 ≤ v := by linarith
  have sp : 0 ≤ s := by linarith
  have l : (16544613/10000000 : ℝ)*(909/1000)^2 ≤ s*v^2 := by gcongr
  have u : s*v^2 ≤ (16544614/10000000 : ℝ)*(91/100)^2 := by gcongr
  constructor <;> linarith

/-- Universal count certificate with no sign balance or site restriction. -/
theorem globalLower (h : Match v s z) {q : Fin 6 → Query} {D : (Fin 6 → ℂ) → ℂ} {r : ℝ}
    (hd : Guarantees q (41/121) 4 2 1 6 D r) : s ≤ r := by
  let p (i : Fin 6) := 17/10 ≤ (q i).y
  let k := ∑ i, if p i then (1 : ℕ) else 0
  obtain ⟨zl,zu⟩ := depth_bounds h
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e,f,g⟩ := h
  by_cases hk : k ≤ 1
  · apply le_trans (show s ≤ 331/200 by linarith)
    apply hidden (a := 41/121) (l := -14/5) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) _ hd
    apply countBound p _ ((34/25)^2) ((17/20)^2)
    · intro i hi
      change 17/10 ≤ (q i).y at hi
      apply sq_le_sq' <;> nlinarith [(q i).hi]
    · intro i hi
      change ¬17/10 ≤ (q i).y at hi
      apply sq_le_sq' <;> nlinarith [(q i).lo,sq_nonneg (331*(q i).y - 280)]
    · rw [Fintype.card_fin,Nat.cast_ofNat]
      change (k : ℝ) * _ + _ ≤ _
      linarith [show (k : ℝ) ≤ 1 by exact_mod_cast hk]
  have vp : 0 ≤ v := by linarith
  have sp : 0 ≤ s := by linarith
  have zp : 0 ≤ z := by linarith
  have sv : s*v ≤ 2*1 := mul_le_mul (by linarith) (by linarith) vp (by norm_num)
  apply hidden (a := 41/121) (l := -(2*s*v)) (by norm_num)
    (by rw [abs_neg,abs_of_nonneg (by positivity : 0 ≤ 2*s*v)]; linarith)
    (by rw [abs_of_nonneg sp]; linarith) (by norm_num) _ hd
  apply countBound p _ ((v*z)^2) (z^2)
  · intro i hi
    change 17/10 ≤ (q i).y at hi
    have l : 1*(7/10 : ℝ)^2 ≤ s*((q i).y-v)^2 := by gcongr <;> linarith
    have u : s*((q i).y-v)^2 ≤ s*(2-v)^2 := by gcongr <;> linarith [(q i).hi]
    have t : (9/10 : ℝ)*1 ≤ v*z := by gcongr ; linarith
    apply sq_le_sq' <;> linarith
  · intro i hi
    change ¬17/10 ≤ (q i).y at hi
    have l := mul_nonneg sp (sq_nonneg ((q i).y-v))
    have u := mul_nonneg sp (mul_nonneg (q i).lo (show 0 ≤ 2*v-(q i).y by linarith))
    apply sq_le_sq' <;> linarith
  · rw [Fintype.card_fin,Nat.cast_ofNat]
    change (k : ℝ) * _ + _ ≤ _
    have kl : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    have t : (v*z)^2 ≤ z^2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left zp (by linarith)) 2
    linarith [mul_nonneg (sub_nonneg.mpr kl) (sub_nonneg.mpr t)]

/-- Buy two endpoint readings and four at the certified vertex. -/
def design (h : Match v s z) : Fin 6 → Query :=
  let u : Query := ⟨1,v,by norm_num,by norm_num,by linarith [h.vertex.1],by linarith [h.vertex.2]⟩
  let w : Query := ⟨-1,v,by norm_num,by norm_num,by linarith [h.vertex.1],by linarith [h.vertex.2]⟩
  ![plus,minus,u,w,u,w]

/-- Signed row at an interior vertex, normalized to unit slope gain. -/
def estimate (v : ℝ) (x : Fin 6 → ℂ) :=
  (v*(x 0-x 1) - (x 2-x 3+x 4-x 5)) / ((4*v*(2-v) : ℝ) : ℂ)

/-- The row attains the count certificate including its intercept bias. -/
theorem globalUpper (h : Match v s z) :
    Guarantees (design h) (41/121) 4 2 1 6 (estimate v) s := by
  let d := 4*v*(2-v)
  let w : Fin 6 → ℝ := ![v/d,-v/d,-1/d,1/d,-1/d,1/d]
  let R := (2*v^2+4)*z/d
  have vp : 0 < v := by linarith [h.vertex.1]
  have lt : v < 2 := by linarith [h.vertex.2]
  have dp : 0 < d := by unfold d; exact mul_pos (by positivity) (by linarith)
  have zp : 0 < z := by linarith [(depth_bounds h).1]
  have risk : |(2*(v-2))/d| * (41/121) + R = s := by
    rw [abs_of_neg (div_neg_of_neg_of_pos (by linarith) dp)]
    unfold R
    field_simp
    unfold d
    linear_combination -242*v*h.endpoint + 484*h.depth
  suffices Guarantees (design h) (41/121) 4 2 1 6 (estimate v) (|(2*(v-2))/d| * (41/121) + R) by
    rwa [risk] at this
  apply row w (by unfold R; positivity)
  · intro a l c b u
    have dn : (d : ℂ) ≠ 0 := by exact_mod_cast dp.ne'
    simp [Fin.sum_univ_succ,design,signal,raw,pulse,plus,minus,estimate,w,← show d = 4*v*(2-v) from rfl]
    field_simp
    unfold d
    push_cast
    ring
  · simp [Fin.sum_univ_succ,w,R,div_pow]
    field_simp
    nlinarith [congrArg (fun x : ℝ => x*(2*v^2+4)) h.energy]

/-- The exact unrestricted fixed-design optimum lies strictly above the
fractional answer. Every query is charged separately. -/
theorem globalOptimum :
    ∃ v s z, Match v s z ∧
      IsLeast {r | ∃ q : Fin 6 → Query, ∃ D, Guarantees q (41/121) 4 2 1 6 D r} s := by
  obtain ⟨v,s,z,h⟩ := exists_match
  exact ⟨v,s,z,h,⟨⟨design h,estimate v,globalUpper h⟩,
    by rintro r ⟨q,D,hd⟩; exact globalLower h hd⟩⟩

end Incidence.ProductWitnessTangent.Experiment.IntegerRisk.Six
