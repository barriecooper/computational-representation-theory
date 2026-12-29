module

public import CRT.Boolean.Quadratic.CubicPrice
public import CRT.Boolean.Quadratic.CubicBank

/-! # Cubic blocks on the original binary pins

`interval` compares arbitrary chronological and parallel circuits at
every width. `benchmark` specializes to 24 bits. The lower bound permits
every intermediate degree and arbitrary cross-column mixing.
-/

@[expose] public section
namespace Incidence.BooleanQuadratic.Pairs.Triples
open Module Submodule
variable {j k : ℕ}

/-- Pins 0 through 2 hold x, pins 3 through 5 hold y in each column. -/
abbrev Input (j : ℕ) := Fin 6 × Fin j → F

/-- Individual pin observations of a column. -/
def row (i : Fin j) (k : Fin 6) : Dual F (Input j) := LinearMap.proj (k,i)

/-- Sum of the ordinary dot products. -/
def first (j : ℕ) := ∑ i : Fin j, dot (row i)

/-- Sum of the transformed dot products. -/
def second (j : ℕ) := ∑ i : Fin j, twist (row i)

/-- The ordered pair on the same 6j original input bits. -/
def outputs (j : ℕ) := pair (first j) (second j)

/-- Pairing columns attains the rounded perimeter. -/
theorem construction (j : ℕ) : Quad (first j) ∧ Quad (second j) ∧
    Computes true (outputs j) ((9*j+1)/2) := by
  simpa only [first,second,outputs,Finset.card_univ,Fintype.card_fin] using
    recipe (row (j := j)) Finset.univ

/-- Apply the transpose on x and the original companion on y. -/
def turn (j : ℕ) : Input j →ₗ[F] Input j where
  toFun x := fun (k,i) => ![x (1,i),x (2,i),x (0,i)+x (1,i),
    x (5,i),x (3,i)+x (5,i),x (4,i)] k
  map_add' x y := by
    funext ⟨k,i⟩
    fin_cases k <;> simp <;> abel
  map_smul' c x := by
    funext ⟨k,i⟩
    fin_cases k <;> simp [mul_add]

/-- The induced action on all covectors satisfies the cubic identity. -/
theorem relation (j : ℕ) : Cubic.Relation (turn j).dualMap := by
  have eq (x : Input j) : turn j (turn j (turn j x)) = x + turn j x := by
    funext ⟨k,i⟩
    fin_cases k <;> simp [turn]
  intro l
  ext x
  simp [eq]

/-- Pulling back the first polar form in the second argument gives the
second form. This checks both orientations of the companion matrix. -/
theorem link (x : Input j) :
    (turn j).dualMap (form (construction j).1 x) = form (construction j).2.1 x := by
  apply LinearMap.ext; intro y
  change pol (first j) x (turn j y) = pol (second j) x y
  simp only [first,second,dot,twist,map_sum,map_add,pol_mul,Pi.add_apply,
    Finset.sum_apply,wedge]
  apply Finset.sum_congr rfl
  intro i _
  simp [turn,row]
  ring

/-- Probe the opposite pin to recover each input coordinate. -/
theorem faithful (j : ℕ) : Function.Injective (form (construction j).1) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  have probe (i : Fin j) (z : Fin 6 → F) :
      x (0,i)*z 3 + z 0*x (3,i) + (x (1,i)*z 4 + z 1*x (4,i)) +
        (x (2,i)*z 5 + z 2*x (5,i)) = 0 := by
    have e : pol (first j) x (fun p => (Pi.single i (z p.1) : Fin j → F) p.2) = 0 :=
      DFunLike.congr_fun (LinearMap.mem_ker.mp hx) _
    simp only [first,dot,map_sum,map_add,pol_mul,Pi.add_apply,Finset.sum_apply,wedge,
      row,LinearMap.proj_apply] at e
    rw [Finset.sum_eq_single i] at e
    · simpa using e
    · intro b _ h; simp [h]
    simp
  change x = 0
  funext ⟨k,i⟩
  fin_cases k
  · simpa using probe i ![0,0,0,1,0,0]
  · simpa using probe i ![0,0,0,0,1,0]
  · simpa using probe i ![0,0,0,0,0,1]
  · simpa using probe i ![1,0,0,0,0,0]
  · simpa using probe i ![0,1,0,0,0,0]
  · simpa using probe i ![0,0,1,0,0,0]

private theorem dim (j : ℕ) : finrank F (Input j) = 6*j := by simp [Input]

/-- The three nonzero combinations all have polar rank 6j and price 3j. -/
theorem prices (j : ℕ) :
    cost (first j) = 3*j ∧ cost (second j) = 3*j ∧ cost (first j + second j) = 3*j := by
  have full {f : Input j → F} (q : Quad f) (e : Function.Injective (form q)) :
      cost f = 3*j := by
    have r := (scalar q).1
    rw [polarRank,LinearMap.finrank_range_of_inj e,dim] at r
    omega
  have i := (construction j).1
  have k := (construction j).2.1
  refine ⟨full i (faithful j),full k (fun _ _ e => faithful j
    (Cubic.injective (relation j) (by rw [link,link,e]))),full (i.add k) ?_⟩
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  let l := form (construction j).1 x
  have e : l + (turn j).dualMap l = 0 := by
    unfold l
    rw [link]
    apply LinearMap.ext; intro y
    have h : pol (first j + second j) x y = 0 := DFunLike.congr_fun (LinearMap.mem_ker.mp hx) _
    rw [map_add] at h
    exact h
  have t := (relation j) l
  rw [e] at t
  have b := Cubic.injective (relation j)
  have z : l = 0 := b (b (b (by rw [t,map_zero,map_zero,map_zero])))
  exact faithful j (z.trans (map_zero _).symm)

/-- The cubic lower bound on unrestricted computations, including width zero. -/
theorem lower (t : Computes false (outputs j) k) : 4*j ≤ k := by
  have e := Cubic.price (relation j) link (faithful j) t
  rw [dim] at e
  omega

/-- Exact parallel optimum and unrestricted bounds. At one column the
last-gate argument strengthens the geometric bound to the optimum five. -/
theorem interval (j : ℕ) :
    IsLeast {s | XAG.Realizes true (outputs j) s} ((9*j+1)/2) ∧
    XAG.Realizes false (outputs j) ((9*j+1)/2) ∧
    ∀ s, XAG.Realizes false (outputs j) s → max (4*j) (min (3*j+2) ((9*j+1)/2)) ≤ s := by
  obtain ⟨a,b,t⟩ := construction j
  obtain ⟨u,v,w⟩ := prices j
  have low {s} (h : Computes true (outputs j) s) : (9*j+1)/2 ≤ s := by
    have := perimeter a b h
    omega
  obtain ⟨S,p,m⟩ := t
  refine ⟨⟨XAG.exact_iff.mpr (construction j).2.2,fun _ e => low (XAG.exact_iff.mp e)⟩,
    XAG.exact_iff.mpr ⟨S,forget_parallel p,m⟩,?_⟩
  intro s e
  have z := XAG.exact_iff.mp e
  apply max_le (lower z)
  by_cases h : s ≤ 3*j+1
  · exact min_le_of_right_le (low (last_gate a b (by omega) (by omega) (by omega) z))
  omega

/-- On 24 pins even fifteen gates are impossible. Eighteen suffice. -/
theorem benchmark : (∀ k, XAG.Realizes false (outputs 4) k → 16 ≤ k) ∧
    XAG.Realizes false (outputs 4) 18 ∧ IsLeast {s | XAG.Realizes true (outputs 4) s} 18 :=
  ⟨(interval 4).2.2,(interval 4).2.1,(interval 4).1⟩

end Incidence.BooleanQuadratic.Pairs.Triples
