module

public import CRT.Representations.Feedback.StopBudget

/-!
# An unbounded separation for actual scans
Compare the executable ear traversal with the planned purchase.
The optimum is attained even if Prim chooses a different tied witness.
-/

@[expose] public section
namespace Incidence.Stop.Budget
open ChargedRunner Join Ears
variable (n d : ℕ)

/-- Every overlap between different roots goes through the unique stop. -/
theorem free (J : Set (Label n)) (j i : Label n) :
    Ear (fun x => (base (n+1)).orbit (some x)) J j i := by
  intro l _ ne t u v
  rcases endpoints l t u with rfl|rfl
  · exact ⟨[()],1,rfl⟩
  have := endpoints j _ v
  simp [ne] at this

/-- Every spanning schedule reaches the same primary target. -/
theorem tied (e : Label n → Label n → Bool)
    (s : Schedule _ Set.univ (fun i j => e i j = true)) :
    Weight.score (base (n+1)) some e = Weight.target (base (n+1)) (I := Label n) some := by
  apply (Weight.tight _ _ s).mpr
  apply (exact_iff _ _ _ s).mpr
  generalize ht : Set.univ = J at s ⊢
  clear ht
  generalize hf : (fun i j => e i j = true) = f at s ⊢
  clear hf
  induction s with
  | root i => exact .root i
  | @attach J f i j _ m z ih =>
    have widen {U : Set (Label n)} {g g' : Label n → Label n → Prop}
        (a : Tables.Tree (fun x => (base (n+1)).orbit (some x)) g U)
        (b : ∀ x y, g x y → g' x y) : Tables.Tree (fun x => (base (n+1)).orbit (some x)) g' U := by
      induction a with
      | root => exact .root _
      | attach _ u v l p k => exact .attach k u v (b _ _ l) p
    exact .attach (widen ih (fun _ _ l => .inl l)) m z (.inr ⟨rfl,rfl⟩)
      (fun l u => free n J j i l u (by rintro rfl;contradiction))

/-- The implemented ascending deletion gives the path bill, and the hub
schedule is a certified competitor with the linear bill. -/
theorem rivals :
    let Q := base (n+1)
    let M := sale n d
    let D := (erase n d).table M
    ∃ s u, Q.traversal M.roots (order n) (sites n) = some s ∧
      Certified (fun i => Q.orbit (M.roots i)) Set.univ u ∧
      (run D s).2 = (n+1)*((d+2)*(d+2)) + (d+2) ∧
      (run D u).2 = (n+2)*(d+2) := by
  intro Q M D
  have a := ready n d
  let data := ((order n).map fun j => (j,Q.reach (M.roots j)))
  have ok (i t) : decide (i ∈ fibre data t) = true ↔ t ∈ Q.orbit (M.roots i) := by
    rw [decide_eq_true_eq]
    exact fibre_mem Q M.roots (order n) a.base.listed t i
  obtain ⟨s,u,e,c,f,g,h⟩ := lineStar D (fun i => Q.orbit (M.roots i))
    (fun i t => decide (i ∈ fibre data t)) (sites n) none (d+2) a.states ok (free n)
    (by exact counts n d none) (fun i ne => by dsimp [D,M];rw [counts];simp [ne])
    (leaves n) a.once
  have eq : labelsOf (leaves n ++ [none]) = Set.univ := by
    ext i;exact iff_true_intro (a.base.listed i)
  rw [eq] at f
  refine ⟨s,u,?_,f,?_,?_⟩
  · simp only [traversal,discover,counted_eq];exact e
  · rw [(Prim.attained D (survives n d) s c.unique).2,g]
    simp [leaves,lineCost]
  rw [(Prim.attained D (survives n d) u f.unique).2,h]
  simp [leaves]

/-- Actual planned count and original optimum, for arbitrarily many
labels and arbitrary independent colour multiplicity. -/
theorem saving :
    ∃ g, planned (erase n d) (base (n+1)) (sale n d) (order n) =
      some (some (g,0),(n+2)*(d+2)) ∧
      Allowed (erase n d) (base (n+1)) (sale n d) g := by
  have a := ready n d
  obtain ⟨s,u,e,c,_,b⟩ := rivals n d
  rw [(Prim.attained _ (survives n d) _ c.unique).2] at b
  have good : planned (erase n d) (base (n+1)) (sale n d) (order n) ≠ none := by
    rw [Ne,unsupported a,e];simp
  rw [simulation a] at good ⊢
  cases h : chosen (erase n d) (base (n+1)) (sale n d) (order n) with
  | none => simp [h] at good
  | some v =>
    have k := validChosen a h
    have top := (cheaper a h c).2.trans b.le
    have low := floorCost v k.unique (d+2) (d := (erase n d).table (sale n d)) (by
      intro i j ne
      rw [counts,counts]
      split_ifs with x y
      · exact (ne (x.trans y.symm)).elim
      · simp
      · simp
      exact Nat.le_mul_of_pos_right _ (by omega))
    rw [show nodes v = Finset.univ from Finset.eq_univ_of_forall k.allNodes,
      Finset.card_univ] at low
    simp only [Label,Root,RingFan.B,Fintype.card_option,Fintype.card_fin,Nat.succ_mul] at low
    have z : budget ((erase n d).table (sale n d)) v = (n+2)*(d+2) := by
      apply Nat.le_antisymm top
      simp only [Nat.succ_mul];omega
    rw [Option.map_some,(Prim.attained _ (survives n d) _ k.unique).2,z]
    cases f : (erase n d).purchase (sale n d) v with
    | none => exact ((refused k).mp f ⟨_,zero n d⟩).elim
    | some p =>
      obtain ⟨g,m⟩ := p
      obtain ⟨l,q,_⟩ := purchased k f
      have : m = 0 := by simpa [sale] using q
      rw [this]
      exact ⟨g,rfl,l⟩

/-- For any fixed label count and proposed factor, choose enough colours
to beat that factor in actual pair scans (rivals and saving). -/
theorem unbounded (k : ℕ) : ∃ d : ℕ,
    k * ((n+2)*(d+2)) < (n+1)*((d+2)*(d+2)) + (d+2) := by
  let x := k * (n+2)
  refine ⟨x,?_⟩
  rw [← Nat.mul_assoc k]
  have h : x * (x+2) ≤ (x+2)*(x+2) := Nat.mul_le_mul_right _ (by omega)
  have t : (x+2)*(x+2) ≤ (n+1)*((x+2)*(x+2)) := Nat.le_mul_of_pos_left _ (by omega)
  exact lt_of_le_of_lt (h.trans t) (Nat.lt_add_of_pos_right (by omega))

end Incidence.Stop.Budget
