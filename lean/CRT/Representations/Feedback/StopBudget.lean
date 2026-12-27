module

public import CRT.Representations.Feedback.EarBudget
public import CRT.Representations.Feedback.StopWidth

/-!
# A single cheap pin changes the optimal schedule
Every concrete transition erases the colour. The last root has one
candidate and each earlier root has d+2. All tariffs are zero.
-/

@[expose] public section
namespace Incidence.Stop.Budget
open ChargedRunner Join Ears
variable (n d : ℕ)

/-- At least three labels, with the hub last. -/
abbrev Label (n : ℕ) := Root (n+1)

/-- Base states including the stop. -/
abbrev Site (n : ℕ) := Option (Label n)

/-- Independent colours at each nonterminal site. -/
abbrev Point (n d : ℕ) := Site n × Fin (d+2)

/-- All legal steps cost one and land on the same representative. -/
def erase : ChargedRunner (Point n d) Unit (Site n) ℕ where
  see := Prod.fst
  step x _ := x.1.map fun _ => (1,(none,0))

/-- Ascending leaves. -/
def leaves : List (Label n) := (List.finRange (n+2)).map some

/-- The singleton domain comes last. -/
def order := leaves n ++ [none]

/-- Full base enumeration. -/
def sites := none :: (order n).map some

/-- Explicit market including all concrete states, even unused terminal colours. -/
def sale : Market (Label n) (Point n d) (Site n) :=
  ⟨Prod.fst,fun _ => true,some,fun i => if i = none then [(some i,0)]
    else (List.finRange (d+2)).map (fun c => (some i,c)),
    sites n ×ˢ List.finRange (d+2),fun t => t.getD none,fun _ => 0⟩

/-- Coverage, exact projection, legality and distinct label enumeration. -/
theorem ready : Ready (erase n d) (base (n+1)) (sale n d) (order n) (sites n) := by
  have all (i : Label n) : i ∈ order n := by cases i <;> simp [order,leaves]
  have full (t : Site n) : t ∈ sites n := by cases t <;> simp [sites,all]
  refine ⟨⟨⟨fun _ => rfl,by rintro ⟨_|_,_⟩ _ <;> rfl⟩,?_,all,?_,
    fun _ _ _ _ _ => .inr rfl⟩,?_,full⟩
  · rintro ⟨t,c⟩; simp [sale,full]
  · rintro (_|i)
    · exact ⟨[()],1,rfl⟩
    exact self _
  simp [order,leaves,List.nodup_append]
  exact (List.nodup_finRange _).map (Option.some_injective _)

/-- An admissible zero bill, witnessed by the all-zero section. -/
theorem zero : Allowed (erase n d) (base (n+1)) (sale n d) (fun t => (t,0)) := by
  refine ⟨⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,?_⟩,?_⟩
  · rintro (_|i) _ <;> rfl
  intro i
  cases i <;> simp [sale]

private theorem reach (i : Label n) (c : Fin (d+2)) (z : Point n d)
    (h : z ∈ (erase n d).orbit (some i,c)) : z = (none,0) ∨ z = (some i,c) := by
  obtain ⟨w,k,h⟩ := h
  rcases w with _|⟨a,_|⟨b,w⟩⟩ <;> simp [follow,erase] at h <;> simp [← h.2]

private theorem pass (i j : Label n) (c e : Fin (d+2)) (h : i = j → c = e) :
    (erase n d).CompatibleStarts (sale n d).project (some i,c) (some j,e) := by
  intro x u y v p
  rcases reach n d i c x u with rfl|rfl <;> rcases reach n d j e y v with rfl|rfl <;>
    simp [sale] at p ⊢
  exact ⟨p,h p⟩

/-- Domain order and all distinct representatives survive filtering. -/
theorem rows (i : Label n) :
    ((erase n d).table (sale n d)).rows i = (sale n d).candidates i := by
  apply List.filter_eq_self.mpr
  intro x h
  have m : x.1 = some i := by
    simp only [sale] at h
    split at h <;> simp at h
    · rw [h]
    obtain ⟨_,rfl⟩ := h
    rfl
  obtain ⟨_,c⟩ := x
  dsimp at m
  subst_vars
  simp [compatible_iff,sale]
  exact pass n d i i c c (fun _ => rfl)

/-- The large lists consist of genuinely different representatives. -/
theorem distinctRows (i : Label n) :
    (((erase n d).table (sale n d)).rows i).Nodup := by
  rw [rows]
  cases i with
  | none => simp [sale]
  | some j =>
    simp only [sale,reduceCtorEq,↓reduceIte]
    exact (List.nodup_finRange _).map (fun _ _ e => (Prod.mk.inj e).2)

/-- Exactly the desired counts. -/
theorem counts (i : Label n) :
    (((erase n d).table (sale n d)).rows i).length = if i = none then 1 else d+2 := by
  rw [rows]
  cases i <;> simp [sale]

/-- All distinct-label pairs pass, despite the independent colours. -/
theorem survives : Prim.Unpruned ((erase n d).table (sale n d)) := by
  refine ⟨fun i => by rw [counts];split <;> omega,?_⟩
  intro i j ne x u y v
  have fst (l : Label n) (z) (m : z ∈ ((erase n d).table (sale n d)).rows l) :
      z.1 = some l := by
    have a := (List.mem_filter.mp m).2
    simp only [Bool.and_eq_true,decide_eq_true_eq] at a
    exact a.1.1
  have a := fst _ _ u
  have b := fst _ _ v
  obtain ⟨_,c⟩ := x
  obtain ⟨_,e⟩ := y
  dsimp at a b
  subst_vars
  exact ((erase n d).compatible_iff _ _ _).mpr (pass n d i j c e (fun h => (ne h).elim))

end Incidence.Stop.Budget
