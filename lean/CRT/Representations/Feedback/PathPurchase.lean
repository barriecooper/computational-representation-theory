module

public import CRT.Representations.Feedback.ForcedPath

/-!
# Predicting the actual path run

In ascending order the first off-diagonal proposal succeeds on every
nonsingleton suffix. Use forecast for exact recognition work and win
for the returned function. The last singleton contributes one skip.
-/

@[expose] public section
namespace Incidence.SharedPath
open ChargedRunner Ears Join
variable {n : ℕ}

private theorem first (x y : V n) (d : x.val+1 = y.val) (xs : List (V n))
    (ord : ∀ l ∈ xs, x.val ≤ l.val) :
    Ear (fun i => (base n).orbit (.inl i)) (labelsOf xs) x y := by
  intro l m ne t a b
  have z := ord l m
  rw [region] at a b ⊢
  rcases t with i|i|k <;> simp [accepts] at a b ⊢
  · grind
  simp only [Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] at a b ne ⊢
  have q : l.val ≠ x.val := fun h => ne (Fin.ext h)
  omega

private theorem suffix (b : V n → Base n → Bool)
    (ok : ∀ i t, b i t = true ↔ t ∈ (base n).orbit (.inl i))
    (m a : ℕ) (len : a+m = n+2) :
    let z := peel b (states n) (m+1) ((ids n).drop a)
    z.2 = 2*m+1 ∧ rebuild z.1 ≠ none := by
  induction m generalizing a with
  | zero =>
    have h : ((ids n).drop a).length = 1 := by simp [ids]; omega
    obtain ⟨x,e⟩ := List.length_eq_one_iff.mp h
    rw [e]
    simp [peel,pairs,seek,Ears.accepts,rebuild]
  | succ m ih =>
    let x : V n := ⟨a,by omega⟩
    let y : V n := ⟨a+1,by omega⟩
    let ys := (ids n).drop (a+2)
    have e : (ids n).drop a = x::y::ys := by
      rw [List.drop_eq_getElem_cons (by simp [ids]; omega : a < (ids n).length),
        List.drop_eq_getElem_cons (by simp [ids]; omega : a+1 < (ids n).length)]
      simp [ids,x,y,ys]
    have r : (ids n).drop (a+1) = y::ys := by
      rw [List.drop_eq_getElem_cons (by simp [ids]; omega : a+1 < (ids n).length)]
      simp [ids,y,ys]
    have nd : ((ids n).drop a).Nodup := (List.nodup_finRange (n+3)).drop
    change ((ids n).drop a).Nodup at nd
    rw [e] at nd
    have ord (l) (u : l ∈ x::y::ys) : x.val ≤ l.val := by
      rw [← e] at u
      obtain ⟨k,h,rfl⟩ := List.mem_iff_getElem.mp u
      simp [ids,x]
    have g : Ears.accepts b (states n) (x::y::ys) (x,y) = true :=
      (accept_iff b _ listed ok _ _ _).mpr ⟨by simp [x,y,Fin.ext_iff],first x y rfl _ ord⟩
    have test : seek (Ears.accepts b (states n) (x::y::ys)) (pairs (x::y::ys)) =
        (some (x,y),2) := by
      have f : Ears.accepts b (states n) (x::y::ys) (x,x) = false := by simp [Ears.accepts]
      simp only [pairs,List.flatMap_cons,List.map_cons,List.cons_append,seek,f,g,
        Bool.false_eq_true,ite_false,ite_true]
    have tail : rest (x::y::ys) x = y::ys := by
      simp only [rest,List.filter_cons,ne_eq,not_true_eq_false,decide_false,
        Bool.false_eq_true,ite_false]
      have h : (y::ys).filter (fun l => decide (l ≠ x)) = y::ys := by
        apply List.filter_eq_self.mpr
        intro l p
        exact decide_eq_true (by rintro rfl; exact (List.nodup_cons.mp nd).1 p)
      simpa only [List.filter_cons] using h
    have k := ih (a+1) (by omega)
    rw [r] at k
    rw [e,peel,test]
    simp only [tail,rebuild,Option.map_eq_none_iff,ne_eq] at *
    exact ⟨by omega,k.2⟩

/-- Exactly two attempts per deletion plus the terminal diagonal. -/
theorem forecast (n : ℕ) :
    ((base n).discover (market n).roots (ids n) (states n)).2.2 = 2*(n+2)+1 ∧
    (base n).traversal (market n).roots (ids n) (states n) ≠ none := by
  let b := fun i t => decide (i ∈ fibre ((ids n).map fun j =>
    (j,(base n).reach ((market n).roots j))) t)
  have ok (i t) : b i t = true ↔ t ∈ (base n).orbit (.inl i) := by
    rw [show b i t = _ from rfl,decide_eq_true_eq,
      fibre_mem _ _ _ (ready n).base.listed]
    rfl
  have k := suffix b ok (n+2) 0 (by omega)
  simp only [traversal,discover,counted_eq,recognise,show (ids n).length = n+3 by simp [ids]]
  simpa only [List.drop_zero] using k

/-- A returned traversal uses exactly the path up to orientation and
at most four concrete pair tests per gap in aggregate. -/
theorem returned {s : Shape (V n)}
    (e : (base n).traversal (market n).roots (ids n) (states n) = some s) :
    Forced (linksOf s) ∧
    (∀ i j, linksOf s i j = true → i.val+1 = j.val ∨ j.val+1 = i.val) ∧
    (run ((lift n).table (market n)) s).2 ≤ (n+2)*4 := by
  have c := (base n).discovered _ _ _ (ready n).once (ready n).base.listed (listed) e
  have a : Schedule (V n) Set.univ (fun i j => linksOf s i j = true) := by
    rw [linksOf_eq]; exact c.exactLinks
  have f := forced ((exact_iff _ _ _ a).mpr (by rw [linksOf_eq]; exact c.running))
  refine ⟨f,pathOnly a f,?_⟩
  simpa [ids] using purchaseScans (ready n) e 2 (by simp [market])

/-- All false is the unique free section and is actually returned. -/
theorem win (n : ℕ) :
    automatic (lift n) (base n) (market n) (ids n) (states n) =
      some (some ((fun t => (t,false)),0)) := by
  cases e : automatic (lift n) (base n) (market n) (ids n) (states n) with
  | none => exact ((forecast n).2 (Option.map_eq_none_iff.mp e)).elim
  | some o =>
    cases o with
    | none => exact (((noSection (ready n)).mp e).2 ⟨_,constant n false⟩).elim
    | some z =>
      obtain ⟨g,m⟩ := z
      obtain ⟨h,d,p⟩ := cheapest (ready n) e
      have free := p _ (constant n false)
      simp [market] at free
      have eq : g = fun t => (t,false) := by
        funext t
        refine Prod.ext (h.1.1 t) ?_
        have zero := d.symm.trans free
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)] at zero
        have u := (Nat.add_eq_zero_iff.mp zero).1
        cases z : (g t).2 <;> simp [market,z] at u ⊢
      rw [eq,free]

end Incidence.SharedPath
