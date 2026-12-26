module

public import CRT.Representations.Feedback.RingMarket

/-!
# Parity obstruction for complete cyclic designs

The forced left endpoint identifies a terminal colour with its root
colour. The right endpoint propagates the choice around the ring.
The two values of the first colour give all solutions exactly when
the last edge closes. The zero-twist tariff breaks this tie uniquely.
-/

@[expose] public section
namespace Incidence.RingFan
open ChargedRunner
variable {n : ℕ} (tw : ℕ → Bool)

/-- XOR of the first k local twists. -/
def parity : ℕ → Bool
  | 0 => false
  | k+1 => parity k ^^ tw k

/-- The representative forced at every position from the first bit. -/
def paint (n : ℕ) (b : Bool) (t : Base n) : State n :=
  (t,b ^^ parity tw t.1.val)

/-- First bits give distinct assignments, regardless of closure. -/
theorem initial (n : ℕ) (b : Bool) : (paint tw n b (0,false)).2 = b := by
  simp [paint,parity]

/-- Each individual neighbour equation has support in either direction. -/
theorem support (k : ℕ) (b : Bool) :
    (∃ c, c = (b ^^ tw k)) ∧ (∃ c, b = (c ^^ tw k)) := by
  exact ⟨⟨_,rfl⟩,⟨b ^^ tw k,by cases b <;> cases tw k <;> rfl⟩⟩

private theorem transport (g : Base n → State n)
    (h : Allowed (lift n tw) (base n) (market n) g) (i : V n) (l : Bool) :
    (g (if l then nextV i else i,true)).2 =
      if l then (g (i,false)).2 ^^ tw i.val else (g (i,false)).2 := by
  have e := h.1.2.2.2 (i,false) l
  have a : (g (i,false)).1 = (i,false) := h.1.1 _
  simp [base,lift,a] at e
  exact congrArg Prod.snd e.symm

private theorem forced (g : Base n → State n)
    (h : Allowed (lift n tw) (base n) (market n) g) (i : V n) :
    (g (i,false)).2 = ((g (0,false)).2 ^^ parity tw i.val) := by
  obtain ⟨k,d⟩ := i
  induction k with
  | zero => simp [parity]
  | succ k ih =>
    let j : V n := ⟨k,by omega⟩
    have e : nextV j = ⟨k+1,d⟩ := by simp [nextV,j,d]
    have a := transport tw g h j true
    have b := transport tw g h ⟨k+1,d⟩ false
    simp only [ite_true,Bool.false_eq_true,ite_false,e] at a b
    rw [← b,a]
    change ((g (⟨k,_⟩,false)).2 ^^ tw k) = ((g (0,false)).2 ^^ parity tw (k+1))
    rw [ih,parity,Bool.xor_assoc]

/-- Exact classification over the original permitted sections. -/
theorem classification (g : Base n → State n) :
    Allowed (lift n tw) (base n) (market n) g ↔
      parity tw (n+3) = false ∧ ∃ b, g = paint tw n b := by
  constructor
  · intro h
    let b := (g (0,false)).2
    have eq : g = paint tw n b := by
      funext t
      refine Prod.ext (show (g t).1 = t from h.1.1 t) ?_
      obtain ⟨i,l⟩ := t
      cases l
      · exact forced tw g h i
      exact (transport tw g h i false).trans (forced tw g h i)
    refine ⟨?_,b,eq⟩
    let j : V n := ⟨n+2,by omega⟩
    have a := transport tw g h j true
    rw [show nextV j = 0 by simp [j,nextV],eq] at a
    change (b ^^ false) = ((b ^^ parity tw (n+2)) ^^ tw (n+2)) at a
    rw [Bool.xor_assoc,← parity.eq_2] at a
    exact (show ∀ x y : Bool, (x ^^ false) = (x ^^ y) → y = false by decide) b _ a
  rintro ⟨h,b,rfl⟩
  have step (i : V n) :
      parity tw (nextV i).val = (parity tw i.val ^^ tw i.val) := by
    unfold nextV
    split
    · rfl
    change parity tw 0 = parity tw (i.val+1)
    rw [show i.val+1 = n+3 by omega,h]
    rfl
  refine ⟨⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,?_⟩,?_⟩
  · rintro ⟨i,k⟩ l
    cases k <;> cases l <;> simp [paint,lift,base,step]
  intro i
  cases z : (b ^^ parity tw i.val) <;> simp only [market,paint,z,List.mem_cons] <;> simp

/-- Odd total twist is exactly refusal, including all eligibility and charge laws. -/
theorem odd (n : ℕ) :
    purchase n tw = none ↔ parity tw (n+3) = true := by
  rw [refusal]
  constructor
  · intro h
    cases e : parity tw (n+3) with
    | true => rfl
    | false => exact (h ⟨_,(classification tw _).mpr ⟨e,false,rfl⟩⟩).elim
  rintro e ⟨g,h⟩
  have := ((classification tw g).mp h).1
  simp [this] at e

private theorem plain (k : ℕ) : parity (fun _ => false) k = false := by
  induction k <;> simp_all [parity]

/-- With no twists the executable result is the unique zero-price section. -/
theorem untwisted (n : ℕ) :
    purchase n (fun _ => false) = some (paint (fun _ => false) n false,0) := by
  let tw := fun _ : ℕ => false
  have a : Allowed (lift n tw) (base n) (market n) (paint tw n false) :=
    (classification tw _).mpr ⟨plain _,false,rfl⟩
  cases e : purchase n (fun _ => false) with
  | none => exact ((refusal _ _).mp e ⟨_,a⟩).elim
  | some p =>
    obtain ⟨g,m⟩ := p
    obtain ⟨h,c,d⟩ := result _ e
    have z := d _ a
    simp [market,paint,tw,plain] at z
    obtain ⟨b,rfl⟩ := ((classification _ _).mp h).2
    cases b
    · simp [z]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((0,false) : Base n))] at c
    have f : (market n).weight (paint (fun _ => false) n true (0,false)) = 1 := rfl
    omega

end Incidence.RingFan
