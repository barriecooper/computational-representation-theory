module

public import CRT.Representations.Feedback.BagWork

/-!
# Pair coverage forces one common bag

Start with helly for the attachment-order proof. Apply dense to any
valid traversal, even when it contains redundant or empty bags.
-/

@[expose] public section
namespace Incidence.Bags
open Join
variable {I B A : Type}

/-- If every pair of selected variables co-occurs, one bag contains
the entire selection. The attachment order need not be executable. -/
theorem helly {bag : B → Set I} {edge : B → B → Prop} {J : Set B}
    (tree : Tables.Tree bag edge J) (U : Set I)
    (pair : ∀ i ∈ U, ∀ j ∈ U, ∃ b ∈ J, i ∈ bag b ∧ j ∈ bag b) :
    ∃ b ∈ J, ∀ i ∈ U, i ∈ bag b := by
  induction tree with
  | root b =>
    refine ⟨b,rfl,fun i m => ?_⟩
    obtain ⟨a,e,h,_⟩ := pair i m i m
    exact (show a = b from e) ▸ h
  | @attach J a b _ old _ _ run ih =>
    by_cases h : ∀ i ∈ U, i ∈ bag b
    · exact ⟨b,.inl rfl,h⟩
    push Not at h
    obtain ⟨k,m,n⟩ := h
    have back (i) (u : i ∈ U) (v : i ∈ bag b) : i ∈ bag a := by
      obtain ⟨c,rfl|e,p,q⟩ := pair k m i u
      · exact (n p).elim
      exact run c e i q v
    have p : ∀ i ∈ U, ∀ j ∈ U, ∃ c ∈ J, i ∈ bag c ∧ j ∈ bag c := by
      intro i u j v
      obtain ⟨c,rfl|e,g,f⟩ := pair i u j v
      · exact ⟨a,old,back i u g,back j v f⟩
      exact ⟨c,e,g,f⟩
    obtain ⟨c,e,f⟩ := ih p
    exact ⟨c,.inr e,f⟩

variable [DecidableEq I] [Inhabited A]

/-- A binary domain at every variable doubles the unfiltered list
at each position, regardless of the later compatibility tests. -/
theorem binaryTuples (p : Problem I A) (h : ∀ i, (p.domain i).length = 2) (xs : List I) :
    (tuples p xs).length = 2^xs.length := by
  induction xs with
  | nil => simp [tuples]
  | cons i xs ih =>
    have k (ys : List A) :
        (ys.flatMap fun a => (tuples p xs).map fun x => Function.update x i a).length =
        ys.length * (tuples p xs).length := by
      induction ys with
      | nil => simp
      | cons a ys u => simp [u,Nat.succ_mul,Nat.add_comm]
    rw [tuples,k,h,ih,List.length_cons,pow_succ,mul_comm]

/-- A clique on all variables requires full width and a full raw
product somewhere on the actual traversal. -/
theorem dense [Fintype I] [DecidableEq B] {p : Problem I A} {l : Layout I B} {w : ℕ}
    (v : Valid p l w) (e : ∀ i j, i ≠ j → p.active i j = true)
    (h : ∀ i, (p.domain i).length = 2) :
    Fintype.card I ≤ w+1 ∧ ∃ b ∈ nodes l.shape,
      (tuples p (l.bag b)).length = 2^Fintype.card I := by
  obtain ⟨b,_,m⟩ := helly v.running Set.univ (by
    intro i _ j _
    by_cases a : i = j
    · subst j; exact ⟨_,trivial,v.owns i,v.owns i⟩
    obtain ⟨b,u,z⟩ := v.covers i j (e i j a)
    exact ⟨b,trivial,u,z⟩)
  have k : (l.bag b).toFinset = Finset.univ := by
    ext i
    exact iff_of_true (List.mem_toFinset.mpr (m i trivial)) (Finset.mem_univ _)
  have f := congrArg Finset.card k
  rw [List.toFinset_card_of_nodup (v.simple _),Finset.card_univ] at f
  exact ⟨f.ge.trans (v.width _),b,v.all b,by rw [binaryTuples p h,f]⟩

end Incidence.Bags
