module

public import CRT.Representations.Morphisms.PortPrune

/-! # Singleton separators recover the individual port criterion -/

@[expose] public section
noncomputable section
namespace Incidence.RootedPorts
open Tables
variable {V W k : Type} [Field k] (P : RootedPorts V) (Q : RootedPorts W)

def Uniform (r : Rows V W k) := ∀ i j, mass (r i) = mass (r j)
def Intertwines (r : Rows V W k) :=
  ∀ n (x : W → k), operator r (port Q n x) = port P n (operator r x)

structure Tested (r : Rows V W k) : Prop where
  support : Supported (Extends P Q) r
  uniform : Uniform r
  commute : Intertwines P Q r

theorem tested (r : Rows V W k) (h : InSpan P Q (operator r)) : Tested P Q r := by
  refine ⟨?_,?_,span_port h⟩ <;> obtain ⟨m,rfl⟩ := (span_iff r).mp h
  · exact rows_extend m
  · exact fun i j => (rows_mass m i).trans (rows_mass m j).symm

open Finsupp in
theorem port_row (r : Rows V W k) (v : V) (x : W → k) :
    operator r x v = linearCombination k x (r v) := by
  simp [operator,linearCombination_apply,Finsupp.sum,LinearMap.sum_apply]

theorem one_row (r : Rows V W k) (v : V) :
    operator r (fun _ => 1) v = mass (r v) := port_row _ _ _

theorem evaluate_send {A B : Type} (f : A → B) (m : A →₀ k) (x : B → k) :
    Finsupp.linearCombination k x (send f m) = Finsupp.linearCombination k (x ∘ f) m := by
  suffices a : (Finsupp.linearCombination k x).comp (send f) =
      Finsupp.linearCombination k (x ∘ f) from DFunLike.congr_fun a m
  apply Finsupp.lhom_ext
  intro v c
  simp [send]

theorem separate_weights {A : Type} {m n : A →₀ k}
    (e : ∀ x : A → k, Finsupp.linearCombination k x m = Finsupp.linearCombination k x n) :
    m = n := by
  classical
  ext v
  have a (z : A →₀ k) : Finsupp.linearCombination k (Pi.single v 1 : A → k) z = z v := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp
    | single i c =>
      by_cases h : i = v
      · subst i; simp
      · simp [h,Ne.symm h]
  exact (a m).symm.trans ((e _).trans (a n))

theorem marginal {r : Rows V W k} (h : Tested P Q r) (i u : V) (a : u ∈ P.bag i) :
    send (fun w => forced P Q i w u) (r i) = r u := by
  apply separate_weights
  intro x
  rw [evaluate_send,← port_row r u x]
  rcases a with rfl|⟨j,rfl⟩
  · simp [Function.comp_def,force_self,port_row]
  have b := congrFun (h.commute j.val x) i
  have c : port P j.val (operator r x) i = operator r x (P.operand i j) := by
    simp [port,j.isLt]
  rw [← c,← b,port_row,Finsupp.linearCombination_apply,Finsupp.linearCombination_apply,
    Finsupp.sum,Finsupp.sum]
  apply Finset.sum_congr rfl
  intro w m
  obtain ⟨f,rfl⟩ := h.support i w (Finsupp.mem_support_iff.mp m)
  have y : j.val < Q.arity (f.vertex i) := by rw [← f.arity]; exact j.isLt
  have t := force_eq P Q (actual P Q f i) (P.operand i j) (.inr ⟨j,rfl⟩)
  simp only [Function.comp_apply,t]
  change _ = _ • (if z : j.val < Q.arity (f.vertex i) then x (Q.operand _ ⟨_,z⟩) else 0)
  rw [dite_eq_left y]
  exact congrArg (fun w => _ • x w) (f.operand i j).symm

theorem small_gap {r : Rows V W k} (h : Tested P Q r) (i j : V)
    (a : (P.bag i ∩ P.bag j).Subsingleton) : gap P Q i j r = 0 := by
  rw [gap_iff]
  by_cases b : (P.bag i ∩ P.bag j).Nonempty
  · obtain ⟨v,m⟩ := b
    let ev := fun t : Shared P (W := W) i j => t ⟨v,m⟩
    have inj : Function.Injective ev := by
      intro s t e
      funext u
      rw [show u = ⟨v,m⟩ from Subtype.ext (a u.property m)]
      exact e
    apply injective inj
    rw [compose,compose]
    exact (marginal P Q h i v m.1).trans (marginal P Q h j v m.2).symm
  · let t : Shared P (W := W) i j := fun v => (b ⟨_,v.property⟩).elim
    have e (l : V) : key P Q i j l = fun _ => t := by
      funext w v
      exact (b ⟨_,v.property⟩).elim
    rw [e,e,constant,constant,h.uniform i j]

theorem singleton_iff (e : P.outputCount = Q.outputCount) {edge : V → V → Prop}
    (t : Tree P.bag edge Set.univ)
    (a : ∀ i j, edge i j → (P.bag i ∩ P.bag j).Subsingleton) (r : Rows V W k) :
    InSpan P Q (operator r) ↔ Tested P Q r :=
  ⟨tested P Q r,fun h => (image_iff P Q e t r).mpr
    ⟨h.support,fun i j l => small_gap P Q h i j (a i j l)⟩⟩

end Incidence.RootedPorts
