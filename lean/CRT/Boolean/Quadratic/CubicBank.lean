module

public import CRT.Boolean.Quadratic.PairFrontier

/-! # Sharing nine binary products across two cubic blocks

`recipe` gives three banks, shared, first only and second only.
It pairs up columns with arbitrary linear inputs and pays five for
a possible leftover. The two-column formulas mix both copies.
-/

@[expose] public section
namespace Incidence.BooleanQuadratic.Pairs.Triples
open Module Submodule
variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- One three-bit dot product on six linear observations. -/
def dot (r : Fin 6 → Dual F V) : V → F :=
  ⇑(r 0)*⇑(r 3) + ⇑(r 1)*⇑(r 4) + ⇑(r 2)*⇑(r 5)

/-- Dot product after sending the right triple (a,b,c) to (c,a+c,b). -/
def twist (r : Fin 6 → Dual F V) : V → F :=
  ⇑(r 0)*⇑(r 5) + ⇑(r 1)*⇑(r 3 + r 5) + ⇑(r 2)*⇑(r 4)

private def Paid (u : V → F) (m : ℕ) := Quad u ∧ cost u ≤ m

private theorem gate (x y : Dual F V) : Paid (⇑x * ⇑y) 1 := by
  refine ⟨quad_mul x y,covered (quad_mul x y) (Wedges.cons .nil x y) ?_⟩
  rw [pol_mul]
  exact mem_sup_right (mem_span_singleton_self _)

private theorem Paid.add {u v : V → F} {m n : ℕ} (x : Paid u m) (y : Paid v n) :
    Paid (u+v) (m+n) :=
  ⟨x.1.add y.1,(triangle x.1 y.1 (x.1.add y.1) (map_add _ _ _)).trans
    (Nat.add_le_add x.2 y.2)⟩

private def Banks (u v : V → F) (k : ℕ) :=
  ∃ g l r : V → F, ∃ m n p, Paid g m ∧ Paid l n ∧ Paid r p ∧
    m+n+p = k ∧ u = g+l ∧ v = g+r

private theorem Banks.add {u v x y : V → F} {m n : ℕ}
    (a : Banks u v m) (b : Banks x y n) : Banks (u+x) (v+y) (m+n) := by
  obtain ⟨_,_,_,_,_,_,g,l,r,e,rfl,rfl⟩ := a
  obtain ⟨_,_,_,_,_,_,h,i,j,d,rfl,rfl⟩ := b
  exact ⟨_,_,_,_,_,_,g.add h,l.add i,r.add j,by omega,add_add_add_comm ..,add_add_add_comm ..⟩

private theorem single (r : Fin 6 → Dual F V) : Banks (dot r) (twist r) 5 := by
  refine ⟨_,_,_,_,_,_,gate (r 0) (r 3),
    (gate (r 1) (r 4)).add (gate (r 2) (r 5)),
    (gate (r 2) (r 4)).add (gate (r 0+r 1) (r 3+r 5)),rfl,add_assoc ..,?_⟩
  funext x
  simp [twist]
  ring_nf
  simp [show (2:F) = 0 by decide]

private theorem double (r t : Fin 6 → Dual F V) :
    Banks (dot r + dot t) (twist r + twist t) 9 := by
  refine ⟨_,_,_,_,_,_,
    ((gate (r 0) (r 3+t 4)).add (gate (t 0) (t 3))).add (gate (r 1+r 2+t 2) (r 4)),
    ((gate (r 2) (r 4+r 5)).add (gate (t 2) (r 4+t 5))).add (gate (r 0+t 1) (t 4)),
    ((gate (r 0+r 1) (r 3+r 5+t 4)).add (gate (r 1+t 2) (r 4+t 4))).add
      (gate (t 0+t 1) (t 3+t 5)),rfl,?_,?_⟩ <;>
    funext x <;> simp [dot,twist] <;> ring_nf <;> simp [show (2:F) = 0 by decide]

private theorem assemble {I : Type} (r : I → Fin 6 → Dual F V) (s : Finset I) :
    Banks (∑ i ∈ s, dot (r i)) (∑ i ∈ s, twist (r i)) ((9*s.card+1)/2) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases Finset.eq_empty_or_nonempty s with rfl|⟨x,hx⟩
    · have a : Quad (0 : V → F) := by rw [quad_iff]; simp
      have z : Paid (0 : V → F) 0 := ⟨a,covered a .nil (by simp)⟩
      simp only [Finset.sum_empty]
      exact ⟨_,_,_,_,_,_,z,z,z,by simp,(zero_add _).symm,(zero_add _).symm⟩
    let t := s.erase x
    have h : x ∉ t := Finset.notMem_erase _ _
    have eq : s = insert x t := (Finset.insert_erase hx).symm
    rw [eq] at ih ⊢
    rcases Finset.eq_empty_or_nonempty t with empty|⟨y,hy⟩
    · simpa [empty] using single (r x)
    let u := t.erase y
    have sub : u ⊂ insert x t :=
      ⟨(Finset.erase_subset _ _).trans (Finset.subset_insert _ _),fun k => h
        (Finset.mem_of_mem_erase (k (Finset.mem_insert_self _ _)))⟩
    have e := (double (r x) (r y)).add (ih u sub)
    have ct : t.card = u.card+1 := (Finset.card_erase_add_one hy).symm
    rw [Finset.card_insert_of_notMem h,Finset.sum_insert h,Finset.sum_insert h,
      ← Finset.add_sum_erase t _ hy,← Finset.add_sum_erase t (fun i => twist (r i)) hy,
      ← add_assoc,← add_assoc,show (9*(t.card+1)+1)/2 = 9+(9*u.card+1)/2 by omega]
    exact e

/-- For arbitrary column rows, the shared part and the two remainders
have total scalar price at most the rounded half-perimeter for full rank. -/
theorem recipe {I : Type} (r : I → Fin 6 → Dual F V) (s : Finset I) :
    let u := ∑ i ∈ s, dot (r i)
    let v := ∑ i ∈ s, twist (r i)
    Quad u ∧ Quad v ∧ Computes true (pair u v) ((9*s.card+1)/2) := by
  dsimp only
  obtain ⟨g,l,r,m,n,p,i,j,k,d,e,f⟩ := assemble r s
  rw [e,f]
  have a := i.1.add j.1
  have b := i.1.add k.1
  refine ⟨a,b,(budget a b _).mpr ⟨g,i.1,?_⟩⟩
  rw [add_right_comm g,twice,zero_add,add_right_comm g,twice,zero_add]
  exact d ▸ Nat.add_le_add (Nat.add_le_add i.2 j.2) k.2

end Incidence.BooleanQuadratic.Pairs.Triples
