module

public import CRT.Representations.Morphisms.JoinTree
public import CRT.Representations.Morphisms.PortRows

/-! # Consumer bags, forced values and the joint restriction difference -/

@[expose] public section
noncomputable section
namespace Incidence.RootedPorts
open Tables
variable {V W k : Type} [Field k] (P : RootedPorts V) (Q : RootedPorts W)

def bag (v : V) : Set V := insert v (Set.range (P.operand v))

/-- All entries in the bag must have the right arity and respect outputs.
A single assignment also handles parallel occurrences and self-ports. -/
structure Local (v : V) (x : V → W) : Prop where
  count : P.outputCount = Q.outputCount
  arity : ∀ u ∈ P.bag v, P.arity u = Q.arity (x u)
  output : ∀ j, P.output j ∈ P.bag v → Q.output (Fin.cast count j) = x (P.output j)
  operand : ∀ i, Q.operand (x v) (Fin.cast (arity v (Set.mem_insert _ _)) i) =
    x (P.operand v i)

def Allowed (v : V) (w : W) := ∃ x, Local P Q v x ∧ x v = w

def Extends (v : V) (w : W) := ∃ f : Substitution P Q, f.vertex v = w

theorem actual (f : Substitution P Q) (v : V) : Local P Q v f.vertex :=
  ⟨f.count,fun u _ => f.arity u,fun j _ => f.output j,f.operand v⟩

theorem allowed_of_extends (v : V) (w : W) (a : Extends P Q v w) : Allowed P Q v w := by
  obtain ⟨f,rfl⟩ := a
  exact ⟨_,actual P Q f v,rfl⟩

open scoped Classical in
def forced (v : V) (w : W) : V → W :=
  if h : Allowed P Q v w then h.choose else fun _ => w

theorem force_self (v : V) (w : W) : forced P Q v w v = w := by
  unfold forced
  split
  · rename_i h; exact h.choose_spec.2
  · rfl

theorem force_local {v : V} {w : W} (a : Allowed P Q v w) :
    Local P Q v (forced P Q v w) := by
  unfold forced
  rw [dite_eq_left a]
  exact a.choose_spec.1

theorem force_eq {v : V} {x : V → W} (a : Local P Q v x) (u : V) (h : u ∈ P.bag v) :
    forced P Q v (x v) u = x u := by
  have y := force_local P Q (show Allowed P Q v (x v) from ⟨x,a,rfl⟩)
  rcases h with rfl|⟨i,rfl⟩
  · exact force_self _ _ _ _
  · rw [← y.operand i,← a.operand i]
    have same (w z : W) (e : w = z) (l : P.arity v = Q.arity w)
        (r : P.arity v = Q.arity z) :
        Q.operand w (Fin.cast l i) = Q.operand z (Fin.cast r i) := by subst z; rfl
    exact same _ _ (force_self P Q v (x v)) _ _

abbrev Shared (i j : V) := ↥(P.bag i ∩ P.bag j) → W

def key (i j v : V) (w : W) : Shared P (W := W) i j :=
  fun u => forced P Q v w u

def Match (i j : V) (a b : W) := key P Q i j i a = key P Q i j j b

/-- A local certificate may discard choices, but each remaining choice
must have a partner on each incident edge in either direction. -/
structure Ready (edge : V → V → Prop) (E : V → W → Prop) : Prop where
  valid : ∀ v w, E v w → Allowed P Q v w
  partners : ∀ i j, edge i j →
    (∀ a, E i a → ∃ b, E j b ∧ Match P Q i j a b) ∧
    (∀ b, E j b → ∃ a, E i a ∧ Match P Q i j a b)

theorem actual_match (f : Substitution P Q) (i j : V) :
    Match P Q i j (f.vertex i) (f.vertex j) := by
  funext u
  exact (force_eq P Q (actual P Q f i) u u.property.1).trans
    (force_eq P Q (actual P Q f j) u u.property.2).symm

theorem ready_extends (edge : V → V → Prop) : Ready P Q edge (Extends P Q) := by
  refine ⟨allowed_of_extends P Q,fun i j _ => ⟨?_,?_⟩⟩
  · rintro _ ⟨f,rfl⟩
    exact ⟨_,⟨f,rfl⟩,actual_match P Q f i j⟩
  · rintro _ ⟨f,rfl⟩
    exact ⟨_,⟨f,rfl⟩,actual_match P Q f i j⟩

def family (E : V → W → Prop) : Cover V V W where
  bag := P.bag
  L v := Subtype (E v)
  read v a := forced P Q v a.val
  ident := by
    intro v a b h
    exact Subtype.ext (by simpa only [force_self] using h v (Set.mem_insert _ _))

def gap (i j : V) : Rows V W k →ₗ[k] (Shared P (W := W) i j →₀ k) :=
  (send (key P Q i j i)).comp (LinearMap.proj i) -
    (send (key P Q i j j)).comp (LinearMap.proj j)

theorem gap_iff (r : Rows V W k) (i j : V) :
    gap P Q i j r = 0 ↔ send (key P Q i j i) (r i) = send (key P Q i j j) (r j) :=
  sub_eq_zero

theorem gap_zero (m : Substitution P Q →₀ k) (i j : V) :
    gap P Q i j (rows P Q m) = 0 := by
  rw [gap_iff]
  change send _ (send (fun f : Substitution P Q => f.vertex i) m) =
    send _ (send (fun f : Substitution P Q => f.vertex j) m)
  rw [compose,compose]
  exact congrArg (fun g => send g m) (funext fun f => actual_match P Q f i j)

end Incidence.RootedPorts
