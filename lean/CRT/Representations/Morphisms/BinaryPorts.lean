module

public import CRT.Representations.Morphisms.BooleanChart
public import CRT.Representations.Morphisms.PortDefect

/-! # Binary hard constraints as actual ordered substitutions -/

@[expose] public section
noncomputable section
namespace Incidence.RootedPorts.BinaryPorts
open Tables
open scoped Classical
variable {V I : Type} (p : I → V × V) (R : Set BitPair)

def layer {X J : Type} (a : J → X × X) : RootedPorts (X ⊕ J) where
  arity := Sum.elim (fun _ => 0) (fun _ => 2)
  operand v n := match v with
    | .inl x => .inl x
    | .inr j => .inl (if n.val = 0 then (a j).1 else (a j).2)
  outputCount := 0
  output := Fin.elim0

abbrev target := layer (Subtype.val : R → BitPair)
def system : Binary V I := ⟨p,fun _ => R⟩
abbrev Sol := (system p R).solutions
abbrev Arrow := Substitution (layer p) (target R)

def assign (s : Sol p R) : Arrow p R where
  vertex := Sum.map s.val (fun i => ⟨_,s.property i⟩)
  arity v := by cases v <;> rfl
  operand := by
    rintro (v|i) n
    · exact Fin.elim0 n
    change Fin 2 at n
    by_cases h : n.val = 0 <;> simp [target,layer,h,system]
  count := rfl
  output j := Fin.elim0 j

def read (f : Arrow p R) (v : V) : Bool := (f.vertex (.inl v)).elim id (fun _ => false)

theorem leaf (f : Arrow p R) (v : V) :
    f.vertex (.inl v) = .inl (read p R f v) := by
  have h := f.arity (.inl v)
  unfold read
  cases e : f.vertex (.inl v) with
  | inl => rfl
  | inr => rw [e] at h; contradiction

theorem at_gate {w : Bool ⊕ R} {a : R} (e : w = .inr a)
    (n : ℕ) (h : n < (target R).arity w) :
    (target R).operand w ⟨n,h⟩ = .inl (if n = 0 then a.val.1 else a.val.2) := by
  subst w
  rfl

theorem gate (f : Arrow p R) (i : I) :
    ∃ a : R, f.vertex (.inr i) = .inr a ∧
      a.val = (read p R f (p i).1,read p R f (p i).2) := by
  have h := f.arity (.inr i)
  cases e : f.vertex (.inr i) with
  | inl => rw [e] at h; contradiction
  | inr a =>
    refine ⟨a,rfl,Prod.ext ?_ ?_⟩
    · have t := f.operand (.inr i) (0 : Fin 2)
      change (target R).operand _ ⟨0,_⟩ = f.vertex (.inl (p i).1) at t
      rw [leaf,at_gate R e] at t
      exact Sum.inl.inj t
    · have t := f.operand (.inr i) (1 : Fin 2)
      change (target R).operand _ ⟨1,_⟩ = f.vertex (.inl (p i).2) at t
      rw [leaf,at_gate R e] at t
      exact Sum.inl.inj t

def decode (f : Arrow p R) : Sol p R :=
  ⟨read p R f,fun i => by
    obtain ⟨a,_,e⟩ := gate p R f i
    exact e ▸ a.property⟩

theorem decode_assign (s : Sol p R) : decode p R (assign p R s) = s := rfl

theorem assign_decode (f : Arrow p R) : assign p R (decode p R f) = f := by
  have e : (assign p R (decode p R f)).vertex = f.vertex := by
    funext v
    cases v with
    | inl v => exact (leaf p R f v).symm
    | inr i =>
      obtain ⟨a,h,t⟩ := gate p R f i
      exact (congrArg Sum.inr (Subtype.ext t.symm)).trans h.symm
  generalize assign p R (decode p R f) = g at *
  cases f
  cases g
  cases e
  rfl

def scopes : V ⊕ I → V × V := Sum.elim (fun v => (v,v)) p

def label : Bool ⊕ R → BitPair := Sum.elim (fun b => (b,b)) Subtype.val

def put (v : V ⊕ I) (a : BitPair) : Bool ⊕ R :=
  match v with
  | .inl _ => .inl a.1
  | .inr _ => if h : a ∈ R then .inr ⟨a,h⟩ else .inl false

variable {k : Type} [Field k]

def tables (r : Rows (V ⊕ I) (Bool ⊕ R) k) := fun v => send (label R) (r v)

def Shaped (r : Rows (V ⊕ I) (Bool ⊕ R) k) :=
  ∀ v, send (put R v) (tables R r v) = r v

abbrev raw := (system p R).raw (scopes p)

theorem read_rows (m : Sol p R →₀ k) :
    tables R (rows (layer p) (target R) (send (assign p R) m)) =
      Tables.marginal (raw p R) m := by
  funext v
  change send (label R) (send (fun f : Arrow p R => f.vertex v) (send (assign p R) m)) = _
  rw [compose,compose]
  cases v <;> rfl

theorem write_rows (m : Sol p R →₀ k) (v : V ⊕ I) :
    send (put R v) (Tables.marginal (raw p R) m v) =
      rows (layer p) (target R) (send (assign p R) m) v := by
  change send _ (send (raw p R v) m) = send (fun f : Arrow p R => f.vertex v) (send _ m)
  rw [compose,compose]
  apply congrArg (fun g => send g m)
  funext s
  cases v with
  | inl => rfl
  | inr i =>
    have h : raw p R (.inr i) s ∈ R := s.property i
    simp only [Function.comp_apply,put,dite_eq_left h]
    rfl

theorem row_image (r : Rows (V ⊕ I) (Bool ⊕ R) k) :
    r ∈ LinearMap.range (rows (layer p) (target R)) ↔
      Shaped R r ∧ tables R r ∈ LinearMap.range (Tables.marginal (raw p R)) := by
  constructor
  · rintro ⟨m,rfl⟩
    have e : send (assign p R) (send (decode p R) m) = m := by
      rw [compose]
      exact identity _ (assign_decode p R) m
    rw [← e,read_rows]
    refine ⟨?_,_,rfl⟩
    intro v
    rw [read_rows,write_rows]
  rintro ⟨shape,m,e⟩
  refine ⟨send (assign p R) m,funext fun v => ?_⟩
  rw [← write_rows,e,shape v]

theorem cyclic_image [Finite V] (o : Sol p R) (r : Rows (V ⊕ I) (Bool ⊕ R) k) :
    InSpan (layer p) (target R) (operator r) ↔
      Shaped R r ∧
      SupportedRows (readPair (scopes p) ((system p R).dev o))
        ((system p R).reorient (scopes p) o (tables R r)) ∧
      Matches (factors (scopes p) ((system p R).dev o))
        ((system p R).reorient (scopes p) o (tables R r)) := by
  rw [span_iff,row_image]
  exact and_congr_right fun _ => (system p R).criterion _ o _

def readImage :
    LinearMap.range (rows (k := k) (layer p) (target R)) →ₗ[k]
      LinearMap.range (Tables.marginal (k := k) (raw p R)) where
  toFun r := ⟨tables R r.val,((row_image p R r.val).mp r.property).2⟩
  map_add' r s := Subtype.ext (funext fun v => map_add (send (label R)) (r.val v) (s.val v))
  map_smul' c r := Subtype.ext (funext fun v => map_smul (send (label R)) c (r.val v))

theorem row_rank [Finite V] (o : Sol p R) :
    Module.finrank k (LinearMap.range (rows (k := k) (layer p) (target R))) =
      Nat.card (Keys (factors (scopes p) ((system p R).dev o))) := by
  have h : Function.Bijective (readImage (k := k) p R) := by
    constructor
    · intro r s eq
      have a := ((row_image p R r.val).mp r.property).1
      have b := ((row_image p R s.val).mp s.property).1
      have e : tables R r.val = tables R s.val := congrArg Subtype.val eq
      exact Subtype.ext (funext fun v => (a v).symm.trans
        ((congrArg (send (put R v)) (congrFun e v)).trans (b v)))
    rintro ⟨_,m,rfl⟩
    exact ⟨⟨_,⟨send (assign p R) m,rfl⟩⟩,Subtype.ext (read_rows p R m)⟩
  exact (LinearEquiv.ofBijective _ h).finrank_eq.trans ((system p R).rank _ o)

end Incidence.RootedPorts.BinaryPorts
