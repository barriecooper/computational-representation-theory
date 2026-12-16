module

public import CRT.Foundations.DAG.Transport
public import CRT.Representations.Sections.Core
public import CRT.Representations.Unfolding.Descent

/-!
# Descent along semantic substitutions

Unrestricted incidence admits independent witness and value fibres.
Ordered deterministic operations instead have no extra choice of witness.
Surjectivity reflects equations without any acyclicity assumption.
-/

@[expose] public section

namespace Incidence

/-- The two projections of a fibre pair must have the same value. -/
def ConstantOnFibres {V W A : Type*} (p : V → W) (x : V → A) :=
  ∀ a b, p a = p b → x a = x b

theorem factor_iff {V W A : Type*} {p : V → W} (onto : Function.Surjective p)
    (x : V → A) : ConstantOnFibres p x ↔ ∃! y : W → A, y ∘ p = x := by
  constructor
  · intro h
    choose s hs using onto
    have e : (x ∘ s) ∘ p = x := funext fun v => h _ _ (hs (p v))
    refine ⟨x ∘ s,e,?_⟩
    intro y k
    funext w
    rw [← hs w]
    exact congrFun (k.trans e.symm) (s w)
  rintro ⟨y,rfl,_⟩ a b e
  exact congrArg y e

namespace AffineGraph.Graph.Map

variable {V E W F A B : Type*} {G : Graph V E} {H : Graph W F}

/-- Witnessed edge conditions. Multiple witnesses with identical endpoints
remain distinct, even for loops and parallel edges. -/
def Realizes (G : Graph V E) (R : E → A → A → B → Prop) (x : V → A) (z : E → B) :=
  G.Satisfies (fun e a b => R e a b (z e)) x

theorem witnessed_descent (f : G.Map H) (hv : Function.Surjective f.vertex)
    (he : Function.Surjective f.edge) (R : F → A → A → B → Prop) (x : V → A) (z : E → B) :
    (Realizes G (R ∘ f.edge) x z ∧ ConstantOnFibres f.vertex x ∧ ConstantOnFibres f.edge z) ↔
      ∃! p : (W → A) × (F → B),
        Realizes H R p.1 p.2 ∧ p.1 ∘ f.vertex = x ∧ p.2 ∘ f.edge = z := by
  constructor
  · rintro ⟨h,a,b⟩
    obtain ⟨y,rfl,u⟩ := (factor_iff hv x).mp a
    obtain ⟨w,rfl,v⟩ := (factor_iff he z).mp b
    refine ⟨(y,w),⟨?_,rfl,rfl⟩, fun p k => Prod.ext (u _ k.2.1) (v _ k.2.2)⟩
    intro i
    obtain ⟨e,rfl⟩ := he i
    simpa [f.source,f.target] using h e
  rintro ⟨⟨y,w⟩,⟨h,rfl,rfl⟩,_⟩
  exact ⟨f.pull (R := fun i a b => R i a b (w i)) h,
    fun _ _ e => congrArg y e,fun _ _ e => congrArg w e⟩

end AffineGraph.Graph.Map

namespace RootedPorts.Decorated.Map

variable {V W X L A B U : Type*} {P : RootedPorts V} {Q : RootedPorts W}
    {R : RootedPorts X} {D : Decorated P L} {E : Decorated Q L} {T : Decorated R L}

def identity (D : Decorated P L) : Map D D := ⟨Substitution.id P,fun _ => rfl⟩

theorem identity_comp (f : Map D E) : (identity E).comp f = f := rfl
theorem comp_identity (f : Map D E) : f.comp (identity D) = f := rfl

theorem assoc {Y : Type*} {Z : RootedPorts Y} {C : Decorated Z L}
    (h : Map T C) (g : Map E T) (f : Map D E) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Natural transformation of the local evaluation rows, off shell.
Transport works on repeated positions, with no injectivity on vertices. -/
theorem row (f : Map D E) (op : L → (n : ℕ) → (Fin n → A) → B)
    (x : W → A) (v : V) :
    op (D.label v) (P.arity v) (fun i => x (f.vertex (P.operand v i))) =
    op (E.label (f.vertex v)) (Q.arity (f.vertex v)) (fun i => x (Q.operand (f.vertex v) i)) := by
  rw [f.label]
  have aux {m n : ℕ} (a : Fin m → A) (b : Fin n → A) (e : m = n)
      (h : ∀ i, b (Fin.cast e i) = a i) : op (D.label v) m a = op (D.label v) n b := by
    subst n
    rw [show b = a from funext h]
  exact aux _ _ (f.arity v) (fun i => congrArg x (f.operand v i))

/-- Over a surjection, compatible deterministic assignments descend uniquely. -/
theorem descend (f : Map D E) (onto : Function.Surjective f.vertex)
    (op : L → (n : ℕ) → (Fin n → A) → A) (x : V → A) :
    (D.Solves op x ∧ ConstantOnFibres f.vertex x) ↔
      ∃! y : W → A, E.Solves op y ∧ y ∘ f.vertex = x := by
  constructor
  · rintro ⟨h,m⟩
    obtain ⟨y,rfl,u⟩ := (factor_iff onto x).mp m
    refine ⟨y,⟨?_,rfl⟩,fun z k => u z k.2⟩
    intro w
    obtain ⟨v,rfl⟩ := onto w
    exact (h v).trans (f.row op y v)
  rintro ⟨y,⟨h,rfl⟩,_⟩
  exact ⟨f.pull op h,fun _ _ e => congrArg y e⟩

/-- Model maps can change the value type if they commute with every
local operation. This action is covariant in the interpretation. -/
theorem interpret (f : Map D E) (op : L → (n : ℕ) → (Fin n → A) → A)
    (op' : L → (n : ℕ) → (Fin n → B) → B) (a : A → B)
    (comm : ∀ l n u, a (op l n u) = op' l n (a ∘ u))
    {x : W → A} (h : E.Solves op x) : D.Solves op' (a ∘ x ∘ f.vertex) := by
  intro v
  exact (congrArg a (f.pull op h v)).trans (comm _ _ _)

/-- A fixed input interface and an indexed selection of output occurrences.
The index map can repeat, drop or reorder outputs. -/
def boundary {J : Type*} (D : Decorated P L)
    (op : U → L → (n : ℕ) → (Fin n → A) → A) (o : J → Fin P.outputCount) :
    BoundarySpan U (J → A) where
  State := {z : U × (V → A) // D.Solves (op z.1) z.2}
  input z := z.val.1
  output z j := z.val.2 (P.output (o j))

def restrict {J : Type*} (f : Map D E)
    (op : U → L → (n : ℕ) → (Fin n → A) → A) (o : J → Fin P.outputCount) :
    BoundarySpan.Map (boundary E op (Fin.cast f.count ∘ o)) (boundary D op o) where
  act z := ⟨(z.val.1,z.val.2 ∘ f.vertex),f.pull _ z.property⟩
  input_eq := rfl
  output_eq := by
    funext z j
    exact congrArg z.val.2 (f.output (o j)).symm

theorem restrict_comp {J : Type*} (g : Map E T) (f : Map D E)
    (op : U → L → (n : ℕ) → (Fin n → A) → A) (o : J → Fin P.outputCount) :
    (g.comp f).restrict op o =
      (f.restrict op o).comp (g.restrict op (Fin.cast f.count ∘ o)) := rfl

theorem restrict_identity {J : Type*} (D : Decorated P L)
    (op : U → L → (n : ℕ) → (Fin n → A) → A) (o : J → Fin P.outputCount) :
    (identity D).restrict op o = BoundarySpan.Map.id _ := rfl

end RootedPorts.Decorated.Map
end Incidence
