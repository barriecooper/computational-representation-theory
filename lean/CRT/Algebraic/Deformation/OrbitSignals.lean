module

public import CRT.Algebraic.Deformation.MeasuredElimination
public import CRT.Examples.Representations.Unfolding.SquareForest

/-! # Translation on copies of an actual repeated-port multiplication -/

@[expose] public section
noncomputable section
namespace Incidence.Extension.Orbit
open PortJet Gluing Pencil

/-- None is the identity, some none the absorbing element, and the
two remaining tags denote the radical generators. -/
abbrev Tag := Option (Option Bool)
abbrev Axis := Tag × Fin 6
abbrev Table := Axis → ℂ
abbrev Vertex := Axis × Bool

def product : Tag → Tag → Tag
  | none, m => m
  | m, none => m
  | some _, some _ => some none

theorem associative : ∀ a b c, product (product a b) c = product a (product b c) := by decide

def shift (i : Bool) (k : Axis) : Axis := (product k.1 (some (some i)),k.2)

def orbit : Space →ₗ[ℂ] Table where
  toFun x k := match k.1 with
    | none => x k.2
    | some none => 0
    | some (some i) => op i x k.2
  map_add' x y := by
    funext k
    rcases k with ⟨_|(_|i),j⟩ <;> simp
  map_smul' c x := by
    funext k
    rcases k with ⟨_|(_|i),j⟩ <;> simp

theorem orbit_injective : Function.Injective orbit :=
  fun _ _ e => funext fun j => congrFun e (none,j)

theorem translate (i : Bool) (x : Space) : orbit (op i x) = orbit x ∘ shift i := by
  funext k
  rcases k with ⟨_|(_|l),j⟩
  · rfl
  · rfl
  · exact congrFun (square_zero l i x) j

/-- Six ordered roots in the absorbing copy. Other signals will be read
by an explicitly different observer on all multiplication vertices. -/
def ports : RootedPorts Vertex where
  arity v := if v.2 then 2 else 0
  operand v _ := (v.1,false)
  outputCount := 6
  output j := ((some none,j),true)

def labels : ports.Decorated SquareForest.Label :=
  ⟨fun v => if v.2 then .gate () 2 else .input ()⟩

theorem wf : WellFounded ports.toOperandPorts.Depends := by
  apply (measure fun v : Vertex => if v.2 then 1 else 0).wf.mono
  rintro _ ⟨k,b⟩ ⟨j,rfl⟩
  cases b
  · exact Fin.elim0 j
  · exact Nat.zero_lt_succ _

def move (i : Bool) : labels.Map labels where
  vertex v := (shift i v.1,v.2)
  arity _ := rfl
  operand _ _ := rfl
  count := rfl
  output _ := rfl
  label _ := rfl

/-- Function pullback reverses the order of diagram composition. -/
theorem orientation (i j : Bool) (x : Vertex → ℂ) :
    x ∘ ((move i).comp (move j)).vertex = (x ∘ (move i).vertex) ∘ (move j).vertex := rfl

theorem reachable (v : Vertex) : ports.Reachable v ↔ v.1.1 = some none := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | root j => rw [← j.property]; rfl
    | step _ i ih => rw [← i.property]; exact ih
  · rcases v with ⟨⟨m,j⟩,b⟩
    change m = some none → _
    rintro rfl
    have p : ports.Path ((some none,j),true) := .root ⟨j,rfl⟩
    cases b
    · exact ⟨.step p ⟨(0 : Fin 2),rfl⟩⟩
    · exact ⟨p⟩

def point (v : Vertex) := SquareForest.base (1 : ℂ) 1 v.2

abbrev rules : Rules SquareForest.Label ℂ := SquareForest.rules

theorem compatible : residual labels rules point = 0 := by
  funext v
  rcases v with ⟨k,_|_⟩
  · change (1 : ℂ) - MvPolynomial.aeval (slots (1,1,0) fun _ : Fin 0 => 1)
      (rules (.input ()) 0) = 0
    simp [rules,SquareForest.rules,slots]
  · change 1*(1*1 : ℂ) - MvPolynomial.aeval (slots (1*(1*1),0,1) fun _ : Fin 2 => 1)
      (rules (.gate () 2) 2) = 0
    simp [rules,SquareForest.rules,gain,slots]

/-- Each independent table entry changes a gate gain, never a spare input. -/
def gains : Table →ₗ[ℂ] External Vertex ℂ where
  toFun u v := if v.2 then (0,u v.1) else 0
  map_add' x y := by funext v; simp; split <;> simp
  map_smul' c x := by funext v; simp

def observe := PortJet.copy ℂ ℂ (fun k : Axis => (k,true))

theorem reads (u : Table) : observe (solve labels rules wf point (gains u)) = u := by
  let x : Vertex → ℂ := fun v => if v.2 then u v.1 else 0
  have e : solve labels rules wf point (gains u) = x := by
    apply (solve_iff _ _ _ _ _ _).mpr
    funext v
    rcases v with ⟨k,_|_⟩
    · change (0 : ℂ) - derivative (rules (.input ()) 0) (slots (1,1,0) fun _ => 1)
        (slots (0,0,0) fun _ => 0) = 0
      have h := dual_eval (rules (.input ()) 0) (slots (1,1,(0:ℂ)) fun _ => 1)
        (slots (0,0,0) fun _ => 0)
      rw [show (rules (.input ()) 0) = MvPolynomial.X (.inl ()) from rfl,MvPolynomial.aeval_X] at h
      exact sub_eq_zero.mpr (congrArg TrivSqZeroExt.snd h)
    · change u k - derivative gain (slots (0,0,1) fun _ => 1)
        (slots (0,0,u k) fun _ => 0) = 0
      rw [repeated]
      ring
  rw [e]
  rfl

end Incidence.Extension.Orbit
