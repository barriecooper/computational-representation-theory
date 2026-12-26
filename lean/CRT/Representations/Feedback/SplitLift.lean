module

public import Mathlib.Data.Fintype.Prod
public import CRT.Representations.Feedback.FibreSupport

/-!
# A legal lift separating any split fibre

Start with universal. The proof uses two sections of one exact projection.
Only predecessors of the target have two representatives. Classical
membership is used for this existence proof, never for the solver.
-/

@[expose] public section
noncomputable section
namespace Incidence.ChargedRunner
open scoped Classical
variable {I T L O C : Type} [AddMonoid C] (Q : ChargedRunner T L O C) (t : T)

/-- Outside the predecessor region only the false bit exists. -/
abbrev Split := {p : T × Bool // t ∉ Q.orbit p.1 → p.2 = false}

/-- Canonical representative of a state for a fixed choice of bit. -/
def put (b : Bool) (x : T) : Q.Split t :=
  ⟨(x,if t ∈ Q.orbit x then b else false),by intro h; simp [h]⟩

/-- Forget the component label. -/
def forget (x : Q.Split t) := x.val.1

/-- Copy successful charges exactly and erase the bit on exit. -/
def splitRunner : ChargedRunner (Q.Split t) L O C where
  see x := Q.see x.val.1
  step x l := (Q.step x.val.1 l).map fun p => (p.1,Q.put t x.val.2 p.2)

/-- Rejection, observation and projected transitions agree everywhere. -/
theorem splitHom : (Q.splitRunner t).Hom Q (Q.forget t) := by
  refine ⟨fun _ => rfl,fun x l => ?_⟩
  simp only [splitRunner,forget,Option.map_map]
  cases Q.step x.val.1 l <;> rfl

/-- Reachability is transitive even when paths have different charges. -/
theorem chainOrbit {x y z : T} (a : y ∈ Q.orbit x) (b : z ∈ Q.orbit y) :
    z ∈ Q.orbit x := by
  obtain ⟨u,c,h⟩ := a
  obtain ⟨v,d,k⟩ := b
  exact ⟨u++v,c+d,by rw [append,h]; simp [k]⟩

/-- Fixing a bit gives a section because a state outside the predecessor
region has no successful edge back into it. -/
theorem bitSection (b : Bool) :
    (Q.splitRunner t).Section Q (Q.forget t) (fun _ => True) (Q.put t b) := by
  apply section_of_edges (Q.splitHom t) (fun _ => rfl) (fun _ => trivial)
  intro x l c y h
  change (Q.step x l).map _ = _
  rw [h]
  by_cases a : t ∈ Q.orbit x
  · simp [put,a]
  · have d : t ∉ Q.orbit y := fun m => a (Q.chainOrbit (extend (self _) h) m)
    simp [put,a,d]

/-- Each start is coherent. A retained pair has the same bit whenever
its common endpoint still carries one. -/
theorem bitAgree (x y : T) (b d : Bool)
    (a : t ∈ Q.orbit x → t ∈ Q.orbit y → b = d) :
    (Q.splitRunner t).CompatibleStarts (Q.forget t) (Q.put t b x) (Q.put t d y) := by
  intro u m v n e
  have l := (Q.bitSection t b).forced (x := Q.put t b x) rfl m
  have r := (Q.bitSection t d).forced (x := Q.put t d y) rfl n
  rw [← e] at r
  refine l.symm.trans (Eq.trans ?_ r)
  by_cases h : t ∈ Q.orbit (Q.forget t u)
  · have p : Q.forget t u ∈ Q.orbit x := ((Q.splitHom t).region (Q.put t b x) _).mpr ⟨_,m,rfl⟩
    have q : Q.forget t u ∈ Q.orbit y := ((Q.splitHom t).region (Q.put t d y) _).mpr ⟨_,n,e.symm⟩
    rw [a (Q.chainOrbit p h) (Q.chainOrbit q h)]
  · simp [put,h]

/-- Universal sufficiency for finite lifts of a fixed finite base.
Only the carrier must be finite. No covering or alphabet bound is needed. -/
theorem universal [Finite T] (r : I → T) (e : I → I → Bool) :
    Q.Support r e ↔ ∀ (S : Type) [Finite S] (P : ChargedRunner S L O C) (f : S → T),
      P.Hom Q f → ∀ x : I → S, (∀ i, f (x i) = r i) →
      (∀ i, P.CompatibleStarts f (x i) (x i)) →
      (∀ i j, e i j = true → P.CompatibleStarts f (x i) (x j)) →
      ∀ i j, P.CompatibleStarts f (x i) (x j) := by
  constructor
  · exact fun a _ _ _ _ h x p k b => propagatePins a h x p k b
  intro h t c a i j m n
  let _ := Fintype.ofFinite T
  let _ : Finite (Q.Split t) := Finite.of_injective Subtype.val Subtype.val_injective
  have z := h _ (Q.splitRunner t) _ (Q.splitHom t) (fun l => Q.put t (c l) (r l))
    (fun _ => rfl) (fun _ => Q.bitAgree t _ _ _ _ (fun _ _ => rfl))
    (fun u v l => Q.bitAgree t _ _ _ _ (a u v l)) i j
  have endpoint (l) (p : t ∈ Q.orbit (r l)) :
      Q.put t (c l) t ∈ (Q.splitRunner t).orbit (Q.put t (c l) (r l)) := by
    obtain ⟨v,f,g⟩ := ((Q.splitHom t).region (Q.put t (c l) (r l)) t).mp p
    have k := (Q.bitSection t (c l)).forced (x := Q.put t (c l) (r l)) rfl f
    rw [g] at k
    rw [k]
    exact f
  have k := congrArg (fun p : Q.Split t => p.val.2) (z _ (endpoint i m) _ (endpoint j n) rfl)
  simpa [put,self] using k

/-- A split gives actual singleton candidate lists. Every retained check
passes on the sole possible starts, yet no permitted section exists.
Coverage is used only for the pinned-family bridge. -/
theorem obstruction [Finite T] (r : I → T) (e : I → I → Bool)
    (owner : T → I) (own : ∀ u, u ∈ Q.orbit (r (owner u))) (bad : ¬ Q.Support r e) :
    ∃ (S : Type) (_ : Finite S) (P : ChargedRunner S L O C) (M : Market I S T) (x : I → S),
      P.Hom Q M.project ∧ M.roots = r ∧ M.owner = owner ∧ (∀ z, z ∈ M.states) ∧
      (∀ i, M.candidates i = [x i] ∧
        P.LocalPin M.project (fun z => M.eligible z = true) (r i) (x i)) ∧
      (∀ i j, e i j = true → P.CompatibleStarts M.project (x i) (x j)) ∧
      ¬ ∃ g, Allowed P Q M g := by
  rw [Q.universal r e] at bad
  push Not at bad
  obtain ⟨S,fin,P,f,h,x,p,k,a,i,j,d⟩ := bad
  let _ := Fintype.ofFinite S
  let M : Market I S T := ⟨f,fun _ => true,r,fun l => [x l],Finset.univ.toList,owner,fun _ => 0⟩
  refine ⟨S,fin,P,M,x,h,rfl,rfl,by simp [M],fun l => ⟨rfl,p l,fun _ _ => rfl,k l⟩,a,?_⟩
  rintro ⟨g,u,v⟩
  have z : P.Picks f (fun _ => True) r x := fun l => ⟨p l,fun _ _ => trivial⟩
  exact d (bundle_injective.mp ((pinnedFamily h (fun y => ⟨_,own y⟩) z).mp
    ⟨g,⟨u.1,fun _ => trivial,u.2.2⟩,fun l => by simpa [M] using v l⟩) i j)

end Incidence.ChargedRunner
