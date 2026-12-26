module

public import CRT.Representations.Feedback.FiniteOrbit

/-!
# Executable minimum storage sections
Coverage by the chosen owner makes every output lookup total. Running
intersection is required for the actual scanned links.
-/

@[expose] public section
namespace Incidence.ChargedRunner
open Join
variable {I S T L O C : Type} [DecidableEq I]  [Fintype S]
  [DecidableEq S] [Fintype L] [Fintype T] [DecidableEq T] [AddMonoid C]

structure Market (I S T : Type) where
  project : S → T
  eligible : S → Bool
  roots : I → T
  candidates : I → List S
  states : List S
  owner : T → I
  weight : S → ℕ

variable (P : ChargedRunner S L O C) (M : Market I S T)

def table : Input I S where
  rows i := (M.candidates i).filter fun x =>
    decide (M.project x = M.roots i ∧ ∀ u ∈ P.reach x, M.eligible u = true) &&
      P.compatible M.project x x
  test _ _ := P.compatible M.project
  price i x := ∑ t : T, if M.owner t = i then
    M.weight (P.lookup M.project M.states x t) else 0

def decode (x : I → S) (t : T) :=
  P.lookup M.project M.states (x (M.owner t)) t

def purchase (s : Shape I) :=
  (solve (P.table M) s).map fun p => (P.decode M p.pick,p.bill)

variable {P M} {Q : ChargedRunner T L O C} {s : Shape I}

structure Valid (P : ChargedRunner S L O C) (Q : ChargedRunner T L O C)
    (M : Market I S T) (s : Shape I) : Prop where
  hom : P.Hom Q M.project
  full : ∀ u, u ∈ M.states
  own : ∀ t, t ∈ Q.orbit (M.roots (M.owner t))
  unique : distinct s
  allNodes : ∀ i, i ∈ nodes s
  running : Tables.Tree (fun i => Q.orbit (M.roots i)) (edge s) Set.univ

def Allowed (P : ChargedRunner S L O C) (Q : ChargedRunner T L O C)
    (M : Market I S T) (g : T → S) :=
  P.Section Q M.project (fun u => M.eligible u = true) g ∧
    ∀ i, g (M.roots i) ∈ M.candidates i

omit [AddMonoid C] in
theorem accounting (P : ChargedRunner S L O C) (M : Market I S T)
    (s : Shape I) (all : ∀ i, i ∈ nodes s) (x : I → S) :
    cost (P.table M) s x = ∑ t, M.weight (P.decode M x t) := by
  unfold cost
  simp only [table]
  rw [Finset.sum_comm]
  simp [all,decode]

variable (v : Valid P Q M s)
include v

omit [Fintype T] in
theorem faithful (x : I → S) (g : T → S) (h : Allowed P Q M g)
    (pin : ∀ i, g (M.roots i) = x i) : P.decode M x = g := by
  funext t
  let i := M.owner t
  have p : M.project (x i) = M.roots i := by rw [← pin]; exact h.1.1 _
  obtain ⟨u,m,e⟩ := (v.hom.region (x i) t).mp (by rw [p]; exact v.own t)
  have k (z) (mz : z ∈ P.orbit (x i)) : g (M.project z) = z :=
    h.1.forced (p.symm ▸ pin i) mz
  have a : P.CompatibleStarts M.project (x i) (x i) :=
    fun z mz w mw eq => (k z mz).symm.trans ((congrArg g eq).trans (k w mw))
  exact (P.lookup_eq M.project _ _ _ _ (v.full u) m e a).trans
    ((k u m).symm.trans (congrArg g e))

theorem bridge (x : I → S) :
    legal (P.table M) s x ↔ ∃ g, Allowed P Q M g ∧ ∀ i, g (M.roots i) = x i := by
  have cover : Q.Covers M.roots := fun t => ⟨_,v.own t⟩
  have row (i) : x i ∈ (P.table M).rows i ↔
      x i ∈ M.candidates i ∧ P.LocalPin M.project (fun u => M.eligible u = true)
        (M.roots i) (x i) := by
    simp [table,LocalPin,compatible_iff,reach_iff,and_assoc]
  constructor
  · intro h
    have m (i) := (row i).mp (h.1 i (v.allNodes i))
    obtain ⟨g,a,p⟩ := (treePins v.hom cover v.running x (fun i => (m i).2)).mpr
      (fun i j e => (P.compatible_iff _ _ _).mp (h.2 i j e))
    exact ⟨g,⟨a,fun i => by rw [p]; exact (m i).1⟩,p⟩
  · rintro ⟨g,⟨a,b⟩,p⟩
    have f (i) : M.project (x i) = M.roots i := by rw [← p]; exact a.1 _
    have k (i z) (m : z ∈ P.orbit (x i)) : g (M.project z) = z :=
      a.forced (by rw [f,p]) m
    have c (i j) : P.CompatibleStarts M.project (x i) (x j) :=
      fun z mz w mw eq => (k i z mz).symm.trans ((congrArg g eq).trans (k j w mw))
    refine ⟨fun i _ => (row i).mpr ⟨by rw [← p]; exact b i,f i,?_,c i i⟩,
      fun i j _ => (P.compatible_iff _ _ _).mpr (c i j)⟩
    intro z m
    rw [← k i z m]
    exact a.2.1 _

theorem purchased {g : T → S} {n : ℕ} (e : P.purchase M s = some (g,n)) :
    Allowed P Q M g ∧ n = ∑ t, M.weight (g t) ∧
      ∀ a, Allowed P Q M a → n ≤ ∑ t, M.weight (a t) := by
  obtain ⟨p,h,k⟩ := Option.map_eq_some_iff.mp e
  cases k
  obtain ⟨b,c,d⟩ := optimum _ _ v.unique h
  obtain ⟨a,u,w⟩ := (bridge v _).mp b
  rw [faithful v _ _ u w]
  refine ⟨u,c.trans ?_,fun z hz => ?_⟩
  · rw [accounting P M s v.allNodes,faithful v _ _ u w]
  · let x := fun i => z (M.roots i)
    have k := d x ((bridge v x).mpr ⟨z,hz,fun _ => rfl⟩)
    rwa [accounting P M s v.allNodes,faithful v x z hz (fun _ => rfl)] at k

theorem refused : P.purchase M s = none ↔ ¬ ∃ g, Allowed P Q M g := by
  rw [purchase,Option.map_eq_none_iff,failure _ _ v.unique]
  apply not_congr
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨g,k,_⟩ := (bridge v x).mp h
    exact ⟨g,k⟩
  · rintro ⟨g,h⟩
    exact ⟨_,(bridge v _).mpr ⟨g,h,fun _ => rfl⟩⟩

omit v [Fintype S] [Fintype L] [DecidableEq I] [DecidableEq T] [AddMonoid C] in
theorem image_bill (g : T → S) (h : Allowed P Q M g) :
    ∑ u ∈ Finset.univ.image g, M.weight u = ∑ t, M.weight (g t) :=
  Finset.sum_image (Function.LeftInverse.injective h.1.1).injOn

end Incidence.ChargedRunner
