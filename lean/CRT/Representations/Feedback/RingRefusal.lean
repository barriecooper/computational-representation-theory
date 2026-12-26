module

public import CRT.Representations.Feedback.ForcedPath
public import CRT.Representations.Feedback.RingParity

/-!
# A feasible market with no supporting tree

Every neighbour pair is forced by its terminal, including the closing
pair. Use feasibleRejection to distinguish tree failure from infeasibility.
-/

@[expose] public section
namespace Incidence.RingFan
open ChargedRunner
variable {n : ℕ}

/-- Enumerate all ring states for the base recognition pass. -/
def targets (n : ℕ) := (ids n).flatMap fun i => [(i,false),(i,true)]

/-- The untwisted instance meets the same semantic prerequisites as a success. -/
theorem readyPlain (n : ℕ) :
    Ready (lift n (fun _ => false)) (base n) (market n) (ids n) (targets n) := by
  have a := safe n (fun _ => false)
  refine ⟨⟨a.hom,a.full,a.listed,a.own,fun _ _ _ _ _ => .inr rfl⟩,
    List.nodup_finRange _,?_⟩
  rintro ⟨i,b⟩
  exact List.mem_flatMap.mpr ⟨i,by simp [ids],by cases b <;> simp⟩

private theorem neighbour {e : V n → V n → Bool} (h : (base n).Support (market n).roots e)
    (i : V n) : e i (nextV i) = true ∨ e (nextV i) i = true := by
  apply pairLink h (nextV i,true) i (nextV i)
  · intro eq
    have z := congrArg Fin.val eq
    unfold nextV at z
    split at z <;> simp only [Fin.val_zero] at z <;> omega
  intro j
  constructor
  · intro m
    rcases region j _ m with a|a|a
    · simp at a
    · exact .inr (congrArg Prod.fst a).symm
    exact .inl (successor_inj (congrArg Prod.fst a).symm)
  rintro (rfl|rfl)
  · exact ⟨[true],1,rfl⟩
  exact ⟨[false],1,rfl⟩

/-- The path is forced and the closing terminal demands an impossible extra edge. -/
theorem cycle (n : ℕ) : ¬ ∃ e : V n → V n → Bool,
    Schedule (V n) Set.univ (fun i j => e i j = true) ∧ (base n).Support (market n).roots e := by
  rintro ⟨e,s,h⟩
  have f : SharedPath.Forced e := by
    intro k
    have a := neighbour h k.castSucc
    rwa [show nextV k.castSucc = k.succ by simp [nextV,Fin.ext_iff]] at a
  let z : V n := ⟨n+2,by omega⟩
  have a := neighbour h z
  rw [show nextV z = 0 by simp [z,nextV]] at a
  rcases a with l|l <;> have := SharedPath.pathOnly s f _ _ l <;> simp [z] at this

/-- Outer failure coexists with a permitted section on every untwisted ring. -/
theorem feasibleRejection (n : ℕ) :
    automatic (lift n (fun _ => false)) (base n) (market n) (ids n) (targets n) = none ∧
    ∃ g, Allowed (lift n (fun _ => false)) (base n) (market n) g := by
  refine ⟨(noTree (readyPlain n)).mpr (cycle n),?_⟩
  exact ⟨_,(result _ (untwisted n)).1⟩

end Incidence.RingFan
