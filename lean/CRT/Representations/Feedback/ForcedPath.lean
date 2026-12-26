module

public import CRT.Representations.Feedback.EssentialLink
public import CRT.Representations.Feedback.SharedPath

/-!
# A unique undirected support and expensive payer stars

Use pathOnly to exclude every nonconsecutive link. The actual list
of owner spokes contains all directed pairs of distinct labels, forcing
an exponential product for any layout of those tests.
-/

@[expose] public section
namespace Incidence.SharedPath
open ChargedRunner ChargedRunner.Cache Bags Join
variable {n : ℕ} {e : V n → V n → Bool}

/-- Every pair of consecutive indices must be tested. -/
def Forced (e : V n → V n → Bool) :=
  ∀ k : Gap n, e k.castSucc k.succ = true ∨ e k.succ k.castSucc = true

/-- The private terminal of a gap forces its direct test. -/
theorem forced (h : (base n).Support (market n).roots e) : Forced e := by
  intro k
  apply pairLink h (.inr (.inr k)) _ _ (by simp [Fin.ext_iff])
  intro i
  simp [market,region,accepts]

private theorem propagate (c : V n → Bool) (h : ∀ k : Gap n, c k.castSucc = c k.succ)
    (i : V n) : c i = c 0 := by
  obtain ⟨m,d⟩ := i
  induction m with
  | zero => rfl
  | succ m ih => exact (h ⟨m,by omega⟩).symm.trans (ih (by omega))

/-- A schedule containing the path has no room for any other directed
link, including a loop or a long edge. -/
theorem pathOnly (s : Schedule (V n) Set.univ (fun i j => e i j = true))
    (f : Forced e) (i j : V n) (h : e i j = true) :
    i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  obtain ⟨c,d,p⟩ := s.bridge i j h
  by_contra bad
  have a (k : Gap n) : c k.castSucc = c k.succ := by
    by_contra z
    rcases f k with l|l
    · obtain ⟨rfl,rfl⟩ := p _ _ l z
      exact bad (.inl rfl)
    obtain ⟨rfl,rfl⟩ := p _ _ l (Ne.symm z)
    exact bad (.inr rfl)
  exact d ((propagate c a i).trans (propagate c a j).symm)

/-- Interaction list obtained by assigning one common terminal per payer. -/
def ownerGraph (n : ℕ) (i j : V n) :=
  (probe (i,j) ((base n).construct (market n).roots (market n).owner (ids n) (states n)).1).1

/-- The spread payer choice produces every off-diagonal test. -/
theorem complete (i j : V n) (d : i ≠ j) : ownerGraph n i j = true := by
  unfold ownerGraph
  let : BEq (V n) := instBEqOfDecidableEq
  rw [(probe_spec _ _).1,construct,counted_eq,List.mem_flatMap]
  refine ⟨.inr (.inl i),listed _,List.mem_map.mpr ⟨j,?_,rfl⟩⟩
  rw [List.mem_erase_of_ne (show j ≠ (market n).owner (.inr (.inl i)) from Ne.symm d)]
  exact ((base n).fibre_mem _ _ (ready n).base.listed _ j).mpr ⟨[.inl i],1,rfl⟩

/-- Both colours survive candidate preparation. -/
theorem two (i : V n) :
    ((problem (lift n) (market n) (ids n) (ownerGraph n)).domain i).length = 2 := by
  let P := lift n
  let M := market n
  have keep (b : Bool) : prepare P M (.inl i,b) ∈ localRows P M i := by
    rw [local_iff P M (ready n).base.full]
    have g := constant n b
    have k (z) (m : z ∈ P.orbit (.inl i,b)) : (z.1,b) = z :=
      g.1.forced (x := (.inl i,b)) rfl m
    refine ⟨rfl,g.2 i,rfl,fun _ _ => rfl,?_⟩
    intro u m v l h
    change u.1 = v.1 at h
    exact (k u m).symm.trans ((congrArg (fun t => (t,b)) h).trans (k v l))
  change (fetch (bank P M (ids n)) i).length = 2
  rw [fetch_bank P M _ _ ((ready n).base.listed i)]
  have f (b : Bool) := (List.mem_filter.mp (keep b)).2
  unfold localRows
  rw [show M.candidates i = [(.inl i,false),(.inl i,true)] from rfl]
  simp only [List.map_cons,List.map_nil,List.filter_cons,f,List.filter_nil]
  rfl

/-- Every valid layout for these specific stars generates a full product. -/
theorem expensive {B : Type} [DecidableEq B] {l : Layout (V n) B} {w : ℕ}
    (v : Bags.Valid (problem (lift n) (market n) (ids n) (ownerGraph n)) l w) :
    n+3 ≤ w+1 ∧ ∃ b ∈ nodes l.shape,
      (tuples (problem (lift n) (market n) (ids n) (ownerGraph n)) (l.bag b)).length =
        2^(n+3) := by
  simpa [V] using dense v complete two

end Incidence.SharedPath
