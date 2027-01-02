module

public import CRT.Algebraic.Observation.FlagDecision

/-!
# Where the gain comes from

The unpriced matched comparison first refines the estimate, then
reallocates the query. `splitValue` evaluates both summands separately.
`posteriorBand` also controls every stopped cell of the application,
including arbitrarily unlikely private coin histories.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Fair
open Finset
open scoped Classical

namespace Reliability

/-- The matched blind continuation rate before any draw costs. -/
def quarter (_ : World) : ℝ := 1/4

/-- Matching is conditional on the actual sign and holds separately for
both sign histories. -/
theorem matchDirect (a : Bias) :
    (law a).Projection blind (demand flag direct) quarter := by
  refine ⟨fun _ _ _ => rfl,?_⟩
  intro g hg
  have eq (b c d : Bool) : g (b,c,d) = g (b,false,false) := hg _ _ rfl
  simp [Law.pairing,World,law,Fintype.sum_prod_type,demand,flag,direct,Choice.frequency,
    Choice.use,flat,quarter,eq]
  ring

/-- With free decoding, immediate improvement on the unqueried fraction
and better allocation of the same quota are both strictly valuable. -/
theorem splitValue :
    let μ := law reliable
    let m := coarse reliable
    let n := fine reliable
    let a := demand flag direct
    μ.loss target m quarter - μ.loss target n a = 21/256 ∧
    μ.loss n m quarter = 9/256 ∧
    μ.avg (fun s => (a s-quarter s)*(1-(n s)^2)) = 12/256 := by
  intro μ m n a
  have matchEq := (Law.matched (o := blind) (p := flag) (fun _ _ h => (Prod.mk.inj h).1)
    (blindPost reliable) (flagPost reliable) (variance (flagPost reliable))
    (Choice.predictable direct flag).2 (matchDirect reliable)).2
  have now : μ.loss n m quarter = 9/256 := by
    norm_num [μ,n,m,Law.loss,Law.avg,World,law,Fintype.sum_prod_type,quarter,
      coarse,fine,reliable,sign]
  have later : μ.avg (fun s => (a s-quarter s)*(1-(n s)^2)) = 12/256 := by
    norm_num [μ,a,n,Law.avg,World,law,Fintype.sum_prod_type,demand,flag,direct,
      Choice.frequency,Choice.use,flat,quarter,fine,reliable,sign]
  refine ⟨matchEq.trans ?_,now,later⟩
  exact (congrArg₂ (· + ·) now later).trans (by norm_num)

/-- The actual likelihood bound applies also to every mixed observation,
including a stopped record or its prefixes on a tape of any length. -/
theorem posteriorBand (a : Bias) (lo : 99/200 ≤ a.p) (hi : a.p ≤ 101/200)
    {T : Type} {d : ℕ} (o : Tape d × World → T) (s : Tape d × World) :
    let f := fun w : Tape d × World => target w.2
    |(joint (law a) d).mean o f s - (joint (law fair) d).mean o f s| ≤ 2/99 := by
  have range (t : World) : 99/100 ≤ ratio a t ∧ ratio a t ≤ 101/100 := by
    unfold ratio
    split_ifs <;> constructor <;> linarith
  intro f
  apply le_trans (((density a).tapes d).pairwise o f s (2/99) 1 ?_ ?_) (by norm_num)
  · intro t u _ _
    rw [abs_le]
    constructor <;> linarith [range t.2,range u.2]
  · intro t _
    cases h : truth t.2 <;> simp [f,target,sign,h]

/-- Comparing actual stopped posteriors is justified when the old
policy runs under the richer initial protocol. This uses no future reply. -/
theorem replayGain (a : Bias) {d : ℕ} (P : Bool → Choice Code d) :
    let ν := joint (law a) d
    let f := fun w : Tape d × World => target w.2
    let old := ν.mean ((ordinary P).record base) f
    let new := ν.mean ((enhanced (fun z => P z.1)).record richer) f
    ν.risk f old = ν.risk f new + ν.risk new old := by
  intro ν f old new
  dsimp only [new]
  rw [← emulation]
  exact (upgrade.gain (law a) (ordinary P) target (fun _ => 0) (fun _ _ _ => rfl)).1

end Reliability

end Incidence.Transcript.Fair
