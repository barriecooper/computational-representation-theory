module

public import CRT.Representations.Morphisms.PortRecovery
public import CRT.Representations.Morphisms.PortPair

/-! # The span test on recovered probe data -/

@[expose] public section
noncomputable section
namespace Incidence.RootedPorts
open Tables
variable {V W : Type} [Fintype V] [Fintype W] (P : RootedPorts V) (Q : RootedPorts W)

open CategoryTheory Summands Probes

/-- One coefficient vector for the whole probe family. -/
def ObservedSpan (h : Family ℂ (probe Q) (action Q) (action P)) :=
  ∃ m : Substitution P Q →₀ ℂ, ∀ i x,
    h.app i x = Finsupp.linearCombination ℂ (fun f => (observed f).app i x) m

def combined : (Substitution P Q →₀ ℂ) →ₗ[ℂ] (action Q ⟶ action P) :=
  Finsupp.linearCombination ℂ (fun f => arrow f)

theorem combined_val (m : Substitution P Q →₀ ℂ) :
    (combined P Q m).val = linearize P Q m := by
  induction m using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]; rfl
  | add a b l r =>
    rw [map_add,map_add,← l,← r]
    rfl
  | single f c =>
    rw [combined,linearize,Finsupp.linearCombination_single,Finsupp.linearCombination_single]
    rfl

theorem combined_app (m : Substitution P Q →₀ ℂ) (i : Unit) (x : probe Q i ⟶ action Q) :
    x ≫ combined P Q m =
      Finsupp.linearCombination ℂ (fun f => (observed f).app i x) m := by
  induction m using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]; simp
  | add a b l r =>
    rw [map_add,map_add,Preadditive.comp_add,l,r]
  | single f c =>
    rw [combined,Finsupp.linearCombination_single,Finsupp.linearCombination_single,
      Linear.comp_smul]
    rfl

theorem observed_span_iff (h : Family ℂ (probe Q) (action Q) (action P)) :
    ObservedSpan P Q h ↔ InSpan P Q (Probes.recover (Probes.single (probe Q) ()) h).val := by
  unfold InSpan
  rw [← Finsupp.range_linearCombination]
  constructor
  · rintro ⟨m,e⟩
    have a : Probes.post (combined P Q m) = h :=
      Probes.ext fun i x => (combined_app P Q m i x).trans (e i x).symm
    rw [← a,Probes.recover_post]
    exact ⟨m,(combined_val P Q m).symm⟩
  · rintro ⟨m,e⟩
    have a : combined P Q m = Probes.recover (Probes.single (probe Q) ()) h :=
      Subtype.ext ((combined_val P Q m).trans e)
    refine ⟨m,fun i x => ?_⟩
    rw [← combined_app,a,Probes.recover_apply]

theorem probe_test (e : P.outputCount = Q.outputCount) {edge : V → V → Prop}
    (tree : Tree P.bag edge Set.univ) (h : Family ℂ (probe Q) (action Q) (action P)) :
    ∃ r : Rows V W ℂ, operator r = (Probes.recover (Probes.single (probe Q) ()) h).val ∧
      (ObservedSpan P Q h ↔ (∃ E, Ready P Q edge E ∧ Supported E r) ∧
        ∀ i j, edge i j → gap P Q i j r = 0) := by
  obtain ⟨r,d⟩ := operator_onto (Probes.recover (Probes.single (probe Q) ()) h).val
  exact ⟨r,d,by rw [observed_span_iff,← d,local_test P Q e tree]⟩

namespace SharedPair

def pairArrow : action SharedPair.Q ⟶ action SharedPair.P := ⟨operator exampleRows,commutes⟩

theorem not_observed : ¬ ObservedSpan SharedPair.P SharedPair.Q (Probes.post pairArrow) := by
  rw [observed_span_iff,Probes.recover_post]
  exact outside

end SharedPair
end Incidence.RootedPorts
