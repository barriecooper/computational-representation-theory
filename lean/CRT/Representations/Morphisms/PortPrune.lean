module

public import CRT.Representations.Morphisms.PortImage

/-! # Deleting choices without partners computes the greatest available family -/

@[expose] public section
noncomputable section
namespace Incidence.RootedPorts
open Tables
variable {V W k : Type} [Field k] (P : RootedPorts V) (Q : RootedPorts W)

variable (edge : V → V → Prop)

def prune (E : V → W → Prop) (v : V) (w : W) : Prop :=
  E v w ∧ (∀ j, edge v j → ∃ b, E j b ∧ Match P Q v j w b) ∧
    (∀ i, edge i v → ∃ a, E i a ∧ Match P Q i v a w)

theorem prune_le (E : V → W → Prop) : prune P Q edge E ≤ E :=
  fun _ _ h => h.1

theorem prune_stable (E : V → W → Prop) (a : E ≤ Allowed P Q)
    (h : prune P Q edge E = E) : Ready P Q edge E := by
  have b : E ≤ prune P Q edge E := h.ge
  exact ⟨a,fun i j l => ⟨fun w m => (b i w m).2.1 j l,fun w m => (b j w m).2.2 i l⟩⟩

theorem keep_ready {F E : V → W → Prop} (r : Ready P Q edge F) (a : F ≤ E) :
    F ≤ prune P Q edge E := by
  intro v w m
  refine ⟨a v w m,?_,?_⟩
  · intro j l
    obtain ⟨b,t,h⟩ := (r.partners v j l).1 w m
    exact ⟨b,a j b t,h⟩
  · intro i l
    obtain ⟨b,t,h⟩ := (r.partners i v l).2 w m
    exact ⟨b,a i b t,h⟩

def stage (n : ℕ) := (prune P Q edge)^[n] (Allowed P Q)

theorem survives (n : ℕ) {F : V → W → Prop} (r : Ready P Q edge F) :
    F ≤ stage P Q edge n := by
  induction n with
  | zero => exact r.valid
  | succ n ih =>
    rw [stage,Function.iterate_succ_apply']
    exact keep_ready P Q edge r ih

theorem stops [Finite V] [Finite W] : ∃ n, Ready P Q edge (stage P Q edge n) := by
  suffices a : ∀ E ≤ Allowed P Q, ∃ n, Ready P Q edge ((prune P Q edge)^[n] E) from
    a _ le_rfl
  intro E
  induction E using WellFoundedLT.induction with
  | ind E ih =>
    intro b
    by_cases h : prune P Q edge E = E
    · exact ⟨0,prune_stable P Q edge E b h⟩
    obtain ⟨n,t⟩ := ih _ (lt_of_le_of_ne (prune_le P Q edge E) h)
      ((prune_le P Q edge E).trans b)
    exact ⟨n+1,by rw [Function.iterate_succ_apply]; exact t⟩

theorem final_stage (e : P.outputCount = Q.outputCount) (t : Tree P.bag edge Set.univ)
    {n : ℕ} (h : Ready P Q edge (stage P Q edge n)) :
    stage P Q edge n = Extends P Q :=
  le_antisymm (greatest P Q e t h) (survives P Q edge n (ready_extends P Q edge))

theorem finite_test [Finite V] [Finite W] (e : P.outputCount = Q.outputCount)
    (t : Tree P.bag edge Set.univ) :
    ∃ n, ∀ r : Rows V W k, InSpan P Q (operator r) ↔
      Supported (stage P Q edge n) r ∧ ∀ i j, edge i j → gap P Q i j r = 0 := by
  obtain ⟨n,h⟩ := stops P Q edge
  exact ⟨n,fun r => by rw [final_stage P Q edge e t h]; exact image_iff P Q e t r⟩

end Incidence.RootedPorts
