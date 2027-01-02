module

public import CRT.Algebraic.Observation.TiltMargin
public import CRT.Algebraic.Observation.ChoiceRisk

/-!
# A reliability signal at fixed frequency

Use p for the ordinary flip probability, so the odds are p/(1-p).
The signal occurs one quarter of the time under every law. The two
posterior computations below hold for every interior p. The sign
itself is part of both histories and may be used asymmetrically.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Fair
open Finset
open scoped Classical

namespace Reliability

/-- Supplied sign, exception flag and hidden flip. -/
abbrev World := Bool × Bool × Bool

/-- The ordinary conditional flip probability. -/
structure Bias where
  /-- Interior probabilities ensure full support. -/
  p : ℝ
  pos : 0 < p
  small : p < 1

/-- The hidden bit that the last query reveals. -/
def truth (s : World) := if s.2.2 then !s.1 else s.1

/-- Numerical interpretation of a bit. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- The target is a unit sign. -/
def target (s : World) := sign (truth s)

/-- The enhanced purchase reveals the flag as well as the supplied sign. -/
def flag (s : World) := (s.1,s.2.1)

/-- The first package sees the supplied sign only. -/
def blind (s : World) := s.1

/-- Conditional tilt, preserving the marginal on the two visible bits. -/
def law (a : Bias) : Law World where
  mass s := if s.2.1 then 1/16 else 3/8 * (if s.2.2 then a.p else 1-a.p)
  pos s := by
    have := a.pos
    have h := sub_pos.mpr a.small
    split_ifs <;> positivity
  total := by simp [World,Fintype.sum_prod_type]; ring

/-- Mean on a sign history. -/
def coarse (a : Bias) (s : World) := sign s.1 * (3/4*(1-2*a.p))

/-- Mean conditional on the flag. -/
def fine (a : Bias) (s : World) := if s.2.1 then 0 else sign s.1 * (1-2*a.p)

/- A visible test can drop the hidden flip. -/
private theorem clearFlip {g : World → ℝ} (h : Determines flag g) (b c : Bool) :
    g (b,c,true) = g (b,c,false) := h _ _ rfl

/- The blind reader must also drop the exception flag. -/
private theorem clearBoth {g : World → ℝ} (h : Determines blind g) (b c d : Bool) :
    g (b,c,d) = g (b,false,false) := h _ _ rfl

/-- Normal equations on both sign histories, with arbitrary test values. -/
theorem blindPost (a : Bias) : (law a).Projection blind target (coarse a) := by
  refine ⟨fun x y h => by simp [coarse,show x.1 = y.1 from h],?_⟩
  intro g h
  simp [Law.pairing,law,World,Fintype.sum_prod_type,target,
    truth,sign,coarse,clearBoth h]
  ring

/-- The posterior is exactly zero in the exceptional cell. -/
theorem flagPost (a : Bias) : (law a).Projection flag target (fine a) := by
  refine ⟨?_,?_⟩
  · intro x y h
    simp [flag] at h
    simp [fine,h.1,h.2]
  · intro g h
    simp [Law.pairing,law,World,Fintype.sum_prod_type,target,
      truth,sign,fine,clearFlip h]
    ring

/-- On a unit sign the conditional residual variance is one minus
the square of the conditional mean. -/
theorem variance {T : Type} {o : World → T} {m : World → ℝ} {a : Bias}
    (h : (law a).Projection o target m) :
    (law a).Projection o (fun s => (target s-m s)^2) (fun s => 1-(m s)^2) := by
  refine ⟨fun x y e => by simp only [show m x = m y from h.seen x y e],?_⟩
  intro g hg
  have z := h.normal (fun s => -2*m s*g s) (fun x y e => by
    simp only [show m x = m y from h.seen x y e,show g x = g y from hg x y e])
  rw [← z]
  apply sum_congr rfl
  intro s _
  simp only [Pi.sub_apply,target,sign]
  split <;> ring

/-- Reference for the conditional tilt, with fair flips everywhere. -/
def fair : Bias := ⟨1/2,by norm_num,by norm_num⟩

/-- Ordinary flip odds one to three. -/
def reliable : Bias := ⟨1/4,by norm_num,by norm_num⟩

/-- The likelihood ratio with respect to fair flips. In particular the
normalising factor in the exceptional cell is unchanged. -/
def ratio (a : Bias) (s : World) :=
  if s.2.1 then 1 else if s.2.2 then 2*a.p else 2*(1-a.p)

/-- Relative to the reference this is a genuine likelihood. -/
theorem density (a : Bias) : Law.Density (law fair) (law a) (ratio a) := by
  intro s
  simp only [law,fair,ratio]
  split_ifs <;> ring

end Reliability

end Incidence.Transcript.Fair
