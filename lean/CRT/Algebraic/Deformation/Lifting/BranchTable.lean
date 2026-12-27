module

public import CRT.Algebraic.Deformation.Lifting.BranchBudget
public import CRT.Algebraic.Deformation.Lifting.BranchMinors

/-!
# From cubic line tests to minimum cost
Peel a simplicial edge and extend a potential at its unused endpoint.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Branch
open Matrix Module RegularShear
variable {t m k : ℕ}

variable (G : Diagram t m)

/-- Each nonempty principal subtable has a row whose neighbours form a clique. -/
def Peel : Prop :=
  let A := fun e f => Flat G (fun i => i = e ∨ i = f)
  ∀ S : Finset (Fin m), S.Nonempty → ∃ e ∈ S,
    ∀ f ∈ S.erase e, ∀ g ∈ S.erase e, A e f → A e g → A f g

/-- The marked test certifies simultaneous integration for arbitrary edge data. -/
theorem forestOfTable (h : Peel G) : Forest G := by
  apply (allIff G).mp
  intro x
  suffices ∀ S : Finset (Fin m), ∃ p, ∀ f ∈ S, diff G p f = x f by
    obtain ⟨p,hp⟩ := this Finset.univ
    exact ⟨p,funext fun f => hp f (Finset.mem_univ _)⟩
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · exact ⟨0,by simp⟩
    obtain ⟨e,he,cl⟩ := h S hs
    obtain ⟨p,hp⟩ := ih _ (Finset.erase_ssubset he)
    change ∀ f ∈ S.erase e, p (G.src f) - p (G.dst f) = x f at hp
    by_cases a : ∃ f ∈ S.erase e, G.src f = G.src e
    · obtain ⟨f,hf,af⟩ := a
      have free (g) (hg : g ∈ S.erase e) : G.dst g ≠ G.dst e := by
        intro bg
        have c := (lineIff G f g).mp (cl f hf g hg ((lineIff G _ _).mpr (.inl af.symm))
          ((lineIff G _ _).mpr (.inr bg.symm)))
        rcases c with c|c
        · exact (Finset.mem_erase.mp hg).1 (G.simple g e bg (c.symm.trans af))
        · exact (Finset.mem_erase.mp hf).1 (G.simple f e (c.trans bg) af)
      refine ⟨fun i => if i = G.dst e then p (G.src e) - x e else p i, ?_⟩
      intro g hg
      by_cases b : g = e
      · subst g; simp [diff,G.apart]
      have r := Finset.mem_erase.mpr ⟨b,hg⟩
      simpa [diff,G.apart,free g r] using hp g r
    · push Not at a
      refine ⟨fun i => if i = G.src e then x e + p (G.dst e) else p i, ?_⟩
      intro g hg
      by_cases b : g = e
      · subst g; simp [diff,(G.apart e e).symm]
      have r := Finset.mem_erase.mpr ⟨b,hg⟩
      simpa [diff,(G.apart e g).symm,a g r] using hp g r

/-- Full marked list, from ordered cubic tests through the paired chart. -/
theorem tableMinimum (h : Peel G) :
    IsLeast {r | (twice G).slices ∈ budget true (t+t) (m+1) r} t :=
  ownMinimum G (forestOfTable G h)

end Incidence.BilinearTensor.Branch
