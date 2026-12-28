module

public import CRT.Algebraic.Observation.PairGraph

/-!
# Low local cost and high global cost

The window family ranges from isolated axes to the complete graph.
The five-cycle needs a second product despite having no triangle.
-/

@[expose] public section
noncomputable section
namespace Incidence.Radial
variable {n k c : ℕ}

/-- Observe both coordinates together when they fit in one window of
width c. The diagonal readings are present for every width. -/
def window (n c : ℕ) (i j : Fin n) :=
  i ≠ j ∧ i.val < j.val+c ∧ j.val < i.val+c

/-- Width c forces c orthogonal directions. Reuse one color per residue. -/
theorem windowPrice (a : 0 < c) (b : c ≤ n) :
    Fits (window n c) k ↔ c ≤ 2*k := by
  apply sandwich (Fin.castLE b) (Fin.castLE_injective _)
    _ (fun i => ⟨i.val % c,Nat.mod_lt _ a⟩)
  · rintro i j ⟨ne,l,r⟩ h
    have eq : i.val % c = j.val % c := congrArg Fin.val h
    have h1 := Nat.mod_add_div i.val c
    have h2 := Nat.mod_add_div j.val c
    rcases lt_trichotomy (i.val/c) (j.val/c) with t|t|t
    · have := Nat.mul_le_mul_left c (show i.val/c+1 ≤ j.val/c from t)
      rw [Nat.mul_add,Nat.mul_one] at this
      omega
    · rw [t] at h1
      omega
    · have := Nat.mul_le_mul_left c (show j.val/c+1 ≤ i.val/c from t)
      rw [Nat.mul_add,Nat.mul_one] at this
      omega
  · intro i j h
    simp only [window,Fin.val_castLE]
    exact ⟨(Fin.castLE_injective b).ne h,by omega,by omega⟩

/-- A triangle-free obstruction. -/
def pentagon (i j : Fin 5) := j = i+1 ∨ i = j+1

/-- Every individual edge admits one product, but this cycle forces two. -/
theorem pentagonPrice : ¬Fits pentagon 1 ∧ Fits pentagon 2 := by
  constructor
  · intro h
    obtain ⟨f,p⟩ := (twoColors (E := pentagon) (by
      intro i; unfold pentagon; fin_cases i <;> decide)).mp h
    have a := p 0 1 (by exact Or.inl rfl)
    have b := p 1 2 (by exact Or.inl rfl)
    have c := p 2 3 (by exact Or.inl rfl)
    have d := p 3 4 (by exact Or.inl rfl)
    have e := p 4 0 (by exact Or.inl rfl)
    omega
  · apply coloring ![0,1,0,1,(2:Fin 3)] _ (by decide)
    intro i j
    fin_cases i <;> fin_cases j <;> simp [pentagon]

end Incidence.Radial
