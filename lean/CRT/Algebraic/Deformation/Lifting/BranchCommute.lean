module

public import CRT.Algebraic.Deformation.Lifting.BranchAction

/-!
# Single modules and commuting projections
Connectivity is expressed by cuts. A commuting matrix has constant diagonal
and only source-to-sink off-diagonal entries. The conclusion includes one vertex.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Branch
open Matrix Module RegularShear
variable {t m k : ℕ}

variable (G : Diagram t m)

/-- Connectivity by absence of a separating cut. -/
def Connected : Prop := ∀ P : Fin t → Prop,
  (∀ e, P (G.src e) ↔ P (G.dst e)) → ∀ i j, P i → P j

/-- Commutation with every generator of the single radical. -/
def Central (P : Sq t) : Prop := ∀ e, P * Matrix.single (G.dst e) (G.src e) 1 =
    Matrix.single (G.dst e) (G.src e) 1 * P

/-- Commuting with every represented element suffices. -/
theorem centralOfAct {P : Sq t} (h : ∀ u, P * (rep G).act u = (rep G).act u * P) :
    Central G P := by
  intro e
  have eq : (rep G).act (Fin.cons 0 (Pi.single e 1)) = Matrix.single (G.dst e) (G.src e) 1 := by
    change (0:ℂ) • (1 : Sq t) + arrows G (edges (Fin.cons 0 (Pi.single e 1))) = _
    simp [show edges (m := m) (Fin.cons 0 (Pi.single e 1)) = Pi.single e 1 by
      funext i;simp [edges],arrowUnit]
  rw [← eq,h]

/-- Entrywise commutation isolates a sink column and a source row. -/
theorem centralEntry {P : Sq t} (h : Central G P) (e : Fin m) (i j : Fin t) :
    (if G.src e = j then P i (G.dst e) else 0) =
    (if G.dst e = i then P (G.src e) j else 0) := by
  have w := congrArg (fun A : Sq t => A i j) (h e)
  simp only [Matrix.mul_apply] at w
  rw [Finset.sum_eq_single (G.dst e),Finset.sum_eq_single (G.src e)] at w
  · simpa [single_apply] using w
  · intro b _ ne;simp [Ne.symm ne]
  · simp
  · intro b _ ne;simp [Ne.symm ne]
  simp

/-- Connectivity propagates the scalar to every vertex. -/
theorem constantDiagonal (c : Connected G) {P : Sq t} (h : Central G P) (i j : Fin t) :
    P i i = P j j := by
  refine c (fun x => P i i = P x x) ?_ i j rfl
  intro e
  have w : P (G.dst e) (G.dst e) = P (G.src e) (G.src e) := by
    simpa using centralEntry G h e (G.dst e) (G.src e)
  rw [w]

private theorem used (c : Connected G) {i j : Fin t} (ne : i ≠ j) :
    (∃ e, G.src e = i) ∨ ∃ e, G.dst e = i := by
  by_contra! h
  exact ne (c (fun a => i = a) (fun e => by simp [Ne.symm (h.1 e),Ne.symm (h.2 e)]) i j rfl)

/-- Every off-diagonal commuting entry goes from a source to a sink.
It need not itself be an edge of the diagram. -/
theorem offBlock (c : Connected G) {P : Sq t} (h : Central G P) {i j : Fin t}
    (ne : i ≠ j) (p : P i j ≠ 0) : (∃ e, G.dst e = i) ∧ ∃ e, G.src e = j := by
  constructor
  · rcases used G c ne with ⟨e,rfl⟩|a
    · have w := centralEntry G h e (G.dst e) j
      simp [ne] at w
      exact (p w.symm).elim
    exact a
  rcases used G c ne.symm with a|⟨e,rfl⟩
  · exact a
  have w := centralEntry G h e i (G.src e)
  simp [Ne.symm ne,p] at w

/-- A connected single action admits no nontrivial commuting idempotent.
The double does admit the projection onto the first copy. -/
theorem indecomposable (c : Connected G) {P : Sq t} (h : Central G P) (idp : P*P = P) :
    P = 0 ∨ P = 1 := by
  by_cases h0 : ∀ i, P i i = 0
  · left
    ext i j
    rw [← idp,Matrix.mul_apply,Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro a _
    by_contra q
    obtain ⟨x,y⟩ := mul_ne_zero_iff.mp q
    obtain ⟨e,r⟩ := (offBlock G c h (by rintro rfl;exact x (h0 _)) x).2
    obtain ⟨f,s⟩ := (offBlock G c h (by rintro rfl;exact y (h0 _)) y).1
    exact G.apart e f (r.trans s.symm)
  push Not at h0
  obtain ⟨b,nb⟩ := h0
  have d (i) : P i i = 1 := by
    have e := congrArg (fun M : Sq t => M i i) idp
    simp only [Matrix.mul_apply] at e
    rw [Finset.sum_eq_single i] at e
    · exact (mul_eq_left₀ (show P i i ≠ 0 by rw [constantDiagonal G c h i b];exact nb)).mp e
    · intro a _ ne
      by_contra q
      obtain ⟨x,y⟩ := mul_ne_zero_iff.mp q
      obtain ⟨e,r⟩ := (offBlock G c h ne.symm x).2
      obtain ⟨f,s⟩ := (offBlock G c h ne y).1
      exact G.apart e f (r.trans s.symm)
    simp
  right
  have z : (1-P)*(1-P) = (0 : Sq t) := by
    ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro a _
    by_contra q
    obtain ⟨x,y⟩ := mul_ne_zero_iff.mp q
    have l : i ≠ a := by rintro rfl;simp [d] at x
    have r : a ≠ j := by rintro rfl;simp [d] at y
    simp [l,r] at x y
    obtain ⟨e,u⟩ := (offBlock G c h l x).2
    obtain ⟨f,v⟩ := (offBlock G c h r y).1
    exact G.apart e f (u.trans v.symm)
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,idp,Matrix.one_mul,Matrix.mul_one,
    Matrix.one_mul,sub_self,sub_zero] at z
  exact (sub_eq_zero.mp z).symm

end Incidence.BilinearTensor.Branch
