module

public import CRT.Representations.Feedback.PricedDefect

/-!
# Four traversals and a delayed observation

All edges of the square except the right edge are identities. The tree
uses the bottom, left and top. The client works over any field, including
the two-element field. The right edge adds the first coordinate to the second.
-/

@[expose] public section

noncomputable section
namespace Incidence.Connection.Square

open LinearMap LinearMessage

variable (F : Type) [Field F]

/-- The single editable transport, with subtraction on the reverse edge. -/
def shear : (F × F) ≃ₗ[F] (F × F) where
  toFun z := (z.1,z.2 + z.1)
  invFun z := (z.1,z.2 - z.1)
  left_inv z := by simp
  right_inv z := by simp
  map_add' x y := by simp [add_add_add_comm]
  map_smul' k x := by simp [mul_add]

/-- A horizontal or vertical arrow at offset zero or one. -/
def src (e : Bool × Bool) := if e.1 then (e.2,false) else (false,e.2)

/-- Both directions point towards the opposite corner. -/
def dst (e : Bool × Bool) := if e.1 then (e.2,true) else (true,e.2)

/-- Start at the bottom left and follow the three fixed edges. -/
def tree : ∀ i, Walk src dst (false,false) i
  | (false,false) => .stay _
  | (true,false) => .edge (false,false)
  | (false,true) => .edge (true,false)
  | (true,true) => .join (.edge (true,false)) (.edge (false,true))

/-- Only the remaining vertical edge changes the state. -/
def maps (e : Bool × Bool) :=
  if e.1 && e.2 then shear F else LinearEquiv.refl F (F × F)

/-- Physical loop compared to a stationary reference. -/
def circuit := based tree (.edge (true,true))

/-- The priced matrix really is the transport round the square. -/
theorem action : carry (maps F) circuit = shear F := by
  apply LinearEquiv.ext
  intro x
  rfl

/-- Pay for two steps out and two back, plus one preparation. -/
def overhead (prep d : ℕ) := prep + toll (fun _ => d) circuit

/-- The single future instruction exchanges the coordinates. -/
def swap (_ : Unit) := (LinearEquiv.prodComm F F F).toLinearMap

/-- Read the first coordinate only. -/
def read (_ : Unit) := LinearMap.fst F F F

/-- No reusable path-independent packet survives the swap promise. -/
theorem impossible : ¬ loops (maps F) src dst (false,false) ≤
    ker (future (swap F) (read F ())) := by
  intro h
  have m := h (le_iSup (fun w : Walk src dst (false,false) (false,false) =>
    defect (carry (maps F) w).toLinearMap LinearMap.id) circuit
    (show (carry (maps F) circuit (1,0) - (1,0)) ∈
      defect (carry (maps F) circuit).toLinearMap LinearMap.id from ⟨(1,0),rfl⟩))
  have bad := (invisible _ _ _).mp m [()]
  rw [action] at bad
  change (0 : F) + 1 - 0 = 0 at bad
  simp at bad

/-- Price response for arbitrary traversal, preparation, swap, read and comparison
charges. The same number is the least scalar width of an invertible correction. -/
theorem threshold (prep d u v f b : ℕ) :
    visible (residual (swap F) (read F) (fun _ => u) (fun _ => v) f (overhead prep d) b)
      ((carry (maps F) circuit).toLinearMap - LinearMap.id) =
    if prep + 4*d + (2*u + 2*v + f) ≤ b then 1 else 0 := by
  have one : price ((shear F).toLinearMap - LinearMap.id) ≤ 1 := by
    have h : Supplies (read F ()) ((shear F).toLinearMap - LinearMap.id) := by
      apply (factor _ _).mpr
      intro x hx
      have z : x.1 = 0 := mem_ker.mp hx
      apply mem_ker.mpr
      change (x.1,x.2+x.1) - x = 0
      simp [z,Prod.ext_iff]
    exact (lower _ _ h).trans (by simpa using (Submodule.finrank_le (range (read F ()))))
  rw [action,delayed _ _ _ _ _ _ () () _ _ (fun _ => le_rfl) (fun _ => le_rfl)
    one (fun _ _ => rfl) ⟨(1,0),by change (0 : F) + 1 ≠ 0; simp⟩]
  have e : overhead prep d = prep + 4*d := by
    change prep + ((d+d)+(d+d)) = _
    omega
  rw [e]

end Incidence.Connection.Square
