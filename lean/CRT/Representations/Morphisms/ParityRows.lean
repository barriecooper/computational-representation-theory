module

public import CRT.Representations.Morphisms.ParityPorts

/-! # The complete parity row image in both coordinate systems -/

@[expose] public section
noncomputable section
namespace Incidence.RootedPorts.Parity
open Tables Tables.Affine
open scoped Classical
variable {V I k : Type} [Field k] (p : I → Fin 3 → V)

def label : Target → Pair := Sum.elim (fun a _ => a) id

def put (v : V ⊕ I) (a : Pair) : Target :=
  v.elim (fun _ => .inl (a false)) (fun _ => .inr a)

abbrev raw (v : V ⊕ I) := ⇑(observeAt p v)

def tables (r : Rows (V ⊕ I) Target k) := fun v => send label (r v)

def Shaped (r : Rows (V ⊕ I) Target k) :=
  ∀ v, send (put v) (tables r v) = r v


theorem read_rows (m : space p →₀ k) :
    tables (rows (layer p) target (send (assign p) m)) =
      Tables.marginal (raw p) m := by
  funext v
  change send label (send (fun f : Arrow p => f.vertex v) (send (assign p) m)) = _
  rw [compose,compose]
  cases v <;> rfl

theorem write_rows (m : space p →₀ k) (v : V ⊕ I) :
    send (put v) (Tables.marginal (raw p) m v) =
      rows (layer p) target (send (assign p) m) v := by
  change send _ (send (raw p v) m) = send (fun f : Arrow p => f.vertex v) (send _ m)
  rw [compose,compose]
  apply congrArg (fun g => send g m)
  funext s
  cases v <;> rfl

theorem row_image (r : Rows (V ⊕ I) Target k) :
    r ∈ LinearMap.range (rows (layer p) target) ↔
      Shaped r ∧ tables r ∈ LinearMap.range (Tables.marginal (raw p)) := by
  constructor
  · rintro ⟨m,rfl⟩
    have e : send (assign p) (send (decode p) m) = m := by
      rw [compose]
      exact identity _ (assign_decode p) m
    rw [← e,read_rows]
    refine ⟨?_,_,rfl⟩
    intro v
    rw [read_rows,write_rows]
  rintro ⟨shape,m,e⟩
  refine ⟨send (assign p) m,funext fun v => ?_⟩
  rw [← write_rows,e,shape v]

def readImage :
    LinearMap.range (rows (k := k) (layer p) target) →ₗ[k]
      LinearMap.range (Tables.marginal (k := k) (raw p)) where
  toFun r := ⟨tables r.val,((row_image p r.val).mp r.property).2⟩
  map_add' r s := Subtype.ext (funext fun v => map_add (send label) (r.val v) (s.val v))
  map_smul' c r := Subtype.ext (funext fun v => map_smul (send label) c (r.val v))

theorem row_rank :
    Module.finrank k (LinearMap.range (rows (k := k) (layer p) target)) =
      Module.finrank k (LinearMap.range (Tables.marginal (k := k) (raw p))) := by
  have h : Function.Bijective (readImage (k := k) p) := by
    constructor
    · intro r s eq
      have a := ((row_image p r.val).mp r.property).1
      have b := ((row_image p s.val).mp s.property).1
      have e : tables r.val = tables s.val := congrArg Subtype.val eq
      exact Subtype.ext (funext fun v => (a v).symm.trans
        ((congrArg (send (put v)) (congrFun e v)).trans (b v)))
    rintro ⟨_,m,rfl⟩
    exact ⟨⟨_,⟨send (assign p) m,rfl⟩⟩,Subtype.ext (read_rows p m)⟩
  exact (LinearEquiv.ofBijective _ h).finrank_eq

theorem origin : observe (fun _ => 0) (observeAt p) = raw p := by
  funext v x
  exact zero_add _

variable [Finite V]

theorem sign_rows (two : (2 : k) ≠ 0) (r : Rows (V ⊕ I) Target k) :
    InSpan (layer p) target (operator r) ↔
      Shaped r ∧ ∀ u v, frequency (observeAt p) u = frequency (observeAt p) v →
        adjusted (fun _ => 0) (tables r) u = adjusted (fun _ => 0) (tables r) v := by
  rw [span_iff,row_image,← origin,sign_image _ _ two]

theorem sign_row_rank (two : (2 : k) ≠ 0) :
    Module.finrank k (LinearMap.range (rows (k := k) (layer p) target)) =
      Nat.card (Set.range (frequency (observeAt p))) := by
  rw [row_rank,← origin,sign_rank _ _ two]

abbrev localBits (_ : V ⊕ I) := bits Bool

variable {D : Type} [Finite D] (e : space p ≃ Set D)

theorem moment_rows (r : Rows (V ⊕ I) Target k) :
    obstruction (layer p) target r = 0 ↔
      Shaped r ∧ ∀ c : Index (fun _ : V ⊕ I => Bool) →₀ k,
        Finsupp.linearCombination k (expand (raw p) localBits k e) c = 0 →
        Finsupp.linearCombination k (localMom localBits (tables r)) c = 0 := by
  rw [obstruction_zero,span_iff,row_image,moment_image _ _ e]

theorem moment_row_rank :
    Module.finrank k (LinearMap.range (rows (k := k) (layer p) target)) =
      Module.finrank k (Submodule.span k (Set.range (expand (raw p) localBits k e))) := by
  rw [row_rank,moment_rank _ _ e]

end Incidence.RootedPorts.Parity
