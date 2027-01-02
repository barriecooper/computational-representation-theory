module

public import CRT.Representations.Diagrams.Closing

/-! # Ideals of concrete diagrams and the scalar test

Represent a family on the generated hom spaces by a predicate on terms that
respects equality of their denotations. The scalar obstruction uses division.
-/

@[expose] public section
noncomputable section
namespace Incidence.Diagrams
open scoped TensorProduct
open TensorProduct
variable {k S I J W U : Type} [CommRing k] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U] {a b c d : Port}
  {M : Model k S I J W} {N : Model k S I J U} {q : W →ₗ[k] U}

/-- A linear tensor ideal on the concrete image. Membership is independent of
the chosen expression and allows arbitrary neighbours on either side. -/
structure Family (M : Model k S I J W) where
  has : {a b : Port} → Term k S I J a b → Prop
  congr : ∀ {a b} {f g : Term k S I J a b}, M.run f = M.run g → has f → has g
  zero : ∀ {a b}, has (.zero (a := a) (b := b))
  add : ∀ {a b} {f g : Term k S I J a b}, has f → has g → has (.add f g)
  scale : ∀ {a b} {f : Term k S I J a b} (t : k), has f → has (.scale t f)
  pre : ∀ {a b c} {f : Term k S I J a b} (g : Term k S I J c a), has f → has (.seq g f)
  post : ∀ {a b c} {f : Term k S I J a b} (g : Term k S I J b c), has f → has (.seq f g)
  left : ∀ {a b c d} {f : Term k S I J a b} (g : Term k S I J c d), has f → has (.par g f)
  right : ∀ {a b c d} {f : Term k S I J a b} (g : Term k S I J c d), has f → has (.par f g)

/-- The unit identity detects improper ideals. -/
def Family.Proper (L : Family M) : Prop := ¬ L.has (.ident (a := .unit))

/-- Tensor by the identity on the unit and use both unit constraints. -/
theorem Family.total (L : Family M) (e : L.has (.ident (a := .unit)))
    (f : Term k S I J a b) : L.has f := by
  apply L.congr _ (L.post .drop (L.pre .pad (L.right f e)))
  apply LinearMap.ext
  intro x
  exact one_smul k (M.run f x)

/-- The kernel is linear and closed on both sides for both operations. -/
def Respects.kernel (h : Respects M N q) (hq : Function.Surjective q) : Family M where
  has f := N.run f = 0
  congr := by
    intro a b f g e hf
    exact (h.unique hq g (N.run f) (fun x => by rw [← e, h.square])).trans hf
  zero := rfl
  add := by
    intro a b f g hf hg
    rw [Model.run, hf, hg, add_zero]
  scale := by
    intro a b f t hf
    rw [Model.run, hf, smul_zero]
  pre := by
    intro a b c f g hf
    rw [Model.run, hf, LinearMap.zero_comp]
  post := by
    intro a b c f g hf
    rw [Model.run, hf, LinearMap.comp_zero]
  left := by
    intro a b c d f g hf
    rw [Model.run, hf, TensorProduct.map_zero_right]
  right := by
    intro a b c d f g hf
    rw [Model.run, hf, TensorProduct.map_zero_left]

/-- Even when the new wire is zero, the empty boundary is still the base ring. -/
theorem Respects.proper [Nontrivial k] (h : Respects M N q)
    (hq : Function.Surjective q) : (h.kernel hq).Proper := by
  intro e
  exact one_ne_zero (α := k) (LinearMap.congr_fun (show N.run (.ident (a := .unit)) = 0 from e) 1)

/-- Exactly the killed vectors give zero state maps. -/
theorem Respects.state_kernel (h : Respects M N q)
    (hq : Function.Surjective q) (x : S) :
    (h.kernel hq).has (.put x) ↔ q (M.state x) = 0 := by
  rw [h.state]
  constructor
  · intro e
    have t := LinearMap.congr_fun (show N.run (.put x) = 0 from e) 1
    exact (one_smul k (N.state x)).symm.trans t
  · intro e
    apply LinearMap.ext
    intro t
    change t • N.state x = (0 : U)
    rw [e,smul_zero]

section
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
    {P : Model K S I J V} {L : Family P}

/-- A proper concrete ideal over a field cannot contain a detectable sandwich. -/
theorem Family.vanish (hl : L.Proper) {f : Term K S I J a b} (hf : L.has f)
    (x : Term K S I J .unit a) (y : Term K S I J b .unit) :
    P.run ((x.seq f).seq y) 1 = 0 := by
  let g := (x.seq f).seq y
  by_contra hn
  apply hl
  apply L.congr _ (L.scale (P.run g 1)⁻¹ (L.post y (L.pre x hf)))
  apply LinearMap.ext
  intro t
  change (P.run g 1)⁻¹ * P.run g t = t
  have e : P.run g t = t * P.run g 1 :=
    (congrArg (P.run g) (mul_one (t : K))).symm.trans (map_smul (P.run g) t 1)
  rw [e, mul_left_comm, inv_mul_cancel₀ hn, mul_one]

end
end Incidence.Diagrams
