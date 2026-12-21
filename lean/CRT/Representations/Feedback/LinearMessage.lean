module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Sufficient linear messages

Take the whole vector space as the domain. Stack heterogeneous readers
with `LinearMap.pi`. A single encoder is fixed before any request.
Use `factor` on its reachable image, `universal` for the canonical
comparison and `packet` for a choice of scalar coordinates. No decoder
on unused messages or distinguished lift to the original state is needed.
-/

@[expose] public section

noncomputable section
namespace Incidence.LinearMessage

open LinearMap Module

variable {F V M Y Z : Type} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup M] [Module F M]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]
  (E : V →ₗ[F] M) (A : V →ₗ[F] Y)

/-- All requested outputs must be recoverable by one linear map on actual packets. -/
def Supplies : Prop := ∃ D : range E →ₗ[F] Y, ∀ x, D (E.rangeRestrict x) = A x

/-- Transfer through the first isomorphism theorem, without choosing preimages. -/
def decode (h : ker E ≤ ker A) : range E →ₗ[F] Y :=
  ((ker E).liftQ A h).comp E.quotKerEquivRange.symm.toLinearMap

/-- Decoding is correct on every source state. -/
theorem decode_send (h : ker E ≤ ker A) (x : V) :
    decode E A h (E.rangeRestrict x) = A x := by
  unfold decode
  rw [comp_apply,LinearEquiv.coe_coe]
  change (ker E).liftQ A h (E.quotKerEquivRange.symm ⟨E x,_⟩) = _
  rw [quotKerEquivRange_symm_apply_image]
  rfl

/-- Sufficiency is precisely invisibility of all discarded directions. -/
theorem factor : Supplies E A ↔ ker E ≤ ker A := by
  constructor
  · rintro ⟨D,h⟩ x hx
    have t : E.rangeRestrict x = 0 := Subtype.ext (mem_ker.mp hx)
    rw [mem_ker, ← h,t,map_zero]
  · exact fun h => ⟨decode E A h,decode_send E A h⟩

/-- Reachable packets determine the decoder uniquely. -/
theorem unique (D G : range E →ₗ[F] Y)
    (h : ∀ x, D (E.rangeRestrict x) = G (E.rangeRestrict x)) : D = G := by
  apply LinearMap.ext
  rintro ⟨_,x,rfl⟩
  exact h x

/-- Simultaneous factorisation for readers with different output spaces.
The same encoder precedes the selection of the reader. -/
theorem family {I : Type} {B : I → Type} [∀ i, AddCommGroup (B i)] [∀ i, Module F (B i)]
    (R : ∀ i, V →ₗ[F] B i) :
    (∀ i, Supplies E (R i)) ↔ ker E ≤ ker (LinearMap.pi R) := by
  simp only [factor,ker_pi,le_iInf_iff]

/-- Every sufficient image maps onto the canonical quotient in exactly
one way commuting with encoding. -/
theorem universal (h : Supplies E A) :
    ∃! D : range E →ₗ[F] V ⧸ ker A,
      Function.Surjective D ∧ ∀ x, D (E.rangeRestrict x) = (ker A).mkQ x := by
  obtain ⟨D,hD⟩ := (factor E (ker A).mkQ).mpr (by rw [Submodule.ker_mkQ]; exact (factor E A).mp h)
  refine ⟨D,⟨?_,hD⟩,fun G g => unique E G D fun x => (g.2 x).trans (hD x).symm⟩
  intro q
  obtain ⟨x,rfl⟩ := (ker A).mkQ_surjective q
  exact ⟨_,hD x⟩

/-- Recovering the original state, rather than some lift, requires injectivity. -/
theorem original : Supplies E (LinearMap.id : V →ₗ[F] V) ↔ Function.Injective E := by
  rw [factor,ker_id,le_bot_iff,ker_eq_bot]


/-- Scalar coordinates in the reachable image, ignoring unused ambient space. -/
abbrev price (f : V →ₗ[F] Y) := finrank F (range f)

/-- The quotient and stacked rank give the same price. -/
theorem quotient_price : finrank F (V ⧸ ker A) = price A :=
  A.quotKerEquivRange.finrank_eq

variable [FiniteDimensional F V]
/-- No sufficient reachable packet can have smaller dimension. -/
theorem lower (h : Supplies E A) : price A ≤ price E := by
  have := Submodule.finrank_mono ((factor E A).mp h)
  have := E.finrank_range_add_finrank_ker
  have := A.finrank_range_add_finrank_ker
  unfold price
  omega

/-- At the lower bound the discarded directions are exactly the invisible ones. -/
theorem tight (h : Supplies E A) : price E = price A ↔ ker E = ker A := by
  have t := E.finrank_range_add_finrank_ker
  have s := A.finrank_range_add_finrank_ker
  unfold price
  constructor
  · intro eq
    exact Submodule.eq_of_le_of_finrank_le ((factor E A).mp h) (by omega)
  · intro eq
    rw [eq] at t
    omega

/-- A minimal encoder's image is canonically isomorphic to the quotient.
The isomorphism is forced by its action on encoded states. -/
theorem minimal (h : Supplies E A) (p : price E = price A) :
    ∃ e : range E ≃ₗ[F] V ⧸ ker A, ∀ x, e (E.rangeRestrict x) = (ker A).mkQ x := by
  have eq := (tight E A h).mp p
  generalize ker A = K at *
  subst K
  exact ⟨E.quotKerEquivRange.symm,fun x => quotKerEquivRange_symm_apply_image E x _⟩

/-- A basis of reachable outputs gives an actual finite tuple of field elements. -/
def packet : V →ₗ[F] (Fin (price A) → F) :=
  (finBasis F (range A)).equivFun.toLinearMap.comp A.rangeRestrict

/-- Unpack any coordinate tuple to its reachable joint output. -/
def unpack : (Fin (price A) → F) →ₗ[F] Y :=
  (range A).subtype.comp (finBasis F (range A)).equivFun.symm.toLinearMap

/-- The basis-dependent protocol attains the rank bound. -/
theorem roundtrip (x : V) : unpack A (packet A x) = A x := by
  simp [unpack,packet]

/-- Every transmitted tuple is reachable. -/
theorem onto : Function.Surjective (packet A) := by
  intro z
  obtain ⟨⟨_,x,rfl⟩,hx⟩ := (finBasis F (range A)).equivFun.surjective z
  exact ⟨x,hx⟩

/-- Coordinate choice discards exactly the common kernel. -/
theorem packet_ker : ker (packet A) = ker A := by
  ext x
  rw [mem_ker,mem_ker]
  exact ⟨fun h => by rw [← roundtrip A x,h,map_zero],
    fun h => by
      have t : A.rangeRestrict x = 0 := Subtype.ext h
      rw [packet,comp_apply,t,map_zero]⟩

/-- A k-coordinate linear transmission has room for at most k independent directions. -/
theorem width {k : ℕ} (B : V →ₗ[F] (Fin k → F)) (h : Supplies B A) :
    price A ≤ k := by
  apply (lower B A h).trans
  simpa using (Submodule.finrank_le (range B))

/-- Adding a demand is free precisely when the old packet supplies it.
In particular zero and duplicate demands require no extra coordinates. -/
theorem free (B : V →ₗ[F] Z) : price (A.prod B) = price A ↔ Supplies A B := by
  have h : Supplies (A.prod B) A := (factor _ _).mpr (by rw [ker_prod]; exact inf_le_left)
  rw [tight _ _ h,ker_prod,inf_eq_left,factor]

/-- A silent reader needs no field elements. -/
theorem silent : price (0 : V →ₗ[F] Y) = 0 := by
  simp [price]

end Incidence.LinearMessage
