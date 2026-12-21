module

public import CRT.Representations.Morphisms.SignBasis

/-! # Affine marginal tables in sign coordinates

Pull each local binary character back through the linear part of an affine observation. The
translation only changes its sign. Over a coefficient field in which two is nonzero these
characters separate tables and repeated frequencies account for the rank loss.
-/

@[expose] public section
noncomputable section
namespace Incidence.Tables.Affine
open Finsupp Module
open scoped Classical
variable {S I J k : Type} [Field k]

variable {H : Type} [AddCommGroup H] [Module Bit H]

variable {Y : I → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module Bit (Y i)]
  (b : ∀ i, Y i) (L : ∀ i, H →ₗ[Bit] Y i)

abbrev Freq (Y : I → Type) [∀ i, AddCommGroup (Y i)] [∀ i, Module Bit (Y i)] :=
  Σ i, Dual Bit (Y i)

def observe (i : I) (h : H) := b i + L i h
/-- A local linear test becomes a global frequency by composition. Different observations may
therefore measure the same character. -/
def frequency (u : Freq Y) := u.2.comp (L u.1)

/-- Undo the phase from the affine offset before comparing two local Walsh coefficients.
Comparing raw coefficients would ignore a possible sign change. -/
def adjusted (t : ∀ i, Y i →₀ k) (u : Freq Y) :=
  phase k (u.2 (b u.1)) * walsh k (t u.1) u.2

theorem sign_push (m : H →₀ k) (u : Freq Y) :
    adjusted b (marginal (observe b L) m) u = walsh k m (frequency L u) := by
  change phase k _ * linearCombination k (signs k u.2) (send (observe b L u.1) m) =
    linearCombination k (signs k (frequency L u)) m
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add m n a c => rw [map_add,map_add,map_add,mul_add,a,c]
  | single x c =>
    simp only [send,lmapDomain_apply,mapDomain_single,linearCombination_single,
      smul_eq_mul,signs,observe,map_add,phase_add,frequency,LinearMap.comp_apply]
    rw [mul_left_comm,phase_cancel]

variable [∀ i, Finite (Y i)] (two : (2 : k) ≠ 0)
include two in
theorem adjusted_inj : Function.Injective (adjusted (k := k) b) := by
  intro t s e
  funext i
  apply (walsh_bijective two).1
  funext a
  have h := congrFun e ⟨i,a⟩
  unfold adjusted at h
  simpa only [phase_cancel] using congrArg (fun z => phase k (a (b i)) * z) h

variable [Finite H]

include two in
/-- Away from characteristic two, equality of adjusted coefficients at repeated frequencies is
sufficient for a joint table. The proof fills unspecified frequencies and inverts the Walsh
transform. -/
theorem sign_image (t : ∀ i, Y i →₀ k) :
    t ∈ LinearMap.range (marginal (observe b L)) ↔
      ∀ u v, frequency L u = frequency L v → adjusted b t u = adjusted b t v := by
  constructor
  · rintro ⟨m,rfl⟩ u v e
    rw [sign_push,sign_push,e]
  intro h
  let g : Dual Bit H → k := fun a =>
    if e : a ∈ Set.range (frequency L) then adjusted b t e.choose else 0
  obtain ⟨m,hm⟩ := (walsh_bijective two).2 g
  refine ⟨m,adjusted_inj b two (funext fun u => ?_)⟩
  rw [sign_push,hm]
  have e : frequency L u ∈ Set.range (frequency L) := ⟨u,rfl⟩
  simp only [g,dite_eq_left e]
  exact h _ _ e.choose_spec

include two in
/-- Count distinct pulled-back frequencies for finite binary observation spaces when two is
nonzero in the coefficient field. In characteristic two the signs of zero and one coincide,
so the sign transform loses information. Use squarefree tests instead. -/
theorem sign_rank :
    finrank k (LinearMap.range (marginal (k := k) (observe b L))) =
      Nat.card (Set.range (frequency L)) := by
  let f := signs k ∘ frequency L
  have ker : LinearMap.ker (marginal (k := k) (observe b L)) = LinearMap.ker (test f) := by
    apply Submodule.ext
    intro m
    rw [LinearMap.mem_ker,LinearMap.mem_ker,← (adjusted_inj b two).eq_iff]
    have e : adjusted b (marginal (observe b L) m) = test f m :=
      funext fun u => sign_push b L m u
    rw [e,show adjusted b (0 : ∀ i, Y i →₀ k) = 0 from by ext; simp [adjusted]]
  have a := (marginal (k := k) (observe b L)).finrank_range_add_finrank_ker
  rw [ker] at a
  rw [Nat.add_right_cancel (a.trans (test f).finrank_range_add_finrank_ker.symm),test_rank]
  let _ : Finite (Dual Bit H) := Finite.of_surjective _ (Module.finBasis Bit H).toDualEquiv.surjective
  let _ := Fintype.ofFinite (Set.range (frequency L))
  have e : Set.range f = Set.range (fun a : Set.range (frequency L) => signs k a.val) := by
    ext y
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨⟨_,u,rfl⟩,rfl⟩
    rintro ⟨⟨_,u,rfl⟩,rfl⟩
    exact ⟨u,rfl⟩
  rw [e,Nat.card_eq_fintype_card]
  exact finrank_span_eq_card ((independent_signs two).comp _ Subtype.val_injective)

end Incidence.Tables.Affine
