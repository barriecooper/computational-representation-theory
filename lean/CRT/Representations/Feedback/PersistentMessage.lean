module

public import CRT.Representations.Feedback.LinearMessage

/-!
# Persistent linear messages and finite observability

The head of a word executes first. All words are legal, including the
empty one. Use `advance` on the quotient by the kernel of `future`.
The recursion `blind` computes that kernel using only finitely many
subspace operations for a finite alphabet. No enumeration of states or
choice of a canonical complement is involved.
-/

@[expose] public section

noncomputable section
namespace Incidence.LinearMessage

open LinearMap Module

variable {F V M Y α : Type} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup M] [Module F M]
  [AddCommGroup Y] [Module F Y]
  (T : α → V →ₗ[F] V) (A : V →ₗ[F] Y) (E : V →ₗ[F] M)

/-- Execute generators from left to right. -/
def run : List α → V →ₗ[F] V
  | [] => LinearMap.id
  | a :: w => (run w).comp (T a)

/-- Simultaneously demand all finite continuations of the present readout. -/
def future : V →ₗ[F] (List α → Y) := LinearMap.pi fun w => A.comp (run T w)

/-- Pointwise test for invisibility over all legal continuations. -/
theorem invisible (x : V) : x ∈ ker (future T A) ↔ ∀ w, A (run T w x) = 0 := by
  rw [mem_ker,funext_iff]
  rfl

/-- The empty word observes the original reader. -/
theorem now : ker (future T A) ≤ ker A :=
  fun x hx => mem_ker.mpr ((invisible T A x).mp hx [])

/-- A subspace is preserved by every generator. -/
def Stable (K : Submodule F V) : Prop := ∀ a, K ≤ K.comap (T a)

/-- Update maps on reachable messages exist precisely under kernel stability. -/
theorem updates : (∀ a, ∃ D : range E →ₗ[F] range E,
    ∀ x, D (E.rangeRestrict x) = E.rangeRestrict (T a x)) ↔ Stable T (ker E) := by
  change (∀ a, Supplies E (E.rangeRestrict.comp (T a))) ↔ _
  simp only [factor,ker_comp,ker_rangeRestrict,Stable]

/-- Prepending a letter preserves all-word invisibility. -/
theorem invariant : Stable T (ker (future T A)) := by
  intro a x hx
  exact (invisible T A (T a x)).mpr fun w => (invisible T A x).mp hx (a::w)

/-- Any invariant invisible subspace stays invisible along the entire word. -/
theorem largest (K : Submodule F V) (h : K ≤ ker A) (s : Stable T K) :
    K ≤ ker (future T A) := by
  intro x hx
  apply (invisible T A x).mpr
  intro w
  induction w generalizing x with
  | nil => exact mem_ker.mp (h hx)
  | cons a w ih => exact ih (x := T a x) (s a hx)

/-- The canonical quotient update, independent of representatives. -/
def advance (a : α) : Module.End F (V ⧸ ker (future T A)) :=
  (ker (future T A)).mapQ _ (T a) (invariant T A a)

/-- Each step on the message agrees with updating the actual state. -/
theorem square (a : α) (x : V) :
    advance T A a ((ker (future T A)).mkQ x) = (ker (future T A)).mkQ (T a x) := rfl

/-- Read today's output directly on the persistent quotient. -/
def observe : (V ⧸ ker (future T A)) →ₗ[F] Y :=
  (ker (future T A)).liftQ A (now T A)

/-- The same retained packet supports every future choice. -/
theorem execute (w : List α) (x : V) :
    observe T A (run (advance T A) w ((ker (future T A)).mkQ x)) = A (run T w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih (T a x)

/-- The universal comparison for a sufficient stable encoder commutes
with every licensed update, on all reachable messages. -/
theorem comparison (h : Supplies E A) (s : Stable T (ker E))
    (D : α → Module.End F (range E))
    (step : ∀ a x, D a (E.rangeRestrict x) = E.rangeRestrict (T a x)) :
    ∃ q : range E →ₗ[F] V ⧸ ker (future T A), Function.Surjective q ∧
      (∀ x, q (E.rangeRestrict x) = (ker (future T A)).mkQ x) ∧
      ∀ a z, q (D a z) = advance T A a (q z) := by
  have good := (factor E (future T A)).mpr (largest T A _ ((factor _ _).mp h) s)
  obtain ⟨q,⟨sur,eq⟩,_⟩ := universal E _ good
  refine ⟨q,sur,eq,?_⟩
  rintro a ⟨_,x,rfl⟩
  change q (D a (E.rangeRestrict x)) = advance T A a (q (E.rangeRestrict x))
  rw [step,eq,eq,square]

/-- Transport between two systems respecting both the reader and letters.
This is a map of quotients, with no preferred reverse lift. -/
def transport (U : α → M →ₗ[F] M) (B : M →ₗ[F] Y)
    (f : V →ₗ[F] M) (read : ∀ x, B (f x) = A x)
    (step : ∀ a x, f (T a x) = U a (f x)) :
    (V ⧸ ker (future T A)) →ₗ[F] M ⧸ ker (future U B) :=
  (ker (future T A)).mapQ _ f (by
    intro x hx
    apply (invisible U B (f x)).mpr
    intro w
    have eq : run U w (f x) = f (run T w x) := by
      clear hx
      induction w generalizing x with
      | nil => rfl
      | cons a w ih =>
        change run U w (U a (f x)) = f (run T w (T a x))
        rw [← step,ih]
    rw [eq,read]
    exact (invisible T A x).mp hx w)

/-- The induced map intertwines the two quotient actions. -/
theorem natural (U : α → M →ₗ[F] M) (B : M →ₗ[F] Y)
    (f : V →ₗ[F] M) (read : ∀ x, B (f x) = A x)
    (step : ∀ a x, f (T a x) = U a (f x)) (a : α) (z : V ⧸ ker (future T A)) :
    transport T A U B f read step (advance T A a z) =
      advance U B a (transport T A U B f read step z) := by
  obtain ⟨x,rfl⟩ := (ker (future T A)).mkQ_surjective z
  exact congrArg (ker (future U B)).mkQ (step a x)

/-- Start with today's kernel, then require every successor to pass the
preceding test as well. Only the alphabet indexes each intersection. -/
def blind : ℕ → Submodule F V
  | 0 => ker A
  | t+1 => ker A ⊓ ⨅ a, (blind t).comap (T a)

/-- The recursive test checks exactly the words up to the indicated length. -/
theorem horizon (t : ℕ) (x : V) :
    x ∈ blind T A t ↔ ∀ w : List α, w.length ≤ t → A (run T w x) = 0 := by
  induction t generalizing x with
  | zero => simp [blind,run,mem_ker]
  | succ t ih =>
    rw [blind,Submodule.mem_inf,Submodule.mem_iInf]
    constructor
    · rintro ⟨h,g⟩ (_|⟨a,w⟩) len
      · exact mem_ker.mp h
      · exact (ih (T a x)).mp (g a) w (by simpa using len)
    · intro h
      exact ⟨mem_ker.mpr (h [] (by simp)),fun a =>
        (ih (T a x)).mpr fun w len => h (a::w) (by simpa using len)⟩

/-- Longer requests can only remove invisible directions. -/
theorem shrinks {i j : ℕ} (h : i ≤ j) : blind T A j ≤ blind T A i :=
  fun x hx => (horizon T A i x).mpr fun w hw => (horizon T A j x).mp hx w (hw.trans h)

/-- One equality certifies the all-word kernel and all later terms. -/
theorem stop (t : ℕ) (h : blind T A (t+1) = blind T A t) (j : ℕ) (hj : t ≤ j) :
    blind T A j = ker (future T A) := by
  have sub : blind T A t ≤ ker (future T A) := by
    apply largest T A _ (shrinks T A (Nat.zero_le t))
    intro a x hx
    rw [← h,blind,Submodule.mem_inf,Submodule.mem_iInf] at hx
    exact hx.2 a
  apply le_antisymm ((shrinks T A hj).trans sub)
  exact fun x hx => (horizon T A j x).mpr fun w _ => (invisible T A x).mp hx w

variable [FiniteDimensional F V]

/-- Finite stopping test for persistent messages. At most the initial
kernel dimension many strict drops are possible. With a finite alphabet
the left side requires only finite intersections and inverse images. -/
theorem finite_test : blind T A (finrank F (ker A)) = ker (future T A) := by
  let d := finrank F (ker A)
  by_cases hit : ∃ t ≤ d, blind T A (t+1) = blind T A t
  · obtain ⟨t,ht,e⟩ := hit
    exact stop T A t e d ht
  · have bound (i : ℕ) (hi : i ≤ d+1) : finrank F (blind T A i) + i ≤ d := by
      induction i with
      | zero => rw [blind,Nat.add_zero]
      | succ i ih =>
        have lt : finrank F (blind T A (i+1)) < finrank F (blind T A i) := by
          by_contra! h
          exact hit ⟨i,by omega,Submodule.eq_of_le_of_finrank_le
            (shrinks T A (Nat.le_succ i)) h⟩
        have := ih (by omega)
        omega
    have := bound (d+1) le_rfl
    omega

/-- Every present-sufficient encoding closed under all letters costs
at least the joint continuation rank. -/
theorem persistent_lower (h : Supplies E A) (s : Stable T (ker E)) :
    price (future T A) ≤ price E :=
  lower E _ ((factor _ _).mpr (largest T A _ ((factor E A).mp h) s))

/-- The rank-sized tuple both answers today's request and admits all
updates on its reachable image, which by onto is the entire tuple space. -/
theorem persistent_packet :
    Supplies (packet (future T A)) A ∧ Stable T (ker (packet (future T A))) := by
  rw [factor,packet_ker]
  exact ⟨now T A,invariant T A⟩

/-- Total linear updates on the actual optimal tuples. Surjectivity here
justifies the domain without an arbitrary extension off the reachable image. -/
theorem tuple_update (a : α) :
    ∃ U : Module.End F (Fin (price (future T A)) → F),
      ∀ x, U (packet (future T A) x) = packet (future T A) (T a x) := by
  let E := packet (future T A)
  obtain ⟨D,hD⟩ := (updates T E).mpr (persistent_packet T A).2 a
  let lift := (LinearMap.id : Module.End F (Fin (price (future T A)) → F)).codRestrict
    (range E) (fun z => (onto (future T A)) z)
  exact ⟨(range E).subtype.comp (D.comp lift),fun x => congrArg Subtype.val (hD x)⟩

/-- Extra scalar coordinates equal the loss of invisible dimensions. -/
theorem extra : price (future T A) - price A =
    finrank F (ker A) - finrank F (blind T A (finrank F (ker A))) := by
  rw [finite_test]
  have := A.finrank_range_add_finrank_ker
  have := (future T A).finrank_range_add_finrank_ker
  unfold price
  omega

/-- Tomorrow is free precisely when today's invisible directions remain invisible. -/
theorem no_increase : price (future T A) = price A ↔ Stable T (ker A) := by
  rw [tight _ _ ((factor _ _).mpr (now T A))]
  constructor
  · intro h
    rw [← h]
    exact invariant T A
  · intro h
    exact le_antisymm (now T A) (largest T A _ le_rfl h)

/-- A single previously invisible direction exposed by a letter forces
a strict increase in the optimal retained width. -/
theorem exposed (a : α) (x : V) (today : A x = 0) (later : A (T a x) ≠ 0) :
    price A < price (future T A) := by
  apply lt_of_le_of_ne (lower _ _ ((factor _ _).mpr (now T A)))
  intro e
  exact later (mem_ker.mp ((no_increase T A).mp e.symm a (mem_ker.mpr today)))

end Incidence.LinearMessage
