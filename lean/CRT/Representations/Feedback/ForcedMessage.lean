module

public import CRT.Representations.Feedback.PersistentMessage
public import CRT.Representations.Feedback.Replica
public import CRT.Algebraic.Feedback.Singular

/-!
# Retained messages on forced trajectories and actual replica reads

Forcing and a base state are public. Send the homogeneous displacement
once to a receiver that retains the message. The receiver adds the public
trajectory. `histories` proves completeness of this test. `delivery`
instantiates it on a replica port, without licensing a change to the
original full-assignment tariff. For a constrained initial state use
`relative` on the kernel of the constraint, even if it is not invariant.
-/

@[expose] public section

noncomputable section
namespace Incidence.LinearMessage

open LinearMap Module AffineFeedback OwnerCost

variable {F ι Y Z : Type} [Field F] [Fintype ι]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]
  (B : Matrix ι ι F) (C : (ι → F) →ₗ[F] Y) (b : ℕ → ι → F)

/-- One homogeneous generator for a fixed matrix, with public forcing handled separately. -/
def tick (_ : Unit) : Module.End F (ι → F) := B.mulVecLin

/-- Forcing cancels at every time when both states receive the same inputs. -/
theorem difference (x y : ι → F) (w : List Unit) :
    state B b x w.length - state B b y w.length = run (tick B) w (x-y) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    have snoc (u : List Unit) (z : ι → F) :
        run (tick B) (u ++ [a]) z = tick B a (run (tick B) u z) := by
      induction u generalizing z with
      | nil => rfl
      | cons c u h => exact h (tick B c z)
    simp only [List.length_append,List.length_singleton,state,add_sub_add_right_eq_sub,
      snoc,← ih,tick,Matrix.mulVecLin_apply,Matrix.mulVec_sub]

/-- Equality of all actual forced readouts is precisely equality of the
persistent homogeneous observation, including time zero. -/
theorem histories (x y : ι → F) :
    (∀ t, C (state B b x t) = C (state B b y t)) ↔
      x-y ∈ ker (future (tick B) C) := by
  rw [invisible]
  simp only [← difference B b,map_sub,sub_eq_zero]
  exact ⟨fun h w => h w.length,fun h t => by simpa using h (List.replicate t ())⟩

/-- Read a chosen time from a retained tuple and add the public response. -/
def answer (base : ι → F) (t : ℕ)
    (z : Fin (price (future (tick B) C)) → F) : Y :=
  unpack (future (tick B) C) z (List.replicate t ()) + C (state B b base t)

/-- One tuple sent before time selection answers every later request. -/
theorem answer_send (base x : ι → F) (t : ℕ) :
    answer B C b base t (packet (future (tick B) C) (x-base)) = C (state B b x t) := by
  rw [answer,roundtrip]
  change C (run (tick B) (List.replicate t ()) (x-base)) + _ = _
  rw [← difference B b,List.length_replicate,map_sub,sub_add_cancel]

/-- Restrict the whole future observation to feasible initial variations.
This imposes no claim about an update on that smaller domain. -/
def relative (L : (ι → F) →ₗ[F] Z) :=
  (future (tick B) C).comp (ker L).subtype

/-- The restricted tuple, relative to a named public solution, suffices
for all queries even if a tick takes the displacement outside the kernel. -/
theorem fibre_send (L : (ι → F) →ₗ[F] Z) {z : Z} (base x : Fibre L z) (t : ℕ) :
    unpack (relative B C L) (packet (relative B C L) (fibreEquivKernel L base x))
        (List.replicate t ()) + C (state B b base.val t) = C (state B b x.val t) := by
  rw [roundtrip]
  change C (run (tick B) (List.replicate t ()) (x.val-base.val)) + _ = _
  rw [← difference B b,List.length_replicate,map_sub,sub_add_cancel]

omit [Fintype ι] in
/-- With no feasible reference point there is no licensed input to transmit. -/
theorem empty_input (L : (ι → F) →ₗ[F] Z) (z : Z) (h : forcingClass L z ≠ 0) :
    IsEmpty (Fibre L z) :=
  ⟨fun x => h ((forcingClass_eq_zero_iff L z).mpr ⟨x⟩)⟩

/-- Use the sender's actual word as the initial state on a paid replica
delivery. The answer agrees with the destination gate's output trajectory.
The reduced protocol promises observations only. -/
theorem delivery {X I : Type} [Fintype X] {d : X → X} (P : Replica d I)
    (a : P.charts.Matching (words (ι → F))) (i : I) (x : X) (hx : x ∈ P.paid i)
    (base : ι → F) (t : ℕ) :
    answer B C b base t (packet (future (tick B) C)
      ((show ι → F from (P.charts.join a).vertex () (d x)) - base)) =
      C (state B b ((a.val i).occurrence () ⟨x,((P.billed i x).mp hx).1⟩).1 t) := by
  have active := ((P.billed i x).mp hx).1
  have e := (P.payload a i x active).1
  rw [answer_send,← e]
  exact congrArg (fun v => C (state B b v t)) ((a.val i).port () (0 : Fin 2) ⟨x,active⟩)

omit [Field F] [Fintype ι] in
/-- All vertex observations can coincide while the local gate choice
differs. A tag-sensitive implementation licence distinguishes the pair. -/
theorem tag_loss {X : Type} [Fintype X] (d : X → X) (v : ι → F) (x : X) :
    ∃ p q : Assignment (network d) (words (ι → F)),
      p.vertex = q.vertex ∧ (p.occurrence () x).2 = true ∧ (q.occurrence () x).2 = false :=
  ⟨realize d (fun _ => v) (fun _ => rfl) (fun _ => true),
    realize d (fun _ => v) (fun _ => rfl) (fun _ => false),rfl,rfl,rfl⟩

/-- Even an arbitrary decoder cannot beat the continuation rank with a
linear packet at one paid receiver. The licence includes all compatible
assignments. Constant word assignments exercise every initial state. -/
theorem delivery_width {X I : Type} [Fintype X] {d : X → X} (P : Replica d I)
    (i : I) (x : X) (hx : x ∈ P.paid i) (base : ι → F)
    {k : ℕ} (E : (ι → F) →ₗ[F] (Fin k → F)) (D : (Fin k → F) → ℕ → Y)
    (ok : ∀ (a : P.charts.Matching (words (ι → F))) t,
      D (E ((show ι → F from (P.charts.join a).vertex () (d x)) - base)) t =
        C (state B b ((a.val i).occurrence () ⟨x,((P.billed i x).mp hx).1⟩).1 t)) :
    price (future (tick B) C) ≤ k := by
  have test (v : ι → F) (t : ℕ) : D (E (v-base)) t = C (state B b v t) :=
    ok (P.charts.split (realize d (fun _ => v) (fun _ => rfl) (fun _ => false))) t
  apply width _ E
  rw [factor]
  intro v hv
  have h : ∀ t, C (state B b v t) = C (state B b 0 t) := by
    intro t
    rw [← test,← test,map_sub,map_sub,mem_ker.mp hv,map_zero]
  simpa using (histories B C b v 0).mp h

/-- Sum the per-delivery necessity result without assuming that encoders
or widths agree across destinations. Each decoder sees only its own packet,
the public data and the requested time. The uniform delivery protocol
attains this sum by using the same optimal width everywhere. -/
theorem total_width {X I : Type} [Fintype X] [Fintype I] {d : X → X}
    (P : Replica d I) (base : ι → F) (k : I → X → ℕ)
    (E : ∀ i x, (ι → F) →ₗ[F] (Fin (k i x) → F))
    (D : ∀ i x, (Fin (k i x) → F) → ℕ → Y)
    (ok : ∀ i x (hx : x ∈ P.paid i) (a : P.charts.Matching (words (ι → F))) t,
      D i x (E i x ((show ι → F from (P.charts.join a).vertex () (d x)) - base)) t =
        C (state B b ((a.val i).occurrence () ⟨x,((P.billed i x).mp hx).1⟩).1 t)) :
    P.entries * price (future (tick B) C) ≤ ∑ i, ∑ x ∈ P.paid i, k i x := by
  rw [Replica.entries,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have h := Finset.sum_le_sum (s := P.paid i)
    (fun x hx => delivery_width B C b P i x hx base (E i x) (D i x) (ok i x hx))
  rw [Finset.sum_const] at h
  exact h

/-- On a nonempty constraint fibre the relative rank is also necessary.
Only the initial displacement is encoded. No transition on the fibre is assumed. -/
theorem fibre_width (L : (ι → F) →ₗ[F] Z) {z : Z} (base : Fibre L z)
    {k : ℕ} (E : ker L →ₗ[F] (Fin k → F)) (D : (Fin k → F) → ℕ → Y)
    (ok : ∀ (x : Fibre L z) t, D (E (fibreEquivKernel L base x)) t =
      C (state B b x.val t)) : price (relative B C L) ≤ k := by
  apply width _ E
  rw [factor]
  intro v hv
  have test (u : ker L) (t : ℕ) : D (E u) t = C (state B b (base.val + u.val) t) := by
    have h := ok ((fibreEquivKernel L base).symm u) t
    rw [Equiv.apply_symm_apply] at h
    exact h
  have same : ∀ t, C (state B b (base.val + v.val) t) =
      C (state B b (base.val + (0 : ker L).val) t) := by
    intro t
    rw [← test,← test,mem_ker.mp hv,map_zero]
  change v.val ∈ ker (future (tick B) C)
  simpa using (histories B C b _ _).mp same

end Incidence.LinearMessage
