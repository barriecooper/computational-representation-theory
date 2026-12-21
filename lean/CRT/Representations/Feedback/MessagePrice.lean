module

public import CRT.Representations.Feedback.ForcedMessage

/-!
# Scalar delivery tariffs and the last visible coordinate

A common retained packet can serve several requests once. Distinct
destinations instead pay per copy. Compare `tariffs` on two independent
coordinates and `duplicate_reader` on identical demands.
The shift test `last_hidden` shows why the finite stopping bound can be
sharp even when each individually selected query needs only one scalar.
-/

@[expose] public section

noncomputable section
namespace Incidence.LinearMessage

open LinearMap Module

variable {F V Y Z : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]
  [FiniteDimensional F V] (A : V →ₗ[F] Y) (B : V →ₗ[F] Z)

/-- Scalar charge for one standard packet per licensed destination. -/
def copied (count : ℕ) := count * price A

/-- Two separate deliveries can encode only their respective demands. -/
def tailored := price A + price B

/-- For fixed delivery count the rank protocol never exceeds raw state width. -/
theorem full_bound (count : ℕ) : copied A count ≤ count * finrank F V :=
  Nat.mul_le_mul_left count A.finrank_range_le

/-- The common packet answers both demands, whether shared or copied. -/
theorem both (x : V) : unpack (A.prod B) (packet (A.prod B) x) = (A x,B x) :=
  roundtrip _ x

/-- Two copies of the joint packet cannot improve on tailoring each delivery. -/
theorem separate : tailored A B ≤ copied (A.prod B) 2 := by
  have l := lower (A.prod B) A ((factor _ _).mpr (by rw [ker_prod]; exact inf_le_left))
  have r := lower (A.prod B) B ((factor _ _).mpr (by rw [ker_prod]; exact inf_le_right))
  unfold tailored copied
  omega

/-- Duplicate readers need only the original rank at a shared receiver.
Paying twice instead yields the same price as separate packets. -/
theorem duplicate_reader :
    price (A.prod A) = price A ∧ copied (A.prod A) 2 = tailored A A := by
  have h := (free A A).mpr ((factor _ _).mpr le_rfl)
  exact ⟨h,by rw [copied,tailored,h,two_mul]⟩

/-- A retained tuple for this demand is sent once per original paid read.
The owner tariff still counts entire words and additionally prices setups. -/
theorem replica_charge {I X : Type} [Fintype I] {d : X → X} (P : Replica d I) :
    copied A P.entries ≤ P.entries * finrank F V := full_bound A _

namespace Shift

variable (F : Type) [Field F] {n : ℕ}

/-- Observe the first of n+1 coordinates. -/
def head (n : ℕ) : (Fin (n+1) → F) →ₗ[F] F := LinearMap.proj 0

/-- Move one place left, retaining the last coordinate at the right end. -/
def move (n : ℕ) (_ : Unit) : Module.End F (Fin (n+1) → F) :=
  LinearMap.pi fun i => LinearMap.proj (⟨min (i.val+1) n,by omega⟩ : Fin (n+1))

/-- After a word of length j the first coordinate reads position j,
clamped at the final address. -/
theorem read (x : Fin (n+1) → F) (w : List Unit) :
    head F n (run (move F n) w x) = x ⟨min w.length n,by omega⟩ := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    rw [run,comp_apply,ih]
    change x ⟨min (min w.length n + 1) n,_⟩ = _
    apply congrArg x
    apply Fin.ext
    simp only [List.length_cons]
    omega

/-- Selecting the time first permits a different one-scalar encoder for every word. -/
theorem known (n : ℕ) (w : List Unit) :
    price ((head F n).comp (run (move F n) w)) = 1 := by
  have sur : Function.Surjective ((head F n).comp (run (move F n) w)) := by
    intro a
    exact ⟨fun _ => a,read F (fun _ => a) w⟩
  rw [price,range_eq_top.mpr sur,finrank_top,finrank_self]

/-- All coordinates eventually become visible. -/
theorem complete (n : ℕ) :
    Function.Injective (future (move F n) (head F n)) := by
  intro x y e
  funext i
  have h := congrFun e (List.replicate i.val ())
  change head F n (run _ _ x) = head F n (run _ _ y) at h
  rw [read,read] at h
  simpa [min_eq_left (show i.val ≤ n by omega)] using h

/-- Static width one increases to the full state width, attaining
the initial kernel dimension as the number of additional coordinates. -/
theorem prices (n : ℕ) :
    price (head F n) = 1 ∧ price (future (move F n) (head F n)) = n+1 ∧
    finrank F (ker (head F n)) = n := by
  have p : price (head F n) = 1 := known F n []
  have h := (head F n).finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at h
  refine ⟨p,?_,?_⟩
  · rw [price,finrank_range_of_inj (complete F n),finrank_pi,Fintype.card_fin]
  · unfold price at p
    omega

/-- The last basis vector remains invisible at every strictly shorter
horizon. Thus the stopping bound cannot generally be decreased. -/
theorem last_hidden (t : ℕ) (h : t < n) :
    blind (move F n) (head F n) t ≠ ker (future (move F n) (head F n)) := by
  let x : Fin (n+1) → F := fun i => if i.val = n then 1 else 0
  have hidden : x ∈ blind (move F n) (head F n) t := by
    apply (horizon _ _ _ _).mpr
    intro w len
    rw [read]
    exact ite_eq_right (show min w.length n ≠ n by omega)
  intro eq
  rw [eq,ker_eq_bot.mpr (complete F n),Submodule.mem_bot] at hidden
  have bad := congrFun hidden (Fin.last n)
  simp [x] at bad

/-- Identity updates are a positive control for the no-increase criterion. -/
theorem stationary (n : ℕ) :
    price (future (fun _ : Unit => LinearMap.id) (head F n)) = 1 := by
  exact ((no_increase (fun _ : Unit => LinearMap.id) (head F n)).mpr (fun _ _ hx => hx)).trans (prices F n).1

/-- Two independent scalar readers on the same two-dimensional state.
A shared joint packet costs two, two copies cost four, tailoring costs two. -/
theorem tariffs :
    let a := head F 1
    let b := a.comp (move F 1 ())
    price (a.prod b) = 2 ∧ copied (a.prod b) 2 = 4 ∧ tailored a b = 2 := by
  dsimp only
  have sur : Function.Surjective ((head F 1).prod ((head F 1).comp (move F 1 ()))) := by
    rintro ⟨u,v⟩
    exact ⟨fun i => if i.val = 0 then u else v,rfl⟩
  have p : price ((head F 1).prod ((head F 1).comp (move F 1 ()))) = 2 := by
    rw [price,range_eq_top.mpr sur,finrank_top,finrank_prod,finrank_self]
  have q : price ((head F 1).comp (move F 1 ())) = 1 := known F 1 [()]
  exact ⟨p,by rw [copied,p],by rw [tailored,(prices F 1).1,q]⟩

/-- The coordinate update is an actual CRT matrix tick. -/
theorem matrix_tick (n : ℕ) :
    tick (LinearMap.toMatrix' (move F n ())) = move F n := by
  funext a
  apply LinearMap.ext
  intro x
  change Matrix.toLin' (LinearMap.toMatrix' (move F n ())) x = move F n () x
  rw [Matrix.toLin'_toMatrix']

/-- Equal static packets can give different actual outputs tomorrow,
for any public forcing. Thus a chosen lift cannot restore the supplied state. -/
theorem collision (b : ℕ → Fin 2 → F) :
    ∃ x y : Fin 2 → F, packet (head F 1) x = packet (head F 1) y ∧
      head F 1 (AffineFeedback.state (LinearMap.toMatrix' (move F 1 ())) b x 1) ≠
      head F 1 (AffineFeedback.state (LinearMap.toMatrix' (move F 1 ())) b y 1) := by
  let x : Fin 2 → F := fun i => if i.val = 0 then 0 else 1
  refine ⟨x,0,?_,?_⟩
  · rw [map_zero,← mem_ker,packet_ker]
    exact mem_ker.mpr rfl
  · intro h
    have e := sub_eq_zero.mpr h
    rw [← map_sub] at e
    have t := difference (LinearMap.toMatrix' (move F 1 ())) b x 0 [()]
    rw [matrix_tick,sub_zero] at t
    simp only [List.length_cons,List.length_nil] at t
    rw [t] at e
    exact one_ne_zero e

end Shift
end Incidence.LinearMessage
