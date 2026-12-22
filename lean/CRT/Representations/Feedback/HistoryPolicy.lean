module

public import CRT.Representations.Feedback.HistoryBudget
public import Mathlib.Basic.Finite.Sigma

/-!
# Causal policies from finite policy trees

The depth-n premise of `causal_iff` already requires simultaneous
compatible decisions on every input branch. Finiteness of the alphabet
and of licensed children makes that policy space finite.
-/

@[expose] public section
namespace Incidence.TimeExpansion.Slice.Request
variable {S : Signature} {B : Slice S} {M : Model S} {I O : Type*}

/-- By induction the licensed part of each level is finite, even when
the unlicensed assignment space is infinite. -/
theorem finite_level {P : Request B M I O} (L : ∀ n, P.Window n → Prop)
    (s : Stable L) (b : Branches L) (n : ℕ) : Finite {x // L n x} := by
  induction n with
  | zero =>
    let _ : Subsingleton {x // L 0 x} := ⟨fun x y => Subtype.ext (unique_root x.val y.val)⟩
    infer_instance
  | succ n ih =>
    let _ : ∀ x : {x // L n x}, Finite {y : Children x.val // L (n+1) y.val} :=
      fun x => b n _ x.property
    let A := Σ x : {x // L n x}, {y : Children x.val // L (n+1) y.val}
    apply Finite.of_surjective (fun a : A => (⟨a.2.val.val,a.2.property⟩ : {x // L (n+1) x}))
    exact fun x => ⟨⟨⟨_,s (Nat.le_succ n) _ x.property⟩,⟨⟨x.val,rfl⟩,x.property⟩⟩,rfl⟩

variable (read : B.Readouts M I O) (start : B.Bank M) (out : (ℕ → I) → ℕ → O)

/-- Fixed initial bank and observation rule across streams. -/
abbrev task (w : ℕ → I) : Request B M I O := ⟨read,start,w,out w⟩

variable {read start out} (L : ∀ w n, (task read start out w).Window n → Prop)

/-- One licensed assignment per continuation, forced to agree on every
shared input prefix down to the initial bank. -/
@[ext] structure Policy (n : ℕ) where
  plan : ∀ w, (task read start out w).Window n
  legal : ∀ w, L w n (plan w)
  share : ∀ m (h : m ≤ n) u v, (∀ i < m, u i = v i) →
    (cut h (plan u)).val = (cut h (plan v)).val

variable (s : ∀ w, Stable (L w)) (b : ∀ w, Branches (L w))

/-- Truncate the entire policy, using stability on each branch. -/
def trim (s : ∀ w, Stable (L w)) {m n} (h : m ≤ n) (x : Policy L n) : Policy L m where
  plan w := cut h (x.plan w)
  legal w := s w h _ (x.legal w)
  share i e u v g := by rw [nested,nested]; exact x.share i _ u v g

include s b in
/-- Only one continuation per length-n word is needed to identify a policy. -/
theorem finite_policy [Finite I] [Inhabited I] (n : ℕ) : Finite (Policy L n) := by
  let extend (a : Fin n → I) (i : ℕ) := if h : i < n then a ⟨i,h⟩ else default
  let _ : ∀ a : Fin n → I, Finite {x // L (extend a) n x} :=
    fun _ => finite_level _ (s _) (b _) n
  apply Finite.of_injective (fun x : Policy L n => fun a : Fin n → I =>
    (⟨x.plan (extend a),x.legal _⟩ : {x // L (extend a) n x}))
  intro x y e
  apply Policy.ext
  funext w
  let a : Fin n → I := fun i => w i.val
  have h : ∀ i < n, w i = extend a i := fun i hi => by simp [extend,hi,a]
  have g (p : Policy L n) : (p.plan w).val = (p.plan (extend a)).val := by
    simpa only [same] using p.share n le_rfl w _ h
  apply Window.ext
  rw [g x,g y]
  exact congrArg (fun z => z.val.val) (congrFun e a)

include s b in
/-- A causal policy exists iff every depth admits a single policy tree.
Outputs may be prescribed globally, but even hidden tags must agree on
indistinguishable prefixes. This is an existence result. -/
theorem causal_iff [Finite I] [Inhabited I] :
    (∃ x : ∀ w, (task read start out w).History,
      (∀ w n, L w n (window (x w) n)) ∧
      ∀ n u v, (∀ i < n, u i = v i) → (window (x u) n).val = (window (x v) n).val) ↔
    ∀ n, Nonempty (Policy L n) := by
  constructor
  · rintro ⟨x,g,h⟩ n
    exact ⟨⟨fun w => window (x w) n,fun w => g w n,fun m e u v a => by
      rw [compatible,compatible]; exact h m u v a⟩⟩
  · intro h
    let _ := h
    let _ := finite_policy L s b
    obtain ⟨p,e⟩ := exists_seq_forall_proj_of_forall_finite (α := Policy L) (trim L s)
      (fun _ a => Policy.ext (funext fun _ => same _))
      (fun _ _ _ i j a => Policy.ext (funext fun _ => nested i j _))
      (fun _ _ => Set.toFinite _)
    have c (w) : (task read start out w).Coherent (fun n => (p n).plan w) :=
      fun _ _ g => congrArg (fun z => z.plan w) (e g)
    refine ⟨fun w => recover (c w),fun w n => ?_,fun n u v g => ?_⟩
    · rw [recover_cut]; exact (p n).legal w
    · rw [recover_cut,recover_cut]
      simpa only [same] using (p n).share n le_rfl u v g

end Incidence.TimeExpansion.Slice.Request
