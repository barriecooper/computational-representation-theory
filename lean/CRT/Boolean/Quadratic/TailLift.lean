module

public import CRT.Boolean.Quadratic.TailSpace

/-! # Lifting a simultaneous restriction back to a parallel bank

The test uses two sets. On a large set D the prefix is free and all
quadratic errors are covered. One affine slice inside D must leave twice
as many essential directions as the remaining ANDs. This forces quadratic
readouts to agree on D with one parallel bank, even with nonlinear feedback.
-/

@[expose] public section
namespace Incidence.BooleanQuadratic.Pairs
open Module Submodule

variable {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  {m s : ℕ} {S T B : Space V} {D : Set V} {φ : W → V}

/-- A wire has a substitute on D from the indicated observation space. -/
def MatchOn (D : Set V) (B : Space V) (f : V → F) :=
  ∃ v, pol v ∈ B ∧ Set.EqOn f v D

private theorem plan {f g : V → F} (w : Wedges m B) :
    ∃ C, Wedges (m+1) C ∧ B ≤ C ∧
      (MatchOn D ⊥ f → MatchOn D ⊥ g → MatchOn D C (f*g)) := by
  by_cases ok : MatchOn D ⊥ f ∧ MatchOn D ⊥ g
  · obtain ⟨⟨a,ma,e⟩,b,mb,h⟩ := ok
    have t := (parallel_iff.mpr w).gate a b (by rw [show pol a = 0 from ma]; simp) (by rw [show pol b = 0 from mb]; simp) (fun _ => ⟨ma,mb⟩)
    refine ⟨_,parallel_iff.mp t,le_sup_left,fun _ _ => ⟨a*b,
      mem_sup_right (mem_span_singleton_self _),?_⟩⟩
    exact fun x hx => congrArg₂ (· * ·) (e hx) (h hx)
  exact ⟨_,w.cons 0 0,le_sup_left,fun a b => (ok ⟨a,b⟩).elim⟩

/-- Substitutes on the whole window detected on a single test slice. -/
def Substitutes (φ : W → V) (D : Set V) (T B : Space V) (n : ℕ) :=
  (∀ f, pol f ∈ T → pol (f ∘ φ) = 0 → MatchOn D ⊥ f) ∧
  ∃ C, Wedges n C ∧ B ≤ C ∧ ∀ f, pol f ∈ T → Quad (f ∘ φ) → MatchOn D C f

/-- A fully fresh gate preserves the lifting invariant. -/
theorem advance {A : Space V} {U : Submodule F W} {f g : V → F}
    (a : pol f ∈ A) (b : pol g ∈ A) (q : Quiet φ A U) (fresh : Fresh φ U f g)
    (prev : Substitutes φ D A B m) : Substitutes φ D (push A (f*g)) B (m+1) := by
    obtain ⟨lower,C,t,sub,sim⟩ := prev
    have split (v) (hv : pol v ∈ push A (f*g)) :
        pol v ∈ A ∨ ∃ u, pol u ∈ A ∧ v = u + f*g := by
      obtain ⟨u,e,c,rfl⟩ := (readout _ _ _).mp hv
      rcases (show ∀ x : F, x = 0 ∨ x = 1 by decide) c with rfl|rfl
      · left; simpa using e
      exact .inr ⟨u,e,by rw [one_smul]⟩
    obtain ⟨P,o,inc,prod⟩ := plan (f := f) (g := g) (D := D) t
    refine ⟨?_,P,o,sub.trans inc,?_⟩
    · intro v hv e
      rcases split v hv with d|⟨u,d,rfl⟩
      · exact lower v d e
      exact (fresh.high q d e).elim
    intro v hv e
    rcases split v hv with d|⟨u,d,rfl⟩
    · obtain ⟨y,yh,ey⟩ := sim v d e
      exact ⟨y,inc yh,ey⟩
    obtain ⟨i,j⟩ := fresh.low q d e
    obtain ⟨z,hz,ez⟩ := prod (lower _ a i) (lower _ b j)
    obtain ⟨x,hx⟩ := affine_parts i
    obtain ⟨y,hy⟩ := affine_parts j
    have low : Quad ((f*g) ∘ φ) := by
      rw [quad_iff,show ((f*g) ∘ φ) = fun v => (x v + (f ∘ φ) 0)*(y v + (g ∘ φ) 0)
        from funext fun v => congrArg₂ (· * ·) (hx v) (hy v),wedge_product,← pol_mul,← quad_iff]
      exact quad_mul x y
    change Quad (u ∘ φ + (f*g) ∘ φ) at e
    have old := e.add low
    rw [add_assoc,twice,add_zero] at old
    obtain ⟨w,hw,ew⟩ := sim u d old
    exact ⟨w+z,by rw [map_add]; exact P.add_mem (inc hw) hz,
      fun x r => congrArg₂ (· + ·) (ew r) (ez r)⟩

variable [FiniteDimensional F W]

-- Under full dimension loss, a restricted affine wire can never need the latest product.
-- For a quadratic wire that does need it, the same fact applies to each operand.
private theorem propagate (p : Tail S s T) (start : Quiet φ S ⊤)
    (free : ∀ f, pol f ∈ S → MatchOn D ⊥ f) (w : Wedges m B) :
    ∃ U : Submodule F W, Quiet φ T U ∧ finrank F W ≤ finrank F U + 2*s ∧
      (finrank F U + 2*s ≤ finrank F W →
        (∀ f, pol f ∈ T → pol (f ∘ φ) = 0 → MatchOn D ⊥ f) ∧
        ∃ C, Wedges (m+s) C ∧ B ≤ C ∧
          ∀ f, pol f ∈ T → Quad (f ∘ φ) → MatchOn D C f) := by
  induction p with
  | nil =>
    refine ⟨⊤,start,by simp,fun _ => ⟨fun f h _ => free f h,B,w,le_rfl,?_⟩⟩
    intro f h _
    obtain ⟨v,r,e⟩ := free f h
    exact ⟨v,by rw [show pol v = 0 from r]; simp,e⟩
  | @gate n A _ f g a b ih =>
    obtain ⟨U,q,i,k⟩ := ih
    obtain ⟨E,r,j,l⟩ := q.step a b
    refine ⟨E,r,by omega,fun h => ?_⟩
    obtain ⟨lower,C,t,sub,sim⟩ := k (by omega)
    have fresh := l (by omega)
    exact advance a b q fresh ⟨lower,C,t,sub,sim⟩

/-- A prefix test using a set of cheap inputs. Affine substitutions
on D cost nothing. Quadratic corrections vanishing on D use one shared
parallel bank of size m. -/
structure Window (S : Space V) (D : Set V) (m : ℕ) : Prop where
  /-- Every prefix readout agrees with an affine function. -/
  free : ∀ f, pol f ∈ S → MatchOn D ⊥ f
  /-- One bank covers the whole quadratic ambiguity. -/
  cover : ∃ B, Wedges m B ∧ ∀ f, Quad f → (∀ x ∈ D, f x = 0) → pol f ∈ B

/-- The restricted outputs have no common polar radical. -/
def Essential {ι : Type} (q : ι → V → F) (φ : W → V) :=
  ∀ x, (∀ i y, pol (q i ∘ φ) x y = 0) → x = 0

omit [Module F V] in
/-- The final quiet space supplies at least the excess over two
directions per suffix gate to the common radical. No window or
independent prefix is required. -/
theorem Tail.survivors {ι : Type} {q : ι → V → F} (p : Tail S s T)
    (base : Quiet φ S ⊤) (read : required q ≤ T) :
    ∃ U : Submodule F W, finrank F W ≤ finrank F U + 2*s ∧
      ∀ x ∈ U, ∀ i y, pol (q i ∘ φ) x y = 0 := by
  have count {s T} (t : Tail S s T) :
      ∃ U : Submodule F W, Quiet φ T U ∧ finrank F W ≤ finrank F U + 2*s := by
    induction t with
    | nil => exact ⟨⊤,base,by simp⟩
    | gate _ _ _ l r ih =>
      obtain ⟨U,e,d⟩ := ih
      obtain ⟨A,k,h,_⟩ := e.step l r
      exact ⟨A,k,by omega⟩
  obtain ⟨U,e,d⟩ := count p
  exact ⟨U,d,fun x hx i => e (q i) (read (subset_span ⟨i,rfl⟩)) x hx⟩

/-- It suffices to have two directions per gate after accounting for
the common radical. The error bank is still required on the larger set. -/
theorem Tail.liftModulo {ι : Type} {q : ι → V → F} (p : Tail S s T)
    (win : Window S D m) (base : Quiet φ S ⊤)
    (size : ∀ U : Submodule F W, (∀ x ∈ U, ∀ i y, pol (q i ∘ φ) x y = 0) →
      finrank F U + 2*s ≤ finrank F W)
    (low : ∀ i, Quad (q i)) (onSlice : ∀ i, Quad (q i ∘ φ))
    (read : required q ≤ T) : Computes true q (m+s) := by
  obtain ⟨B,w,cover⟩ := win.cover
  obtain ⟨U,u,bound,go⟩ := propagate p base win.free w
  have full := size U fun x hx i => u (q i) (read (subset_span ⟨i,rfl⟩)) x hx
  obtain ⟨C,t,sub,sim⟩ := (go full).2
  refine ⟨C,parallel_iff.mpr t,span_le.mpr ?_⟩
  rintro _ ⟨i,rfl⟩
  obtain ⟨v,h,e⟩ := sim _ (read (subset_span ⟨i,rfl⟩)) (onSlice i)
  have a := sub (cover (q i+v) ((low i).add ((mem_additive _).mp (bank_low t h)))
    (fun x hx => by rw [Pi.add_apply,e hx,twice]))
  rw [map_add] at a
  change pol (q i) ∈ C
  simpa only [add_assoc,twice,add_zero] using C.add_mem a h

/-- A full slice in a prefix window forces parallel feasibility for
any number of quadratic outputs. No degree bound on registers is used. -/
theorem Tail.lift {ι : Type} {q : ι → V → F} (p : Tail S s T)
    (win : Window S D m) (base : Quiet φ S ⊤) (size : 2*s ≤ finrank F W)
    (full : Essential q φ) (low : ∀ i, Quad (q i)) (onSlice : ∀ i, Quad (q i ∘ φ))
    (read : required q ≤ T) : Computes true q (m+s) := by
  refine p.liftModulo win base ?_ low onSlice read
  intro U h
  have z : U = ⊥ := eq_bot_iff.mpr fun x hx => full x (h x hx)
  rwa [z,finrank_bot,zero_add]

end Incidence.BooleanQuadratic.Pairs
