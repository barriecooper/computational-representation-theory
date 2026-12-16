module

public import CRT.Boolean.Quadratic.CoverBound

/-!
# Searching one-defect stores using only the quadratic prefix

The saturation test need never feed a high residue back into a gate.
Products and their readouts still live in the full truth-table algebra.
-/

@[expose] public section

namespace Incidence.BooleanQuadratic

open Module Submodule
variable {V : Type} [AddCommGroup V]

/-- Fixed points using only operands from the quadratic part of T. -/
def QuadClosed (S T : Space V) :=
  ∀ f g : V → F, pol f ∈ core T → pol g ∈ core T → pol (f*g) ∈ S → pol (f*g) ∈ T

theorem QuadraticInputs.contained {s} {P S T : Space V} (t : QuadraticInputs s P)
    (sub : P ≤ S) (fixed : QuadClosed S T) : P ≤ T := by
  induction t with
  | nil => exact bot_le
  | @gate _ A _ f g hf hg qf qg ih =>
    have e := ih (le_trans (show A ≤ push A (f*g) from le_sup_left) sub)
    exact sup_le e ((span_singleton_le_iff_mem _ _).mpr
      (fixed f g ⟨e hf,(mem_additive _).mpr qf⟩ ⟨e hg,(mem_additive _).mpr qg⟩
        (sub (mem_sup_right (subset_span (Set.mem_singleton _))))))

variable [Fintype V] [Module F V]

/-- The bottom-up restricted closure test is exact through defect one.
No reachability assumption on the candidate is needed. -/
theorem restricted_closure {S : Space V} (d : defect S ≤ 1) :
    Exhausts S ↔ ∀ T ≤ S, QuadClosed S T → S ≤ T := by
  constructor
  · intro h T _ fixed
    exact ((one_defect_normal d).mp ((exhausts_iff S).mp h)).contained le_rfl fixed
  intro h T e fixed
  exact h T e fun f g hf hg => fixed f g hf.1 hg.1

/-- Before the first departure every independent product is an internal
wedge. In particular the first high product uses only that wedge span. -/
theorem Trace.first_departure {s b} {S G : Space V} (t : Trace b s S) (low : G ≤ additive V)
    (inside : ∀ l r : Dual F V, wedge l r ∈ S → wedge l r ∈ G) :
    S ≤ G ∨ ∃ f g, pol f ∈ G ∧ pol g ∈ G ∧ ¬ Quad (f*g) ∧ pol (f*g) ∈ S := by
  induction t with
  | nil => exact .inl bot_le
  | @gate n P t f g hf hg _ ih =>
    have sub : P ≤ push P (f*g) := le_sup_left
    rcases ih (fun l r m => inside l r (sub m)) with e|⟨a,b,u,v,k,m⟩
    · by_cases h : Quad (f*g)
      · have q : ∀ u, pol u ∈ P → Quad u :=
          fun u m => (mem_additive _).mp (low (e m))
        by_cases m : pol (f*g) ∈ P
        · exact .inl (sup_le e ((span_singleton_le_iff_mem _ _).mpr (e m)))
        obtain ⟨a,b,ha,hb,z⟩ := independent_product P f g (q f hf) (q g hg) h hf hg m
        obtain ⟨l,hl⟩ := affine_parts ha
        obtain ⟨r,hr⟩ := affine_parts hb
        have eq : pol (f*g) = wedge l r := by
          rw [z, show a*b = fun x => (l x+a 0)*(r x+b 0) from
            funext fun x => congrArg₂ (· * ·) (hl x) (hr x), wedge_product]
        left
        apply sup_le e
        rw [span_singleton_le_iff_mem,eq]
        exact inside l r (by rw [← eq]; exact mem_sup_right (subset_span (Set.mem_singleton _)))
      exact .inr ⟨f,g,e hf,e hg,h,mem_sup_right (subset_span (Set.mem_singleton _))⟩
    exact .inr ⟨a,b,u,v,k,sub m⟩

/-- In a strict one-spare computation the candidate is exactly the target
plus one genuine product of two internal wedge-span wires. The closure condition still
has to justify their availability chronologically. -/
theorem one_spare_candidate {ι : Type} {q : ι → V → F} (hq : ∀ i, Quad (q i))
    {s : ℕ} (budget : s ≤ finrank F (required q) + 1)
    {G : Space V} (subG : G ≤ required q)
    (allG : ∀ l r : Dual F V, wedge l r ∈ required q → wedge l r ∈ G)
    (gap : ¬ Computes true q s) (t : Computes false q s) :
    ∃ f g, pol f ∈ G ∧ pol g ∈ G ∧ ¬ Quad (f*g) ∧
      finrank F (push (required q) (f*g)) = s ∧
      ∀ T ≤ push (required q) (f*g), QuadClosed (push (required q) (f*g)) T →
        push (required q) (f*g) ≤ T := by
  obtain ⟨S,h,e⟩ := t
  obtain ⟨d,a,r⟩ := strict_one hq h e budget gap
  have fixed := (restricted_closure d.le).mp h.exhausts
  have neq : ¬ S ≤ required q := by
    intro b
    have c := defect_exact S
    rw [a,d] at c
    have u := finrank_mono b
    omega
  have low : G ≤ additive V := subG.trans (by rw [← a]; exact inf_le_right)
  have inside (l r : Dual F V) (m : wedge l r ∈ S) : wedge l r ∈ G := by
    apply allG
    rw [← a]
    exact ⟨m,by rw [← pol_mul]; exact (mem_additive _).mpr (quad_mul l r)⟩
  obtain ⟨f,g,hf,hg,k,m⟩ := (h.first_departure low inside).resolve_left
    (fun u => neq (u.trans subG))
  have out : pol (f*g) ∉ required q := by
    rw [← a]
    exact fun u => k ((mem_additive _).mp u.2)
  have sub : push (required q) (f*g) ≤ S :=
    sup_le e ((span_singleton_le_iff_mem _ _).mpr m)
  have eq := Submodule.eq_of_le_of_finrank_le sub (by
    have c := defect_exact S
    rw [a,d] at c
    rw [push, finrank_sup_span_singleton (K := F) (V := V → V → F)
      (p := required q) (v := pol (f*g)) out]
    omega)
  exact ⟨f,g,hf,hg,k,by rw [eq]; exact r,by rw [eq]; exact fixed⟩

end Incidence.BooleanQuadratic
