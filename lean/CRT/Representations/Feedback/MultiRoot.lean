module

public import CRT.Representations.Feedback.Retained

/-!
# Sharing retained states across starting regions

Use `multiMinimum` to price a fixed exact implementation by unions of
eligible orbits. Use `pinnedFamily` to decide whether a given choice also
reconstructs one representative per base state. No disjointness, acyclicity
or distinctness of the roots is required.
-/

@[expose] public section
noncomputable section
namespace Incidence.ChargedRunner
open Finset
open scoped Classical

variable {I S T L O C : Type} [AddMonoid C] {P : ChargedRunner S L O C}
  {Q : ChargedRunner T L O C} {f : S → T} {ok : S → Prop} {r : I → T} {x : I → S}

/-- Every required state belongs to some forward region. -/
def Covers (Q : ChargedRunner T L O C) (r : I → T) :=
  ∀ y, ∃ i, y ∈ Q.orbit (r i)

/-- Each chosen start projects correctly and brings only eligible states. -/
def Picks (P : ChargedRunner S L O C) (f : S → T) (ok : S → Prop) (r : I → T)
    (x : I → S) := ∀ i, f (x i) = r i ∧ ∀ z ∈ P.orbit (x i), ok z

/-- Two pinned orbits agree wherever their endpoints project to the
same state. On the diagonal this is local path consistency. -/
def CompatibleStarts (P : ChargedRunner S L O C) (f : S → T) (x y : S) :=
  ∀ u ∈ P.orbit x, ∀ v ∈ P.orbit y, f u = f v → u = v

/-- Every endpoint in a projected region lifts from the specified start,
including when that region is a proper subset of the base. -/
theorem Hom.region (h : P.Hom Q f) (x : S) (y : T) :
    y ∈ Q.orbit (f x) ↔ ∃ z ∈ P.orbit x, f z = y := by
  constructor
  · rintro ⟨w,c,e⟩
    obtain ⟨z,g,d⟩ := h.lift e
    exact ⟨z,⟨w,c,g⟩,d⟩
  · rintro ⟨z,⟨w,c,e⟩,rfl⟩
    exact ⟨w,c,by rw [h.follow,e]; rfl⟩

variable [Fintype S]

/-- Finite union of concrete orbits. Shared successors are counted once. -/
def bundle (P : ChargedRunner S L O C) (x : I → S) :=
  univ.filter fun z => ∃ i, z ∈ P.orbit (x i)

/-- Witness membership by one starting index and a successful path. -/
theorem mem_bundle (z : S) : z ∈ P.bundle x ↔ ∃ i, z ∈ P.orbit (x i) := by
  simp [bundle]

/-- The empty family retains no states. Coverage then forces the base empty. -/
theorem emptyBundle [IsEmpty I] : P.bundle x = ∅ := by
  ext z
  simp [mem_bundle]

/-- For one index the cost expression reduces to that of `rootMinimum`. -/
theorem singleBundle (u : S) : P.bundle (fun _ : Unit => u) = P.reached u := by
  ext z
  simp [mem_bundle,mem_reached]

/-- Every retained family contains the union forced by some choices.
This extraction needs no coverage hypothesis on the specified roots. -/
theorem Retains.extract {A : Finset S} (g : P.Retains f ok A) (r : I → T) :
    ∃ x, P.Picks f ok r x ∧ P.bundle x ⊆ A := by
  choose x hx e using fun i => g.2.1 (r i)
  refine ⟨x,fun i => ⟨e i,fun z hz => g.1 z (g.closed (hx i) hz)⟩,?_⟩
  intro z hz
  obtain ⟨i,m⟩ := (mem_bundle z).mp hz
  exact g.closed (hx i) m

/-- Local eligibility suffices for retention because exact projection
lifts all paths and no extra constraints couple distinct states. -/
theorem Picks.retains (p : P.Picks f ok r x) (h : P.Hom Q f) (cover : Q.Covers r) :
    P.Retains f ok (P.bundle x) := by
  simp only [Retains,mem_bundle]
  refine ⟨?_,?_,?_⟩
  · rintro z ⟨i,m⟩
    exact (p i).2 z m
  · intro y
    obtain ⟨i,m⟩ := cover y
    rw [← (p i).1,h.region] at m
    obtain ⟨z,g,e⟩ := m
    exact ⟨z,⟨i,g⟩,e⟩
  · rintro z ⟨i,m⟩ a c u e
    exact ⟨i,extend m e⟩

/-- Infeasibility means there is no minimum, even of size zero. -/
theorem multiFeasible (h : P.Hom Q f) (cover : Q.Covers r) (ok : S → Prop) :
    (∃ n, P.Minimum f ok n) ↔ ∃ x, P.Picks f ok r x := by
  rw [feasible]
  constructor
  · rintro ⟨A,g⟩
    obtain ⟨x,p,_⟩ := g.extract r
    exact ⟨x,p⟩
  · rintro ⟨x,p⟩
    exact ⟨_,p.retains h cover⟩

/-- Minimum union of eligible orbits, including attainment. The concrete
carrier is finite, but even the indexing family may be infinite. -/
theorem multiMinimum (h : P.Hom Q f) (cover : Q.Covers r) (ok : S → Prop) (n : ℕ) :
    P.Minimum f ok n ↔
      (∃ x, P.Picks f ok r x ∧ (P.bundle x).card = n) ∧
      ∀ x, P.Picks f ok r x → n ≤ (P.bundle x).card := by
  constructor
  · rintro ⟨⟨A,g,rfl⟩,lo⟩
    obtain ⟨x,p,sub⟩ := g.extract r
    exact ⟨⟨x,p,(card_le_card sub).antisymm (lo _ (p.retains h cover))⟩,
      fun _ q => lo _ (q.retains h cover)⟩
  · rintro ⟨⟨x,p,rfl⟩,lo⟩
    refine ⟨⟨_,p.retains h cover,rfl⟩,?_⟩
    intro A g
    obtain ⟨y,q,sub⟩ := g.extract r
    exact (lo y q).trans (card_le_card sub)

/-- Injectivity splits into coherence within each region and agreement
across different regions. Both use the same simultaneous choices. -/
theorem bundle_injective :
    Set.InjOn f (P.bundle x) ↔ ∀ i j, P.CompatibleStarts f (x i) (x j) := by
  constructor
  · intro g i j u hu v hv
    exact g ((mem_bundle u).mpr ⟨i,hu⟩) ((mem_bundle v).mpr ⟨j,hv⟩)
  · intro g u hu v hv
    obtain ⟨i,m⟩ := (mem_bundle u).mp hu
    obtain ⟨j,n⟩ := (mem_bundle v).mp hv
    exact g i j u m v n

/-- A section with all root pins exists exactly when projection is
injective on their union. Inverting there recovers the exact charged steps. -/
theorem pinnedFamily (h : P.Hom Q f) (cover : Q.Covers r) (p : P.Picks f ok r x) :
    (∃ s, P.Section Q f ok s ∧ ∀ i, s (r i) = x i) ↔ Set.InjOn f (P.bundle x) := by
  constructor
  · rintro ⟨s,g,pin⟩
    apply bundle_injective.mpr
    intro i j u hu v hv e
    have a := g.forced ((congrArg s (p i).1).trans (pin i)) hu
    have b := g.forced ((congrArg s (p j).1).trans (pin j)) hv
    exact a.symm.trans ((congrArg s e).trans b)
  · intro inj
    have g := p.retains h cover
    choose s hs d using g.2.1
    refine ⟨s,section_of_edges h d (fun y => g.1 _ (hs y)) ?_,fun i =>
      inj (hs _) ((mem_bundle _).mpr ⟨i,self _⟩) ((d _).trans (p i).1.symm)⟩
    intro y a c z e
    have t := h.2 (s y) a
    rw [d,e] at t
    cases v : P.step (s y) a with
    | none => simp [v] at t
    | some b =>
      simp [v] at t
      exact congrArg some (Prod.ext t.1.symm
        (inj (g.2.2 _ (hs y) a _ _ v) (hs z) (t.2.symm.trans (d z).symm)))

/-- A finite constraint formulation when both states and indices are
finite. Local checks include all words, or equivalently all reached states. -/
theorem multiSection (h : P.Hom Q f) (cover : Q.Covers r) (ok : S → Prop) :
    (∃ s, P.Section Q f ok s) ↔
      ∃ x, P.Picks f ok r x ∧ ∀ i j, P.CompatibleStarts f (x i) (x j) := by
  constructor
  · rintro ⟨s,g⟩
    have p : P.Picks f ok r (s ∘ r) := fun i =>
      ⟨g.1 _,fun z hz => (g.forced (congrArg s (g.1 (r i))) hz) ▸ g.2.1 (f z)⟩
    exact ⟨_,p,bundle_injective.mp ((pinnedFamily h cover p).mp ⟨s,g,fun _ => rfl⟩)⟩
  · rintro ⟨x,p,g⟩
    obtain ⟨s,d,_⟩ := (pinnedFamily h cover p).mpr (bundle_injective.mpr g)
    exact ⟨s,d⟩

end Incidence.ChargedRunner
