module

public import CRT.Representations.Feedback.MultiRoot
public import CRT.Representations.Morphisms.JoinTree

/-!
# Gluing pinned regions of a deterministic runner

Use the existing running-intersection order on the forward base regions.
Each local choice is a concrete lift whose words agree over equal base
endpoints. The resulting table reads concrete representatives. Use
`treePins` for fixed choices and `supportedSection` for surviving domains.
-/

@[expose] public section
noncomputable section
namespace Incidence
open scoped Classical

namespace Tables.Cover
variable {I T S : Type} (D : Cover I T S)

/-- To find one global assignment it suffices to support every parent
choice towards each child. No signed distribution or reverse extension
is needed. The link direction is that of the attachment order. -/
theorem propagate {edge : I → I → Prop} {J : Set I} (tree : Tree D.bag edge J)
    (live : ∀ i, Nonempty (D.L i))
    (support : ∀ i j, edge i j → ∀ x, ∃ y, D.first i j x = D.second i j y) :
    Nonempty (D.Pack J) := by
  induction tree with
  | root i =>
    obtain ⟨x⟩ := live i
    refine ⟨D.read i x,?_⟩
    intro j hj
    obtain rfl : j = i := hj
    exact ⟨x,fun _ _ => rfl⟩
  | @attach J i j _ old _ link run ih =>
    obtain ⟨p⟩ := ih
    obtain ⟨y,e⟩ := support i j link (D.get old p)
    exact ⟨D.attach old run ⟨(p,y),e⟩⟩

end Tables.Cover
namespace ChargedRunner

variable {I S T L O C : Type} [AddMonoid C] {P : ChargedRunner S L O C}
  {Q : ChargedRunner T L O C} {f : S → T} {ok : S → Prop} {r : I → T}
  {edge : I → I → Prop} {D : I → S → Prop}

/-- A local table entry pins the correct root, stays eligible and
determines just one concrete representative at each reachable state. -/
def LocalPin (P : ChargedRunner S L O C) (f : S → T) (ok : S → Prop) (t : T) (x : S) :=
  f x = t ∧ (∀ u ∈ P.orbit x, ok u) ∧ P.CompatibleStarts f x x

/-- Read the state forced by the pin. Outside its projected orbit the
fallback has no significance for compatibility. -/
def pinnedAt (P : ChargedRunner S L O C) (f : S → T) (x : S) (t : T) : S :=
  if h : ∃ u ∈ P.orbit x, f u = t then h.choose else x

/-- Local path consistency removes the choice of word in a table entry. -/
theorem read_endpoint {x u : S} (coh : P.CompatibleStarts f x x) (m : u ∈ P.orbit x) :
    P.pinnedAt f x (f u) = u := by
  have h : ∃ z ∈ P.orbit x, f z = f u := ⟨u,m,rfl⟩
  rw [pinnedAt,dite_eq_left h]
  exact coh _ h.choose_spec.1 u m h.choose_spec.2

/-- The join-tree bags are base orbits. A table row is identified by
its value at the root. D may already have been pruned. -/
def regions (Q : ChargedRunner T L O C) (D : I → S → Prop)
    (valid : ∀ i x, D i x → P.LocalPin f ok (r i) x) : Tables.Cover I T S where
  bag i := Q.orbit (r i)
  L i := {x // D i x}
  read _ x := P.pinnedAt f x.val
  ident i x y e := by
    have a (z : {u // D i u}) : P.pinnedAt f z.val (r i) = z.val := by
      have p := valid i z.val z.property
      rw [← p.1,read_endpoint p.2.2 (self _)]
    exact Subtype.ext ((a x).symm.trans ((e _ (self _)).trans (a y)))

/-- Comparing the two overlap keys is exactly comparing pinned endpoints,
even when different words or different accumulated bills reach them. -/
theorem keys (h : P.Hom Q f) (valid : ∀ i x, D i x → P.LocalPin f ok (r i) x)
    (i j : I) (x : {u // D i u}) (y : {u // D j u}) :
    (regions Q D valid).first i j x = (regions Q D valid).second i j y ↔
      P.CompatibleStarts f x.val y.val := by
  have a := valid i _ x.property
  have b := valid j _ y.property
  constructor
  · intro e u m v n d
    have s : f u ∈ Q.orbit (r i) := by rw [← a.1,h.region]; exact ⟨u,m,rfl⟩
    have t : f u ∈ Q.orbit (r j) := by rw [← b.1,h.region]; exact ⟨v,n,d.symm⟩
    have z := congrFun e ⟨f u,s,t⟩
    change P.pinnedAt f x.val (f u) = P.pinnedAt f y.val (f u) at z
    rw [read_endpoint a.2.2 m,d,read_endpoint b.2.2 n] at z
    exact z
  · intro e
    funext z
    have s : z.val ∈ Q.orbit (r i) := z.property.1
    have t : z.val ∈ Q.orbit (r j) := z.property.2
    rw [← a.1,h.region] at s
    rw [← b.1,h.region] at t
    obtain ⟨u,m,d⟩ := s
    obtain ⟨v,n,g⟩ := t
    change P.pinnedAt f x.val z.val = P.pinnedAt f y.val z.val
    rw [← d,read_endpoint a.2.2 m,d,← g,read_endpoint b.2.2 n]
    exact e _ m _ n (d.trans g.symm)

variable [Fintype S]

/-- Nonempty supported domains on a join tree give a single exact
section using their surviving choices. Mutual support implies this
one-way condition, while independent edge witnesses need not. -/
theorem supportedSection (h : P.Hom Q f) (cover : Q.Covers r)
    (tree : Tables.Tree (fun i => Q.orbit (r i)) edge Set.univ)
    (valid : ∀ i x, D i x → P.LocalPin f ok (r i) x) (live : ∀ i, ∃ x, D i x)
    (support : ∀ i j, edge i j → ∀ x, D i x → ∃ y, D j y ∧ P.CompatibleStarts f x y) :
    ∃ s, P.Section Q f ok s ∧ ∀ i, D i (s (r i)) := by
  let R := regions Q D valid
  have non : ∀ i, Nonempty (R.L i) := by
    intro i
    obtain ⟨x,m⟩ := live i
    exact ⟨x,m⟩
  obtain ⟨a⟩ := R.propagate tree non (by
    intro i j link x
    obtain ⟨y,m,e⟩ := support i j link x.val x.property
    exact ⟨⟨y,m⟩,(keys h valid i j x ⟨y,m⟩).mpr e⟩)
  let x := fun i => R.get (Set.mem_univ i) a
  have p : P.Picks f ok r (fun i => (x i).val) := fun i =>
    ⟨(valid i _ (x i).property).1,(valid i _ (x i).property).2.1⟩
  have agree (i j : I) : P.CompatibleStarts f (x i).val (x j).val := by
    apply (keys h valid i j (x i) (x j)).mp
    funext z
    exact (R.reads (Set.mem_univ i) a _ z.property.1).symm.trans
      (R.reads (Set.mem_univ j) a _ z.property.2)
  obtain ⟨s,g,pin⟩ := (pinnedFamily h cover p).mpr (bundle_injective.mpr agree)
  exact ⟨s,g,fun i => (pin i).symm ▸ (x i).property⟩

/-- For fixed locally coherent pins, tree-edge checks are necessary
and sufficient. Apply propagation to singleton domains. -/
theorem treePins (h : P.Hom Q f) (cover : Q.Covers r)
    (tree : Tables.Tree (fun i => Q.orbit (r i)) edge Set.univ)
    (x : I → S) (valid : ∀ i, P.LocalPin f ok (r i) (x i)) :
    (∃ s, P.Section Q f ok s ∧ ∀ i, s (r i) = x i) ↔
      ∀ i j, edge i j → P.CompatibleStarts f (x i) (x j) := by
  constructor
  · have p : P.Picks f ok r x := fun i => ⟨(valid i).1,(valid i).2.1⟩
    intro e i j _
    exact bundle_injective.mp ((pinnedFamily h cover p).mp e) i j
  · intro e
    apply supportedSection (D := fun i u => u = x i) h cover tree
    · rintro i _ rfl
      exact valid i
    · exact fun i => ⟨_,rfl⟩
    · rintro i j link _ rfl
      exact ⟨_,rfl,e i j link⟩

/-- With proposed domains D, exact feasibility is equivalent to retaining
nonempty subdomains E with forward support. The original domains may
contain dead choices. A solution itself supplies singleton subdomains. -/
theorem pruning (h : P.Hom Q f) (cover : Q.Covers r)
    (tree : Tables.Tree (fun i => Q.orbit (r i)) edge Set.univ)
    (valid : ∀ i x, D i x → P.LocalPin f ok (r i) x) :
    (∃ s, P.Section Q f ok s ∧ ∀ i, D i (s (r i))) ↔
      ∃ E : I → S → Prop, (∀ i x, E i x → D i x) ∧ (∀ i, ∃ x, E i x) ∧
        ∀ i j, edge i j → ∀ x, E i x → ∃ y, E j y ∧ P.CompatibleStarts f x y := by
  constructor
  · rintro ⟨s,g,p⟩
    refine ⟨fun i x => s (r i) = x,?_,fun i => ⟨_,rfl⟩,?_⟩
    · rintro i _ rfl
      exact p i
    · have a := (treePins h cover tree (s ∘ r) (fun i => valid i _ (p i))).mp
        ⟨s,g,fun _ => rfl⟩
      rintro i j e _ rfl
      exact ⟨_,rfl,a i j e⟩
  · rintro ⟨E,sub,live,support⟩
    obtain ⟨s,g,b⟩ := supportedSection h cover tree
      (fun i x m => valid i x (sub i x m)) live support
    exact ⟨s,g,fun i => sub i _ (b i)⟩

end ChargedRunner
end Incidence
