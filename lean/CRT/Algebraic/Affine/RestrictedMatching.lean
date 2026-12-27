module

public import CRT.Algebraic.Affine.GraphPatch
public import CRT.Algebraic.Deformation.Lifting.OverlapMaps

/-!
# Restricted matching and the incidence class
Use connecting_mark to read the obstruction in edge coordinates.
-/

@[expose] public section

namespace Incidence.AffineGraph.Graph

open Set Linearized

variable {V E R : Type} [CommRing R] (G : Graph V E)

/-- Vertex potentials together with edge marks. -/
abbrev Parameters (V E R : Type) := (V → R) × (E → R)

/-- The patch state consists of a vertex potential and the outgoing marks,
with its actual value obtained by evaluation on that patch. An isolated
vertex still carries a potential, which has no evaluated coordinates. -/
def evaluate [DecidableEq V] :
    Parameters V E R →ₗ[R] OverlapSections.Patches G.patch R where
  toFun p v e := p.1 v + if G.source e.val = v then p.2 e.val else 0
  map_add' p q := by
    funext v e
    by_cases h : G.source e.val = v <;> simp [h]; abel
  map_smul' a p := by
    funext v e
    by_cases h : G.source e.val = v <;> simp [h, mul_add]

/-- The graph complex with gradient boundary and zero face map. -/
def incidence : OverlapComplex R (V → R) (E → R) (E → R) :=
  ⟨G.deltaOver, 0, LinearMap.zero_comp _⟩

/-- The oriented pair coordinate is evaluated at the actual overlap
input, with source before target. Repeated pairs carry zero difference. -/
def oriented :
    OverlapSections.Edges G.patch R →ₗ[R] (E → R) where
  toFun f e := f (G.source e) (G.target e) ⟨e, Or.inl rfl, Or.inr rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Subtract the gradient from the supplied marks. -/
def restrictedDifference : Parameters V E R →ₗ[R] (E → R) :=
  LinearMap.snd R (V → R) (E → R) - G.deltaOver.comp (LinearMap.fst R (V → R) (E → R))

/-- On a loopless graph evaluation gives the restricted difference in oriented coordinates. -/
theorem evaluated_difference [DecidableEq V] (noLoop : ∀ e, G.source e ≠ G.target e)
    (p : Parameters V E R) :
    G.oriented (OverlapSections.difference (R := R) G.patch (G.evaluate p)) =
      G.restrictedDifference p := by
  funext e
  exact G.source_target_mismatch noLoop p.2 p.1 e

/-- Repeating a patch gives zero difference. -/
theorem repeated_difference (f : OverlapSections.Patches G.patch R) (i : V)
    (e : (G.patch i ∩ G.patch i : Set E)) : OverlapSections.difference (R := R) G.patch f i i e = 0 :=
  sub_self _

/-- Exchanging patches negates the difference. -/
theorem swapped_difference (f : OverlapSections.Patches G.patch R) (i j : V)
    (e : (G.patch i ∩ G.patch j : Set E)) :
    OverlapSections.difference (R := R) G.patch f j i ⟨e.val, e.property.2, e.property.1⟩ =
      -OverlapSections.difference (R := R) G.patch f i j e :=
  (neg_sub ..).symm

/-- Expand one coordinate per actual edge into both ordered restrictions.
The repeated pair restriction is zero. No simple-graph assumption is needed. -/
def expand [DecidableEq V] : (E → R) →ₗ[R] OverlapSections.Edges G.patch R where
  toFun r i j e := if i = j then 0 else if G.source e.val = i then r e.val else -r e.val
  map_add' r s := by
    funext i j e
    by_cases h : i = j <;> by_cases h' : G.source e.val = i <;> simp [h,h',add_comm]
  map_smul' a r := by
    funext i j e
    by_cases h : i = j <;> by_cases h' : G.source e.val = i <;> simp [h,h']

/-- Oriented evaluation reads back each expanded mark on a loopless graph. -/
theorem oriented_expand [DecidableEq V] (noLoop : ∀ e, G.source e ≠ G.target e)
    (r : E → R) : G.oriented (R := R) (G.expand r) = r := by
  funext e
  change (if G.source e = G.target e then 0 else if G.source e = G.source e then r e else -r e) = r e
  simp [noLoop e]

/-- Inject marks into actual overlap coordinates on a loopless graph. -/
noncomputable def edgeCoordinates [DecidableEq V] (noLoop : ∀ e, G.source e ≠ G.target e) :
    (E → R) ≃ₗ[R] LinearMap.range (G.expand (R := R)) :=
  LinearEquiv.ofInjective G.expand (fun e f h => by
    have he := congrArg (G.oriented (R := R)) h
    rwa [G.oriented_expand noLoop, G.oriented_expand noLoop] at he)

/-- Expand restricted differences to the full patch comparison. -/
theorem expand_actual_difference [DecidableEq V] (noLoop : ∀ e, G.source e ≠ G.target e)
    (f : OverlapSections.Patches G.patch R) :
    G.expand (G.oriented (OverlapSections.difference (R := R) G.patch f)) =
      OverlapSections.difference (R := R) G.patch f := by
  funext i j e
  obtain ⟨x,hi,hj⟩ := e
  change G.source x = i ∨ G.target x = i at hi
  change G.source x = j ∨ G.target x = j at hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · simp [expand, OverlapSections.difference]
  · simp [expand, oriented, OverlapSections.difference, noLoop x]
  · simp [expand, oriented, OverlapSections.difference, noLoop x, (noLoop x).symm, neg_sub]
  · simp [expand, OverlapSections.difference]

/-- Expanded marks satisfy the triple equation in the absence of loops. -/
theorem expand_cocycle [DecidableEq V] (noLoop : ∀ e, G.source e ≠ G.target e) (r : E → R) :
    OverlapSections.triple (R := R) G.patch (G.expand r) = 0 := by
  have h := G.expand_actual_difference noLoop (G.evaluate (0,r))
  rw [G.evaluated_difference noLoop] at h
  have h₀ : G.restrictedDifference (0,r) = r := by
    change r - G.deltaOver 0 = r
    rw [map_zero, sub_zero]
  rw [h₀] at h
  rw [h]
  exact LinearMap.congr_fun (OverlapSections.triple_difference (V := R) (R := R) G.patch) _

/-- The target is the outgoing mark data. The observable remains the
edge label. No comparison of marks is imposed across incoming ports. -/
def restricted : HigherDescent R (Parameters V E R) (E → R) (E → R) (E → R) (E → R) where
  state := ⟨G.restrictedDifference, 0, LinearMap.zero_comp _⟩
  patchTarget := LinearMap.snd R (V → R) (E → R)
  edgeTarget := 0
  targetDifference := 0
  commutes := by simp

/-- Regard any parameter pair as a local lift. -/
def lift (p : Parameters V E R) : (G.restricted (R := R)).LocalLifts :=
  ⟨p, LinearMap.mem_ker.mpr rfl⟩

/-- Local lifts over a specified mark vector. -/
def markLifts (r : E → R) :=
  {x : (G.restricted (R := R)).LocalLifts // (G.restricted (R := R)).localTargets x = r}

/-- The potentials freely parametrize the lifts of fixed marks. -/
def potentials (r : E → R) : (V → R) ≃ G.markLifts r where
  toFun u := ⟨G.lift (u,r), rfl⟩
  invFun x := x.val.val.1
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl x.property.symm

/-- Equality at every actual local state, even on an empty patch. -/
theorem actual_mark_values [DecidableEq V] (r : E → R) (x : G.markLifts r)
    (v : V) (e : G.patch v) :
    G.evaluate x.val.val v e = ((G.markedSections r x.val.val.1 v).val e).2 := by
  have h : x.val.val.2 = r := x.property
  change x.val.val.1 v + (if G.source e.val = v then x.val.val.2 e.val else 0) =
    x.val.val.1 v + (if G.source e.val = v then r e.val else 0)
  rw [h]

/-- A correction changes only vertex potentials. -/
def correctionEquiv : (G.restricted (R := R)).Corrections ≃ₗ[R] (V → R) where
  toFun p := p.val.1
  invFun u := ⟨(u,0), LinearMap.mem_ker.mpr rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl (LinearMap.mem_ker.mp p.property).symm)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restricted cocycles have ordinary incidence coordinates. -/
def cocycleEquiv : (G.restricted (R := R)).Cocycles ≃ₗ[R] (G.incidence (R := R)).Z1 where
  toFun e := ⟨e.val, LinearMap.mem_ker.mpr rfl⟩
  invFun e := ⟨e.val, LinearMap.mem_ker.mpr rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A potential correction contributes the negative incidence boundary. -/
theorem correction_sign (d : (G.restricted (R := R)).Corrections) :
    G.cocycleEquiv ((G.restricted (R := R)).boundary d) =
      (G.incidence (R := R)).boundary (-G.correctionEquiv d) := by
  apply Subtype.ext
  change d.val.2 - G.deltaOver d.val.1 = G.deltaOver (-d.val.1)
  have h : d.val.2 = 0 := LinearMap.mem_ker.mp d.property
  rw [h, zero_sub, map_neg]

/-- Changing this sign leaves the space of boundaries unchanged. -/
theorem boundary_range :
    (LinearMap.range (G.restricted (R := R)).boundary).map G.cocycleEquiv.toLinearMap =
      LinearMap.range (G.incidence (R := R)).boundary := by
  ext e
  constructor
  · rintro ⟨_, ⟨d, rfl⟩, he⟩
    exact ⟨-G.correctionEquiv d, (G.correction_sign d).symm.trans he⟩
  · rintro ⟨u, rfl⟩
    refine ⟨_, LinearMap.mem_range_self _ (G.correctionEquiv.symm (-u)), ?_⟩
    rw [LinearEquiv.coe_coe, G.correction_sign, LinearEquiv.apply_symm_apply, neg_neg]

/-- Identify the restricted obstruction quotient with ordinary graph cohomology. -/
def classEquiv : (G.restricted (R := R)).Obstruction ≃ₗ[R] (G.incidence (R := R)).H1 :=
  Submodule.Quotient.equiv _ _ G.cocycleEquiv G.boundary_range

/-- The connecting class is represented by the original marks, independently of potential. -/
theorem connecting_mark (r : E → R) (u : V → R) :
    G.classEquiv ((G.restricted (R := R)).connecting
      ((G.restricted (R := R)).localTargets.rangeRestrict (G.lift (u,r)))) =
      (LinearMap.range (G.incidence (R := R)).boundary).mkQ
        ⟨r, LinearMap.mem_ker.mpr rfl⟩ := by
  let T := G.restricted (R := R)
  have h : T.localTargets (G.lift (u,r)) = T.localTargets (G.lift (0,r)) := rfl
  rw [T.connecting_apply, T.liftClass_independent h]
  change (LinearMap.range (G.incidence (R := R)).boundary).mkQ
    (G.cocycleEquiv (T.mismatch (G.lift (0,r)))) = _
  congr 1
  apply Subtype.ext
  change r - G.deltaOver 0 = r
  rw [map_zero, sub_zero]

/-- On loopless graphs vanishing of the connecting class detects gluing. -/
theorem restricted_glues [DecidableEq V] (noLoop : ∀ e, G.source e ≠ G.target e)
    (r : E → R) :
    (G.restricted (R := R)).connecting ((G.restricted (R := R)).localTargets.rangeRestrict
      (G.lift (0,r))) = 0 ↔
    ∃ u : V → R, ∃ s : (edgeSpan E R).On (⋃ v, G.patch v), ∀ v,
      (edgeSpan E R).restrictOn (subset_iUnion G.patch v) s = G.markedSections r u v := by
  rw [(G.restricted (R := R)).connecting_zero_iff, G.global_lifts_iff noLoop]
  constructor
  · rintro ⟨y, hy, hz⟩
    have hr : y.val.2 = r := hy
    have hδ : y.val.2 - G.deltaOver y.val.1 = 0 := congrArg Subtype.val hz
    exact ⟨y.val.1, (sub_eq_zero.mp hδ).symm.trans hr⟩
  · rintro ⟨u, hu⟩
    refine ⟨G.lift (u,r), rfl, Subtype.ext ?_⟩
    change r - G.deltaOver u = 0
    rw [hu, sub_self]

/-- A vertex without incident edges has an empty patch. -/
theorem isolated_patch (v : V) (h : ∀ e, G.source e ≠ v ∧ G.target e ≠ v) :
    G.patch v = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  exact he.elim (h e).1 (h e).2

end Incidence.AffineGraph.Graph

namespace Incidence.AffineGraph

/-- Two labelled arrows with common source and target. -/
def parallelGraph : Graph Bool Bool := ⟨fun _ => false, fun _ => true⟩

end Incidence.AffineGraph
