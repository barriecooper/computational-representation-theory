module

public import CRT.Representations.Morphisms.BinaryPorts

/-! # Detecting the cyclic obstruction on the existing row cokernel -/

@[expose] public section
noncomputable section
namespace Incidence.RootedPorts.BinaryPorts
open Tables
open scoped Classical
variable {V I k : Type} [Field k] (p : I → V × V) (R : Set BitPair)
  (o : Sol p R)

abbrev Key (u : Observation (V ⊕ I)) :=
  factors (scopes p) ((system p R).dev o) u

def oriented (r : Rows (V ⊕ I) (Bool ⊕ R) k) :=
  (system p R).reorient (scopes p) o (tables R r)

def coord (u : Observation (V ⊕ I)) : Rows (V ⊕ I) (Bool ⊕ R) k →ₗ[k] k :=
  (weight (Set.Ici u.2)).comp
    ((send ((system p R).flip (scopes p) o u.1)).comp
      ((send (label R)).comp (LinearMap.proj u.1)))

theorem shaped_of_supported {r : Rows (V ⊕ I) (Bool ⊕ R) k}
    (s : Supported (Extends (layer p) (target R)) r) : Shaped R r := by
  intro v
  unfold tables
  rw [compose]
  refine (Finsupp.mapDomain_congr (g := id) ?_).trans (Finsupp.mapDomain_id)
  intro w h
  obtain ⟨f,rfl⟩ := s v w (Finsupp.mem_support_iff.mp h)
  cases v with
  | inl v => rw [leaf p R f v]; rfl
  | inr i =>
    obtain ⟨a,e,_⟩ := gate p R f i
    rw [e]
    change put R (.inr i) a.val = .inr a
    simp [put,a.property]

theorem supported_oriented {r : Rows (V ⊕ I) (Bool ⊕ R) k}
    (s : Supported (Extends (layer p) (target R)) r) :
    SupportedRows (readPair (scopes p) ((system p R).dev o)) (oriented p R o r) := by
  intro v a h
  have step {A B : Type} (f : A → B) (m : A →₀ k) (b : B) (nz : send f m b ≠ 0) :
      ∃ a, m a ≠ 0 ∧ f a = b := by
    obtain ⟨x,hx,e⟩ := Finset.mem_image.mp
      (Finsupp.mapDomain_support (f := f) (s := m) (Finsupp.mem_support_iff.mpr nz))
    exact ⟨x,Finsupp.mem_support_iff.mp hx,e⟩
  obtain ⟨b,hb,rfl⟩ := step ((system p R).flip (scopes p) o v) (tables R r v) a h
  obtain ⟨w,hw,rfl⟩ := step (label R) (r v) b hb
  obtain ⟨f,rfl⟩ := s v w hw
  refine ⟨decode p R f,?_⟩
  conv_rhs => rw [← assign_decode p R f]
  cases v <;> rfl

variable [Finite V]

theorem killed (u v : Observation (V ⊕ I)) (red : Reduced (Key p R o u))
    (ne : (occurs (Key p R o u)).Nonempty) (eq : Key p R o u = Key p R o v) :
    LinearMap.range (rows (k := k) (layer p) (target R)) ≤
      LinearMap.ker (coord p R o u - coord p R o v) := by
  intro r hr
  rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
  have c := ((cyclic_image p R o r).mp ((span_iff r).mpr hr)).2.2
  exact c u v red ne eq

def contrast (u v : Observation (V ⊕ I)) (red : Reduced (Key p R o u))
    (ne : (occurs (Key p R o u)).Nonempty) (eq : Key p R o u = Key p R o v) :
    Ambient (layer p) (target R) k →ₗ[k] k :=
  (LinearMap.range (rows (k := k) (layer p) (target R))).liftQ (coord (k := k) p R o u - coord p R o v)
    (killed (k := k) p R o u v red ne eq)

theorem detects (r : Rows (V ⊕ I) (Bool ⊕ R) k)
    (s : Supported (Extends (layer p) (target R)) r) :
    obstruction (layer p) (target R) r = 0 ↔
      ∀ u v red ne eq, contrast p R o u v red ne eq
        (obstruction (layer p) (target R) r) = 0 := by
  constructor
  · intro h u v red ne eq
    rw [h,map_zero]
  intro h
  rw [obstruction_zero,cyclic_image p R o]
  refine ⟨shaped_of_supported p R s,supported_oriented p R o s,?_⟩
  intro u v red ne eq
  exact sub_eq_zero.mp (h u v red ne eq)

end Incidence.RootedPorts.BinaryPorts
