module

public import CRT.Representations.Sections.IntrinsicCost
public import CRT.Analytic.Sections.Results.PuncturedLog

@[expose] public section

namespace Incidence
open Set Complex
open scoped ENat Topology

/-- The two approved templates with their stored gate counts. -/
inductive LogIdentityTemplate
  | logExp
  | threeIdentities
  | directIdentity

/-- The wire is available only when explicitly admitted. -/
def logIdentityClass (wire : Bool) : WitnessClass ℂ ℂ where
  Template := LogIdentityTemplate
  cost
    | .logExp => 2
    | .threeIdentities => 3
    | .directIdentity => 0
  realizes t U f := EqOn id f U ∧
    match t with
    | .logExp => HasLogSection U
    | .threeIdentities => True
    | .directIdentity => wire = true
  restrict hUV h := ⟨fun _ hx => h.1 (hUV hx), by
    rename_i t _ _ _
    cases t with
    | logExp =>
      obtain ⟨l, hl, he⟩ := h.2
      exact ⟨l, hl.mono hUV, fun _ hx => he (hUV hx)⟩
    | threeIdentities | directIdentity => exact h.2⟩
  congr he h := ⟨fun _ hx => (h.1 hx).trans (he hx), h.2⟩

theorem logIdentity_pointCost {x : ℂ} (hx : x ≠ 0) :
    (logIdentityClass false).pointCost ({0}ᶜ : Set ℂ) id x = 2 := by
  apply le_antisymm
  · obtain ⟨U, ho, hm, hs, hl⟩ := local_log_section hx
    exact ((logIdentityClass false).pointCost_le_iff (n := 2)).mpr
      ⟨⟨U, ho, hm, hs⟩, .logExp, ⟨fun _ _ => rfl, hl⟩, le_rfl⟩
  · have h : ¬ (logIdentityClass false).pointCost ({0}ᶜ : Set ℂ) id x ≤ (1 : ℕ∞) := by
      intro h
      obtain ⟨_, t, ht, hc⟩ := ((logIdentityClass false).pointCost_le_iff (n := 1)).mp h
      cases t <;> simp [logIdentityClass] at hc ht
    exact Order.add_one_le_of_lt (lt_of_not_ge h)

theorem logIdentity_globalCost :
    (logIdentityClass false).intrinsic ({0}ᶜ : Set ℂ) id = 3 := by
  apply le_antisymm
  · exact ((logIdentityClass false).intrinsic_le_iff (n := 3)).mpr
      ⟨.threeIdentities, ⟨fun _ _ => rfl, trivial⟩, le_rfl⟩
  · have h : ¬ (logIdentityClass false).intrinsic ({0}ᶜ : Set ℂ) id ≤ (2 : ℕ∞) := by
      intro h
      obtain ⟨t, ht, hc⟩ := ((logIdentityClass false).intrinsic_le_iff (n := 2)).mp h
      cases t with
      | logExp => exact no_global_log_section ht.2
      | threeIdentities => simp [logIdentityClass] at hc
      | directIdentity => simp [logIdentityClass] at ht
    exact Order.add_one_le_of_lt (lt_of_not_ge h)

theorem logIdentity_localCost :
    (logIdentityClass false).localCost ({0}ᶜ : Set ℂ) id = 2 := by
  apply le_antisymm
  · exact iSup_le fun x => (logIdentity_pointCost x.property).le
  · let x : ({0}ᶜ : Set ℂ) := ⟨1, one_ne_zero⟩
    exact (logIdentity_pointCost x.property).ge.trans
      (le_iSup (fun y : ({0}ᶜ : Set ℂ) => (logIdentityClass false).pointCost _ id y.val) x)

theorem logIdentity_wireCost (U : Set ℂ) :
    (logIdentityClass true).intrinsic U id = 0 := by
  apply le_antisymm _ bot_le
  exact ((logIdentityClass true).intrinsic_le_iff (n := 0)).mpr
    ⟨.directIdentity, ⟨fun _ _ => rfl, rfl⟩, le_rfl⟩

end Incidence
