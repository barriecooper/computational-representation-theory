module

public import CRT.Algebraic.Deformation.Lifting.PencilLifts

@[expose] public section

namespace Incidence.BilinearTensor

open Module LinearMap
noncomputable section

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable (T : End ℂ V) (S : End ℂ W) (f : V →ₗ[ℂ] W)

/-- Reflection of the socle filtration through depth d. -/
def ReflectsDepth (d : ℕ) : Prop :=
  ∀ (z : ℂ) (m : ℕ), m ≤ d → ∀ v, (T - z • 1) v = 0 →
    f v ∈ range ((S - z • 1)^m) → v ∈ range ((T - z • 1)^m)

def Intertwines : Prop := ∀ v, f (T v) = S (f v)

def HasRetraction : Prop :=
  ∃ g : W →ₗ[ℂ] V, Intertwines S T g ∧ ∀ v, g (f v) = v

theorem Intertwines.shift (h : Intertwines T S f) (z : ℂ) :
    Intertwines (T - z • 1) (S - z • 1) f := by
  intro v
  simp [h v]

theorem Intertwines.power (h : Intertwines T S f) (m : ℕ) :
    Intertwines (T^m) (S^m) f := by
  induction m with
  | zero => intro v; simp
  | succ m ih =>
    intro v
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,h,ih]

theorem HasRetraction.reflects (h : HasRetraction T S f) (d : ℕ) :
    ReflectsDepth T S f d := by
  obtain ⟨g,hg,he⟩ := h
  rintro z m _ v _ ⟨w,hw⟩
  exact ⟨g w,by rw [← Intertwines.power _ _ _ (Intertwines.shift _ _ _ hg z) m w,hw,he]⟩

private def chainMap (φ : Dual ℂ W) : ℕ → V → W →ₗ[ℂ] V
  | 0, v => φ.smulRight v
  | m+1, v => chainMap φ m (T v) + (φ.comp (S^m.succ)).smulRight v

private theorem chain_end (φ : Dual ℂ W) (w : W) (hw : S w = 0)
    (m : ℕ) (v : V) : chainMap T S φ m v w = φ w • (T^m) v := by
  induction m generalizing v with
  | zero => simp [chainMap]
  | succ m ih =>
    simp only [chainMap,LinearMap.add_apply,ih,smulRight_apply,LinearMap.comp_apply,pow_succ,
      mul_apply_eq_comp,hw,map_zero,zero_smul,add_zero]

private theorem chain_step (φ : Dual ℂ W) (m : ℕ) (v : V) (hv : (T^(m+1)) v = 0)
    (w : W) : chainMap T S φ m v (S w) =
      T (chainMap T S φ m v w) + φ ((S^(m+1)) w) • v := by
  induction m generalizing v with
  | zero => simp at hv; simp [chainMap,hv]
  | succ m ih =>
    rw [pow_succ,mul_apply_eq_comp] at hv
    simp only [chainMap,LinearMap.add_apply,ih _ hv,smulRight_apply,LinearMap.comp_apply,map_add,map_smul,
      pow_succ S (m+1),mul_apply_eq_comp]


variable [FiniteDimensional ℂ V]

theorem depth_ceiling (x : V) (hx : T x = 0)
    (h : x ∈ range (T^finrank ℂ V)) : x = 0 := by
  obtain ⟨v,rfl⟩ := h
  apply LinearMap.mem_ker.mp
  apply End.ker_pow_le_ker_pow_finrank T (finrank ℂ V+1)
  rw [LinearMap.mem_ker,pow_succ',mul_apply_eq_comp,hx]

/-- A functional separating a terminal vector from the next target layer
gives an intertwiner fixing that vector after composition. -/
theorem terminal_correction (hf : Intertwines T S f)
    (hr : ReflectsDepth T S f (finrank ℂ V)) (z : ℂ) (x : V)
    (hx : T x = z • x) (hn : x ≠ 0) :
    ∃ g : W →ₗ[ℂ] V, Intertwines S T g ∧ g (f x) = x := by
  classical
  let F := T - z • 1
  let G := S - z • 1
  have he : F x = 0 := by simp [F,hx]
  have he' : G (f x) = 0 := by simp [G,← hf x,hx]
  let P (m : ℕ) := x ∈ range (F^m)
  let m := Nat.findGreatest P (finrank ℂ V)
  have hm : P m := Nat.findGreatest_spec (Nat.zero_le _) (show P 0 by
    exact ⟨x,by simp⟩)
  have hl : m < finrank ℂ V := by
    refine lt_of_le_of_ne (Nat.findGreatest_le _) ?_
    intro h
    rw [h] at hm
    exact hn (depth_ceiling F x he hm)
  let U := range (G^(m+1))
  have hq : U.mkQ (f x) ≠ 0 := by
    intro h
    have hu := (Submodule.Quotient.mk_eq_zero U).mp h
    have hh : P (m+1) := hr z _ hl x he hu
    exact (Nat.not_succ_le_self m) (Nat.le_findGreatest hl hh)
  obtain ⟨ψ,hψ⟩ := Projective.exists_dual_eq_one ℂ hq
  let φ := ψ.comp U.mkQ
  obtain ⟨v,hv⟩ := hm
  have hv' : (F^(m+1)) v = 0 := by rw [pow_succ',mul_apply_eq_comp,hv,he]
  let g := chainMap F G φ m v
  refine ⟨g,?_,?_⟩
  · intro w
    have hz : φ ((G^(m+1)) w) = 0 := by
      change ψ (U.mkQ _) = 0
      rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero U).mpr ⟨w,rfl⟩,map_zero]
    have h : g (G w) = F (g w) := by unfold g; rw [chain_step _ _ _ _ _ hv',hz,zero_smul,add_zero]
    simpa [F,G] using h
  · unfold g
    rw [chain_end _ _ _ _ he',hv,show φ (f x) = 1 from hψ,one_smul]

/-- Maximize the fixed space. A nonzero error image contains an eigenvector,
and correcting it strictly enlarges the fixed space. -/
theorem reflectsDepth_iff (hf : Intertwines T S f) :
    ReflectsDepth T S f (finrank ℂ V) ↔ HasRetraction T S f := by
  classical
  refine ⟨fun hr => ?_,fun h => HasRetraction.reflects _ _ _ h _⟩
  let E (g : W →ₗ[ℂ] V) : End ℂ V := 1 - g.comp f
  let P (n : ℕ) := ∃ g : W →ₗ[ℂ] V, Intertwines S T g ∧ finrank ℂ (ker (E g)) = n
  have h0 : P (finrank ℂ (ker (E 0))) := ⟨0,fun v => by simp,rfl⟩
  obtain ⟨g,hg,hm⟩ := Nat.findGreatest_spec (ker (E 0)).finrank_le h0
  refine ⟨g,hg,fun v => ?_⟩
  by_contra hv
  let U := range (E g)
  have he (x) : E g x = x - g (f x) := rfl
  have hu (x) (hx : x ∈ U) : T x ∈ U := by
    obtain ⟨y,rfl⟩ := hx
    exact ⟨T y,by rw [he,he,hf,hg,map_sub]⟩
  have : Nontrivial U :=
    ⟨⟨⟨E g v,⟨v,rfl⟩⟩,0,fun h => hv (sub_eq_zero.mp
      (show v - g (f v) = 0 from congrArg Subtype.val h)).symm⟩⟩
  obtain ⟨z,hz⟩ := End.exists_eigenvalue (T.restrict hu)
  obtain ⟨x,hx⟩ := hz.exists_hasEigenvector
  obtain ⟨hx,hn⟩ := End.hasEigenvector_iff.mp hx
  have hx' : T x.val = z • x.val :=
    congrArg Subtype.val (End.mem_eigenspace_iff.mp hx)
  obtain ⟨a,ha,ha'⟩ := terminal_correction T S f hf hr z x.val hx'
    (fun h => hn (Subtype.ext h))
  let b := g + a.comp (1 - f.comp g : End ℂ W)
  have hb : Intertwines S T b := by
    intro w
    simp only [b,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,
      one_apply_eq_self,map_add,map_sub,hg w,hf (g w),ha w,ha (f (g w))]
  have hb' (w) : E b w = E g w - a (f (E g w)) := by
    simp only [E,b,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,
      one_apply_eq_self,map_sub,sub_add_eq_sub_sub]
  have hlt : ker (E g) < ker (E b) := by
    refine lt_of_le_not_ge (fun w hw => ?_) (fun h => ?_)
    · rw [LinearMap.mem_ker,hb',LinearMap.mem_ker.mp hw,map_zero,map_zero,sub_zero]
    · obtain ⟨w,hw⟩ := x.property
      have hwb : w ∈ ker (E b) := by rw [LinearMap.mem_ker,hb',hw,ha',sub_self]
      exact hn (Subtype.ext (hw.symm.trans (LinearMap.mem_ker.mp (h hwb))))
  have hle := Nat.le_findGreatest (ker (E b)).finrank_le (show P _ from ⟨b,hb,rfl⟩)
  exact (not_lt_of_ge (hle.trans_eq hm.symm)) (Submodule.finrank_lt_finrank_of_lt hlt)

theorem reflects_all_iff (hf : Intertwines T S f) :
    (∀ d, ReflectsDepth T S f d) ↔ HasRetraction T S f :=
  ⟨fun h => (reflectsDepth_iff T S f hf).mp (h _),fun h => HasRetraction.reflects _ _ _ h⟩

end
end Incidence.BilinearTensor
