module

public import CRT.Algebraic.Observation.GuardGap
public import CRT.Algebraic.Observation.WireTrace

/-!
# Real sign partners on the original complex wires
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure.Monitor
open Matrix Module
open scoped InnerProductSpace
variable {n k l : ℕ} {J A D : Sq n} {M W : Table n} {a b τ ε r : ℝ}

/-- The port coordinates with the installed Hilbert norm. -/
def pack (x y : Fin n → ℂ) : Wires n := WithLp.toLp 2 (Sum.elim x y)

/-- Exhaust the Hilbert space by raw port pairs. -/
theorem unpack (v : Wires n) : ∃ x y, v = pack x y := by
  refine ⟨v.ofLp ∘ Sum.inl,v.ofLp ∘ Sum.inr,?_⟩
  ext i
  cases i <;> rfl

/-- Entrywise conjugation as a real map. -/
def barWire : Wires n →ₗ[ℝ] Wires n where
  toFun x := WithLp.toLp 2 (star x.ofLp)
  map_add' _ _ := by simp
  map_smul' c x := by ext i; simp [Complex.real_smul]

/-- Real self-adjoint representative of a complex symmetric response. -/
def reflect (M : Table n) := barWire.comp (M.toEuclideanLin.restrictScalars ℝ)

/-- Reverse the sign at the second port. -/
def signWire : Wires n →ₗ[ℝ] Wires n :=
  (fromBlocks 1 0 0 (-1) : Table n).toEuclideanLin.restrictScalars ℝ

/-- Anti-linear quarter turn on the port pair. -/
def turn : Wires n →ₗ[ℝ] Wires n :=
  barWire.comp ((fromBlocks 0 (-1) 1 0 : Table n).toEuclideanLin.restrictScalars ℝ)

/-- Reflection fixing the cheap graph. -/
def parity (J : Sq n) := (fromBlocks 0 (-J) J 0 : Table n).toEuclideanLin.restrictScalars ℝ

/-- Orthogonal projection onto the expensive monitor graph. -/
def costly (J : Sq n) := (1/2 : ℝ) • (LinearMap.id - parity J)

private theorem ss (x y : Fin n → ℂ) : signWire (pack x y) = pack x (-y) := by
  change WithLp.toLp 2 ((fromBlocks 1 0 0 (-1) : Table n) *ᵥ Sum.elim x y) = _
  rw [fromBlocks_mulVec]
  simp [pack,neg_mulVec]

private theorem ll (x y : Fin n → ℂ) : turn (pack x y) = pack (-star y) (star x) := by
  change WithLp.toLp 2 (star ((fromBlocks 0 (-1) 1 0 : Table n) *ᵥ Sum.elim x y)) = _
  rw [fromBlocks_mulVec]
  ext i
  cases i <;> simp [pack,neg_mulVec]

private theorem pp (x y : Fin n → ℂ) :
    parity J (pack x y) = pack (-(J *ᵥ y)) (J *ᵥ x) := by
  change WithLp.toLp 2 ((fromBlocks 0 (-J) J 0 : Table n) *ᵥ Sum.elim x y) = _
  rw [fromBlocks_mulVec]
  simp [pack,neg_mulVec]

private theorem ff (x y : Fin n → ℂ) :
    reflect (block A 1 D) (pack x y) = pack (star (A *ᵥ x + y)) (star (x + D *ᵥ y)) := by
  change WithLp.toLp 2 (star (block A 1 D *ᵥ Sum.elim x y)) = _
  rw [block,fromBlocks_mulVec]
  ext i
  cases i <;> simp [pack]

private theorem nn (x y : Fin n → ℂ) : ‖pack x y‖^2 = energy x + energy y :=
  size_sq x y

/-- The anti-linear conjugation leaves the measured gain unchanged. -/
theorem reflect_norm (M : Table n) (x y : Fin n → ℂ) :
    ‖reflect M (pack x y)‖ = response M x y := by
  change amp (star (M *ᵥ Sum.elim x y)) = amp (M *ᵥ Sum.elim x y)
  have eq (v : Fin n ⊕ Fin n → ℂ) : amp (star v)^2 = amp v^2 := by simp [amp_sq]
  have h := eq (M *ᵥ Sum.elim x y)
  unfold amp at *
  nlinarith [norm_nonneg (WithLp.toLp 2 (M *ᵥ Sum.elim x y)),
    norm_nonneg (WithLp.toLp 2 (star (M *ᵥ Sum.elim x y)))]

/-- Recover the expensive energy with the factor of two from the graph norm. -/
theorem costly_sq (t : Rotation J) (x y : Fin n → ℂ) :
    ‖costly J (pack x y)‖^2 = energy (y-J *ᵥ x)/2 := by
  have e : pack x y - parity J (pack x y) = pack (J *ᵥ (y-J *ᵥ x)) (y-J *ᵥ x) := by
    rw [pp,mulVec_sub,t.twice]
    ext i
    cases i <;> simp [pack,add_comm]
  change ‖(1/2 : ℝ) • (pack x y - parity J (pack x y))‖^2 = _
  rw [norm_smul,e,mul_pow,nn,t.iso,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  ring
private theorem innerIso (T : Wires n →ₗ[ℝ] Wires n) (i : ∀ x, ‖T x‖ = ‖x‖)
    (x y : Wires n) : ⟪T x,T y⟫_ℝ = ⟪x,y⟫_ℝ := by
  have e := i (x+y)
  rw [map_add] at e
  have v := congrArg (fun z : ℝ => z^2) e
  rw [norm_add_sq_real,norm_add_sq_real,i,i] at v
  linarith

private theorem pairing (M : Table n) (x y : Wires n) :
    ⟪reflect M x,y⟫_ℝ = RCLike.re (y.ofLp ⬝ᵥ M *ᵥ x.ofLp) := by
  change ⟪(WithLp.toLp 2 (star (M *ᵥ x.ofLp)) : Wires n),y⟫_ℝ = (y.ofLp ⬝ᵥ M *ᵥ x.ofLp).re
  simp [PiLp.inner_apply,Complex.inner,dotProduct,Complex.re_sum]
  ring

private theorem normEq {v w : Wires n} (e : ‖v‖^2 = ‖w‖^2) : ‖v‖ = ‖w‖ := by
  nlinarith [norm_nonneg v,norm_nonneg w]

/-- The mixed identity and ordinary transpose symmetry force all partner
identities, including for complex pure gates. -/
theorem wirePartner (t : Rotation J) (realJ : ∀ x, star (J *ᵥ x) = J *ᵥ star x)
    (sa : A.IsSymm) (sd : D.IsSymm) :
    Guard.Partner (reflect (block A 1 D)) signWire turn (costly J) := by
  have pi (x) : ‖parity J x‖ = ‖x‖ := by
    obtain ⟨x,y,rfl⟩ := unpack x
    apply normEq
    rw [pp,nn,nn,show ∀ v : Fin n → ℂ, energy (-v) = energy v by simp [energy],
      t.iso,t.iso,add_comm]
  have inv (x) : parity J (parity J x) = x := by
    obtain ⟨x,y,rfl⟩ := unpack x
    rw [pp,pp,mulVec_neg,t.twice,t.twice,neg_neg,neg_neg]
  have ti (x : Wires n) : ‖turn x‖ = ‖x‖ := by
    obtain ⟨x,y,rfl⟩ := unpack x
    apply normEq
    rw [ll,nn,nn]
    simp [energy,add_comm]
  have proj (v) : costly J v = (1/2:ℝ) • (v-parity J v) := rfl
  refine ⟨?_,?_,?_,?_,?_,?_,ti,?_,?_,?_⟩
  · intro x y
    have sym : (block A 1 D).IsSymm := IsSymm.fromBlocks sa rfl sd
    rw [real_inner_comm _ x,pairing,pairing,sym.dotProduct_mulVec_comm]
  · intro x
    rw [proj,proj,map_smul,map_sub,inv]
    module
  · intro x y
    have d := innerIso _ pi x (parity J y)
    rw [inv] at d
    rw [proj,proj,real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_sub_right,d]
  · intro x
    obtain ⟨x,y,rfl⟩ := unpack x
    apply normEq
    rw [ss,nn,nn]
    simp [energy]
  · intro x
    obtain ⟨x,y,rfl⟩ := unpack x
    rw [ss,ss,neg_neg]
  · intro x
    have d : parity J (signWire x) = -signWire (parity J x) := by
      obtain ⟨x,y,rfl⟩ := unpack x
      rw [ss,pp,pp,ss,mulVec_neg]
      ext i
      cases i <;> simp [pack]
    rw [proj,proj,d,map_sub,map_smul,map_sub]
    module
  · intro x y
    have neg : turn (turn y) = -y := by
      obtain ⟨x,y,rfl⟩ := unpack y
      rw [ll,ll]
      ext i
      cases i <;> simp [pack]
    have d := innerIso _ ti x (turn y)
    rw [neg,inner_neg_right] at d
    exact d.symm
  · intro x
    rw [proj,proj,map_smul,map_sub]
    obtain ⟨x,y,rfl⟩ := unpack x
    rw [ll,pp,pp,ll,star_neg,realJ,realJ,mulVec_neg]
  intro x
  obtain ⟨x,y,rfl⟩ := unpack x
  rw [ss,ff,ff,ss,ll,mulVec_neg]
  ext i
  cases i <;> simp [pack,Complex.real_smul] <;> ring

end Incidence.Pure.Monitor
