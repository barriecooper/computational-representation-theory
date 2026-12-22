module

public import CRT.Examples.Representations.Unfolding.GainHodge
public import CRT.Algebraic.Deformation.GainPremium

/-! # Marked program with three output-rooted gain banks and a fixed weak channel -/

@[expose] public section
noncomputable section
namespace Incidence.SquareForest
open LinearMap GainBanks Budget Filter
open scoped Topology
variable {n : ℕ} {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
/-- Unit Euclidean coordinates on the output roots. -/
abbrev Outputs (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable (k : ℝ) (C : Outputs n →ₗ[ℝ] Z)

/-- The three copies use the original eliminated response in unit slot coordinates. -/
def bank (n : ℕ) : Outputs n →ₗ[ℝ] Outputs n :=
  response (fun _ => 1) (fun _ => one_pos) 1 k

/-- The bank evaluates the eliminated gain response at unit input. -/
theorem bank_apply (u : Outputs n) (i : Fin n) :
    bank k n u i = gains n 1 k (fun j => u j) i := by
  rw [bank,response_apply,independent,one_pow,one_smul]

/-- Run the three independent banks before either readout. -/
def runBanks (n : ℕ) : Slots (Outputs n) →ₗ[ℝ] Slots (Outputs n) where
  toFun x := triple (bank k n x.fst) (bank k n x.snd.fst) (bank k n x.snd.snd)
  map_add' x y := by simp only [WithLp.add_fst,WithLp.add_snd,map_add]; rfl
  map_smul' r x := by simp only [WithLp.smul_fst,WithLp.smul_snd,map_smul]; rfl

/-- Sum the first two executed banks. -/
def observed (n : ℕ) := front.comp (runBanks k n)

/-- Apply the downstream map to the last two executed banks. -/
def emerging := (C.comp back).comp (runBanks k n)

/-- Stack the ordinary reading with the weak channel at scale t. -/
def program (t : ℝ) := stack (observed k n) (emerging k C) t

/-- Evaluate the marked readouts on three chosen slot vectors. -/
theorem semantics (a b c : Outputs n) (t : ℝ) :
    program k C t (triple a b c) =
      WithLp.toLp 2 (bank k n a + bank k n b,t • C (bank k n b + bank k n c)) := by
  rfl

/-- At unit input the executed program agrees with the two abstract bank readings. -/
theorem factors (t : ℝ) : program k C t = stack front (C.comp back) t := by
  have e : bank k n = LinearMap.id := by
    apply LinearMap.ext
    intro u
    rw [bank,response_apply,one_pow,one_smul]
    rfl
  have a : runBanks k n = LinearMap.id := by
    apply LinearMap.ext
    intro u
    change triple (bank k n u.fst) (bank k n u.snd.fst) (bank k n u.snd.snd) = u
    rw [e]
    rfl
  unfold program observed emerging
  rw [a,comp_id,comp_id]

/-- The outer tie preserves the base image. -/
theorem base_image :
    (GainBanks.shared (Outputs n)).map (program k C 0) = range (program k C 0) := by
  rw [factors]
  refine le_antisymm (Relative.image_le _ _) ?_
  rintro _ ⟨x,rfl⟩
  obtain ⟨u,hu,h⟩ := (show front x ∈ (GainBanks.shared (Outputs n)).map front by
    rw [unchanged]; exact mem_range_self _ _)
  exact ⟨u,hu,by rw [stack_apply,stack_apply,h,zero_smul,zero_smul]⟩

/-- A nonzero slot witnesses a nontrivial proper kernel. -/
theorem proper_kernel (u : Outputs n) (hu : u ≠ 0) :
    ker (program k C 0) ≠ ⊥ ∧ ker (program k C 0) ≠ ⊤ := by
  rw [factors,stack,zero_smul,rows_ker]
  constructor
  · intro h
    have a : (optimal u).val = 0 := (Submodule.eq_bot_iff _).mp h _ (optimal u).property
    have b := realizes u
    rw [a,map_zero] at b
    exact hu b.symm
  intro h
  have a := LinearMap.mem_ker.mp ((Submodule.eq_top_iff').mp h (triple u 0 0))
  exact hu ((add_zero u).symm.trans a)

/-- Compare free and outer-tied limiting errors on the same weak target. -/
theorem comparison (y : Z) {R : ℝ} (hr : 0 < R) :
    let target := WithLp.toLp 2 ((0 : Outputs n),y)
    Tendsto (fun t => value (program k C t) target (R / |t|)) (𝓝[≠] 0)
      (𝓝 (value C y (Real.sqrt (3 / 2) * R))) ∧
    Tendsto (fun t => tiedPrice (program k C t) (GainBanks.shared (Outputs n)) target (R / |t|))
      (𝓝[≠] 0) (𝓝 ‖y‖) := by
  intro target
  simp only [factors]
  exact ⟨free_limit C y hr,tied_limit C y hr⟩

/-- An adjacent tie leaves the original downstream radius available. -/
theorem adjacent_comparison (y : Z) {R : ℝ} (hr : 0 < R) :
    Tendsto (fun t => tiedPrice (program k C t) (adjacent (Outputs n))
      (WithLp.toLp 2 ((0 : Outputs n),y)) (R / |t|)) (𝓝[≠] 0) (𝓝 (value C y R)) := by
  simp only [factors]
  exact adjacent_limit C y hr

end Incidence.SquareForest
