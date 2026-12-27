module

public import CRT.Representations.Feedback.ScanGap
public import CRT.Representations.Feedback.TariffWork
public import CRT.Representations.Feedback.MatrixReads

/-!
# A strict crossover for the shared stop

The diagnostic model charges one unit per matrix cell and per pair
test, leaving all other costs at zero. This is an exact statement in
that model only. Use cumulative for other weights and variable costs.
-/

@[expose] public section
namespace Incidence.Stop.Budget
open ChargedRunner ChargedRunner.Cache
variable (n d : ℕ)

/-- The fixed shared-stop market staged in the indicated mode. -/
def staged := prepareStage (erase n d) (base (n+1)) (sale n d) (order n) (sites n)

/-- Measured comparison and list costs of actual planning on the prepared rows. -/
def record :=
  let m := sale n d
  Prim.audit (base (n+1)) m.roots (order n)
    (direct m (measuredBank (erase n d) m (order n)).1)

/-- Matrix reads at setup only. Construction is a distinct accounting item. -/
def premium := (record n d).2.cutCells + (record n d).2.tallyCells

/-- Savings in scans per query, independently of the storage tariff. -/
def delta := (n+1)*((d+2)*(d+1))

/-- Both operational counts on the original tariff, including actual pruning. -/
theorem countsAtZero :
    scans (staged n d .selected) (sale n d).weight = (n+2)*(d+2) ∧
    scans (staged n d .cached) (sale n d).weight = (n+1)*((d+2)*(d+2))+(d+2) := by
  obtain ⟨g,h,_⟩ := saving n d
  obtain ⟨s,_,k,_,p,_⟩ := rivals n d
  unfold scans staged
  rw [selectedAgain,cachedAgain _ (ready n d)]
  change ((planned (erase n d) (base (n+1)) (sale n d) (order n)).map Prod.snd).getD 0 = _ ∧ _
  rw [h]
  unfold answer prepareStage
  rw [k]
  exact ⟨rfl,p⟩

/-- Exact first strict win in a specified two-counter model for any list of tariffs. -/
theorem crossover (ws : List (Point n d → ℕ)) :
    batch (staged n d .selected) (premium n d) 1 (fun _ => 0) ws <
      batch (staged n d .cached) 0 1 (fun _ => 0) ws ↔
    premium n d / delta n d + 1 ≤ ws.length := by
  have eq : (n+1)*((d+2)*(d+2))+(d+2) = (n+2)*(d+2)+delta n d := by
    unfold delta
    rw [show (d+2)*(d+2) = (d+2)*(d+1)+(d+2) from Nat.mul_succ _ _,
      Nat.mul_add,show (n+2)*(d+2) = (n+1)*(d+2)+(d+2) from Nat.succ_mul _ _]
    omega
  have pos : 0 < delta n d := Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  unfold staged
  rw [amortise (ready n d),amortise (ready n d)]
  have k := countsAtZero n d
  unfold staged at k
  simp only [k.1,k.2,eq,one_mul,add_lt_add_iff_right]
  simpa only [Nat.zero_add] using threshold 0 (premium n d) ((n+2)*(d+2)) _ ws.length pos

end Incidence.Stop.Budget
