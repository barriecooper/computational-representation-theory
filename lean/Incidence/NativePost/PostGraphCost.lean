module

public import Incidence.NativePost.PostSize

@[expose] public section

namespace NativePost.GraphCost

open Incidence.BoundedTM0 Incidence.BooleanCircuit

private def chain (a : A × Nat) (next : A → B × Nat) : B × Nat :=
  let b := next a.1
  (b.1, a.2 + b.2)

private def finish (a : A × Nat) (f : A → B) : B × Nat :=
  (f a.1, a.2)

@[simp] private theorem chain_result (a : A × Nat) (next : A → B × Nat) :
    (chain a next).1 = (next a.1).1 := rfl

@[simp] private theorem finish_result (a : A × Nat) (f : A → B) :
    (finish a f).1 = f a.1 := rfl

private theorem chain_replace (a : A × Nat) (next : A → B × Nat)
    {x : A} (h : a.1 = x) : (chain a next).1 = (next x).1 :=
  congrArg (fun v => (next v).1) h

private theorem finish_replace (a : A × Nat) (next : A → B)
    {x : A} (h : a.1 = x) : (finish a next).1 = next x :=
  congrArg next h

/-- Prepay the fixed enumeration and local expression construction of a
decoder. Each signal tests the finite situation list once. -/
def decodeSetup (q w : Nat) : Nat := 1000 * (q + w + 2) * (q + w + 2)

@[no_expose] def decode (N : Net m) (cells : Cell q w → Fin N.rows.size) (table : Table q 2) :
    N.Block (((q + 1) + (3 + 3)) + 4) × Nat :=
  chain ((), decodeSetup q w) fun _ =>
    chain (N.lowerBatch cells 3 scanExpr) fun S =>
      chain (S.net.lowerBatch (Sum.elim (fun v => S.keep (cells v)) S.output)
        ((q+1)*3) (selectorExpr ∘ finProdFinEquiv.symm)) fun T =>
        finish (T.net.lowerBatch (T.output ∘ finProdFinEquiv)
          (((q+1)+(3+3))+4) (signalExpr table ∘ (signalIndex q).symm)) fun U =>
          ⟨U.net, Net.prefix_trans (Net.prefix_trans S.extension T.extension) U.extension, U.output⟩

@[simp] theorem decode_erases (N : Net m) (cells : Cell q w → Fin N.rows.size) (table : Table q 2) :
    (decode N cells table).1 = NativePost.decode N cells table := by
  unfold decode
  rw [chain_result, chain_replace _ _ (Net.lowerBatch_erasure _ _ _ _),
    chain_replace _ _ (Net.lowerBatch_erasure _ _ _ _),
    finish_replace _ _ (Net.lowerBatch_erasure _ _ _ _)]
  rfl

@[no_expose] def step (N : Net m) (cells : Cell q w → Fin N.rows.size) (table : Table q 2) (lo : Int) :
    N.Block ((q + 1 + w) + w * 3) × Nat :=
  chain (decode N cells table) fun D =>
    chain ((), 100 * (q + 1 + w * 4)) fun _ =>
      finish (D.net.lowerBatch
        (Sum.elim (fun c => D.keep (cells c)) (D.output ∘ signalIndex q))
        ((q+1+w)+w*3) (updateExpr lo ∘ (cellIndex q w).symm)) fun U =>
        ⟨U.net, Net.prefix_trans D.extension U.extension, U.output⟩

@[simp] theorem step_erases (N : Net m) (cells : Cell q w → Fin N.rows.size) (table : Table q 2)
    (lo : Int) : (step N cells table lo).1 = NativePost.step N cells table lo := by
  unfold step
  rw [chain_replace _ _ (decode_erases _ _ _), chain_result,
    finish_replace _ _ (Net.lowerBatch_erasure _ _ _ _)]
  rfl

@[no_expose] def init (n f q : Nat) : Frame n q (width n f) × Nat :=
  chain ((), 20 * (n+1) + 100*(q+1+width n f*4)) fun _ =>
    finish ((inputNet n).lowerBatch inputWire _ (initExpr (lower f) n ∘ (cellIndex q (width n f)).symm)) fun I =>
      ⟨I.net, I.output ∘ cellIndex q (width n f)⟩

@[simp] theorem init_erases (n f q : Nat) : (init n f q).1 = initFrame n f q := by
  unfold init
  rw [chain_result, finish_replace _ _ (Net.lowerBatch_erasure _ _ _ _)]
  rfl

@[no_expose] def advance (F : Frame n q w) (m : Table q 2) (lo : Int) : Frame n q w × Nat :=
  finish (step F.net F.cells m lo) fun S => ⟨S.net, S.output ∘ cellIndex q w⟩

@[simp] theorem advance_erases (F : Frame n q w) (m : Table q 2) (lo : Int) :
    (advance F m lo).1 = F.advance m lo := by
  unfold advance
  rw [finish_replace _ _ (step_erases _ _ _ _)]
  rfl

@[no_expose] def unroll (m : Table q 2) (lo : Int) : Nat → Frame n q w → Frame n q w × Nat
  | 0, F => (F, 1)
  | r+1, F => chain (advance F m lo) fun G => unroll m lo r G

@[simp] theorem unroll_erases (m : Table q 2) (lo : Int) (r : Nat) (F : Frame n q w) :
    (unroll m lo r F).1 = NativePost.unroll m lo r F := by
  induction r generalizing F with
  | zero => rfl
  | succ r ih => simp only [unroll, chain_result, ih, advance_erases, NativePost.unroll]

@[no_expose] def run (m : Table q 2) (n f : Nat) : (Σ v, Circuit n v) × Nat :=
  chain (init n f q) fun I =>
    chain (unroll m (lower f) f I) fun F =>
      finish (decode F.net F.cells m) fun D =>
        ⟨D.net.rows.size, D.net.circuit (D.output (signalIndex q (statusBit 0)))⟩

theorem erasure (m : Table q 2) (n f : Nat) :
    (run m n f).1 = ⟨_, acceptanceCircuit m n f⟩ := by
  unfold run
  rw [chain_replace _ _ (init_erases _ _ _),
    chain_replace _ _ (unroll_erases _ _ _ _), finish_replace _ _ (decode_erases _ _ _)]
  rfl


def phaseScale (q w v : Nat) := v + 20 * (q + w + 2)

def phaseBudget (q w v : Nat) :=
  Net.lowerBatchBudget (phaseScale q w v) (phaseScale q w v) (phaseScale q w v)

private theorem batch_charge (N : Net m) (wire : V → Fin N.rows.size)
    (k : Nat) (e : Fin k → Expr V) (q w v g : Nat)
    (hn : N.rows.size ≤ v) (hk : k ≤ phaseScale q w v) (hg : g ≤ phaseScale q w v)
    (he : ∀ i, (e i).rows ≤ g) :
    (N.lowerBatch wire k e).2 ≤ phaseBudget q w v := by
  apply (Net.lowerBatch_bound N wire k e g he).trans
  have hv : N.rows.size ≤ phaseScale q w v := by unfold phaseScale; omega
  unfold phaseBudget Net.lowerBatchBudget
  gcongr

def decoderBudget (q w v : Nat) := decodeSetup q w + 3 * phaseBudget q w v

theorem decoder_bound (N : Net m) (cells : Cell q w → Fin N.rows.size) (table : Table q 2) :
    (decode N cells table).2 ≤ decoderBudget q w (decode N cells table).1.net.rows.size := by
  let S := N.lowerBatch cells 3 scanExpr
  let T := S.1.net.lowerBatch (Sum.elim (fun i => S.1.keep (cells i)) S.1.output)
    ((q+1)*3) (selectorExpr ∘ finProdFinEquiv.symm)
  let U := T.1.net.lowerBatch (T.1.output ∘ finProdFinEquiv)
    (((q+1)+(3+3))+4) (signalExpr table ∘ (signalIndex q).symm)
  let v := U.1.net.rows.size
  have ht : T.1.net.rows.size ≤ v := U.1.extension.size_le
  have hs := T.1.extension.size_le.trans ht
  have hn := S.1.extension.size_le.trans hs
  have hsC : S.2 ≤ phaseBudget q w v :=
    batch_charge N cells 3 scanExpr q w v (2*w+1) hn
      (by unfold phaseScale; omega) (by unfold phaseScale; omega) scan_rows_le
  have htC : T.2 ≤ phaseBudget q w v :=
    batch_charge S.1.net (Sum.elim (fun i => S.1.keep (cells i)) S.1.output)
      ((q+1)*3) (selectorExpr ∘ finProdFinEquiv.symm) q w v 1 hs
      (by unfold phaseScale; omega) (by unfold phaseScale; omega) (fun _ => le_rfl)
  have huC : U.2 ≤ phaseBudget q w v :=
    batch_charge T.1.net (T.1.output ∘ finProdFinEquiv)
      (((q+1)+(3+3))+4) (signalExpr table ∘ (signalIndex q).symm) q w v (3*(q+1)+1) ht
      (by unfold phaseScale; omega) (by unfold phaseScale; omega)
      (fun i => signal_rows_le table ((signalIndex q).symm i))
  change decodeSetup q w + (S.2 + (T.2 + U.2)) ≤ decoderBudget q w v
  unfold decoderBudget
  omega

def stepBudget (q w v : Nat) :=
  decoderBudget q w v + 100*(q+1+w*4) + phaseBudget q w v

def initBudget (q n w v : Nat) := 20*(n+1)+100*(q+1+w*4)+phaseBudget q w v

private theorem decoderBudget_mono {u v : Nat} (h : u ≤ v) :
    decoderBudget q w u ≤ decoderBudget q w v := by
  unfold decoderBudget phaseBudget Net.lowerBatchBudget phaseScale
  gcongr

private theorem stepBudget_mono {u v : Nat} (h : u ≤ v) :
    stepBudget q w u ≤ stepBudget q w v := by
  unfold stepBudget decoderBudget phaseBudget Net.lowerBatchBudget phaseScale
  gcongr

theorem step_bound (N : Net m) (cells : Cell q w → Fin N.rows.size) (table : Table q 2) (lo : Int) :
    (step N cells table lo).2 ≤ stepBudget q w (step N cells table lo).1.net.rows.size := by
  let D := decode N cells table
  let U := D.1.net.lowerBatch
    (Sum.elim (fun c => D.1.keep (cells c)) (D.1.output ∘ signalIndex q))
    ((q+1+w)+w*3) (updateExpr lo ∘ (cellIndex q w).symm)
  let v := U.1.net.rows.size
  have hd : D.1.net.rows.size ≤ v := U.1.extension.size_le
  have hD : D.2 ≤ decoderBudget q w v := (decoder_bound N cells table).trans (decoderBudget_mono hd)
  have hU : U.2 ≤ phaseBudget q w v :=
    batch_charge D.1.net (Sum.elim (fun c => D.1.keep (cells c)) (D.1.output ∘ signalIndex q))
      ((q+1+w)+w*3) (updateExpr lo ∘ (cellIndex q w).symm) q w v 9 hd
      (by unfold phaseScale; omega) (by unfold phaseScale; omega)
      (fun i => update_rows_le lo ((cellIndex q w).symm i))
  change D.2 + (100*(q+1+w*4) + U.2) ≤ stepBudget q w v
  unfold stepBudget
  omega

theorem init_bound (n f q : Nat) : (init n f q).2 ≤
    initBudget q n (width n f) (init n f q).1.net.rows.size := by
  let w := width n f
  let N := inputNet n
  let I := N.lowerBatch inputWire ((q+1+w)+w*3)
    (initExpr (lower f) n ∘ (cellIndex q w).symm)
  let v := I.1.net.rows.size
  have h := batch_charge N inputWire ((q+1+w)+w*3)
    (initExpr (lower f) n ∘ (cellIndex q w).symm) q w v 1 I.1.extension.size_le
    (by unfold phaseScale; omega) (by unfold phaseScale; omega)
    (fun i => init_rows_le _ _ ((cellIndex q w).symm i))
  change 20*(n+1) + 100*(q+1+w*4) + I.2 ≤ initBudget q n w v
  exact Nat.add_le_add_left h _

theorem unroll_size_le (m : Table q 2) (lo : Int) (r : Nat) (F : Frame n q w) :
    F.net.rows.size ≤ (unroll m lo r F).1.net.rows.size := by
  induction r generalizing F with
  | zero => exact le_rfl
  | succ r ih =>
    let G := advance F m lo
    have h : F.net.rows.size ≤ G.1.net.rows.size := (step F.net F.cells m lo).1.extension.size_le
    exact h.trans (ih G.1)

theorem unroll_bound (m : Table q 2) (lo : Int) (r : Nat) (F : Frame n q w) :
    (unroll m lo r F).2 ≤ 1 + r * stepBudget q w (unroll m lo r F).1.net.rows.size := by
  induction r generalizing F with
  | zero => simp [unroll]
  | succ r ih =>
    let G := advance F m lo
    let U := unroll m lo r G.1
    let v := U.1.net.rows.size
    have hg : G.1.net.rows.size ≤ v := unroll_size_le m lo r G.1
    have hG : G.2 ≤ stepBudget q w v :=
      (step_bound F.net F.cells m lo).trans (stepBudget_mono hg)
    have hU : U.2 ≤ 1 + r * stepBudget q w v := ih G.1
    change G.2 + U.2 ≤ 1 + (r+1) * stepBudget q w v
    rw [Nat.succ_mul]
    omega

def graphBudget (q n f w v : Nat) :=
  initBudget q n w v + (1 + f * stepBudget q w v) + decoderBudget q w v

theorem charge_bound (m : Table q 2) (n f : Nat) :
    (run m n f).2 ≤ graphBudget q n f (width n f) (vertexBound q n f) := by
  let w := width n f
  let I := init n f q
  let U := unroll m (lower f) f I.1
  let D := decode U.1.net U.1.cells m
  let v := D.1.net.rows.size
  have hu : U.1.net.rows.size ≤ v := D.1.extension.size_le
  have hi : I.1.net.rows.size ≤ v := (unroll_size_le m (lower f) f I.1).trans hu
  have hI : I.2 ≤ initBudget q n w v := (init_bound n f q).trans (by
    unfold initBudget phaseBudget Net.lowerBatchBudget phaseScale
    gcongr)
  have hU : U.2 ≤ 1 + f * stepBudget q w v :=
    (unroll_bound m (lower f) f I.1).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left f (stepBudget_mono hu)) 1)
  have hD : D.2 ≤ decoderBudget q w v := decoder_bound U.1.net U.1.cells m
  have hv : v ≤ vertexBound q n f := by
    change (run m n f).1.1 ≤ _
    rw [erasure]
    exact vertex_bound m n f
  calc
    (run m n f).2 ≤ graphBudget q n f w v := by
      change I.2 + (U.2 + D.2) ≤ _
      unfold graphBudget
      omega
    _ ≤ _ := by
      unfold graphBudget stepBudget initBudget decoderBudget phaseBudget Net.lowerBatchBudget phaseScale
      gcongr

#print axioms run
#print axioms erasure
#print axioms charge_bound

end NativePost.GraphCost
