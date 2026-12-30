import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPhysicalExchange
import QG.Scalar.Integration.Operations.Admission

/-! The exact ordinary and physical receipts are involutions on the joint apparatus. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.ReceiptPulseInvolution

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.ScalarModel.Null QG.Boson QG.Recognition QG.Witness
open QG.Scalar.Integration (splitUnitary splitUnitary_pair)
open ReceiptOrdinaryExchange (memoryCoherent)
open private liftPhaseAdjoint from QG.Canonical.BlackHoles.ExchangeAdmission
open private swapBasis from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFreeCharge
open private memory_eq from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPhysicalExchange
open private column column_total exchangeLabel exchangeLabel_involutive replace_eq from
  QG.Scalar.BlackHoles.Binding.Receipts.ReceiptOrdinaryExchange

variable {c : Constants} {x : Realized c} {F : Barrier} {s : Span F}
  {R T a b : ℝ} {L : Catch s R T a b} {H : Harmonics} (W : Swap x H L)

/-- Applying an ordinary receipt twice restores the full joint input. -/
theorem ordinary_involutive (hR : 0 < R) : Function.Involutive W.W := by
  let u := L.packet c H
  let hu := ReceiptFrame.packet_valid L c H hR
  let hg := ReceiptFrame.packet_pair L c H hR
  let e := column (x := x) W.kit.split (swapBasis W)
  let f := exchangeLabel u hu
  have hw (p : ValidAmp × (Fin L.count → ℂ)) : W.W (e p) = e (f p) := by
    rcases p with ⟨⟨g, h⟩, z⟩
    simp only [e, f, column, exchangeLabel, replace_eq, ← memory_eq W]
    exact W.exchange g h z
  have hh : W.W.trans W.W = LinearIsometryEquiv.refl ℂ W.kit.H.E := by
    apply unitaryOnTotal (column_total (x := x) W.kit.split (swapBasis W))
    intro p
    change W.W (W.W (e p)) = e p
    rw [hw, hw]
    exact congrArg e (exchangeLabel_involutive u hu hg p)
  intro v
  exact DFunLike.congr_fun hh v

private def lift : Unitary W.kit.H W.kit.H :=
  splitUnitary W.kit.split W.phase (LinearIsometryEquiv.refl ℂ _)

private theorem lift_op :
    unitaryOp (lift W) = W.kit.split.left.pull (unitaryOp W.phase) := by
  apply onTotal (pairTotal W.kit.split)
  rintro ⟨v, m⟩
  change lift W (W.kit.split.pair v m) = _
  rw [lift, splitUnitary_pair, W.kit.split.first]
  rfl

/-- Both frozen receipt branches extend to a unitary on arbitrary field
and memory inputs. -/
def branch (physical : Bool) : Unitary W.kit.H W.kit.H :=
  if physical then ((lift W).symm.trans W.W).trans (lift W) else W.W

theorem branch_finish (physical : Bool) (v : x.H.E) :
    branch W physical (W.start v) = W.finish physical v := by
  cases physical
  · rfl
  · rw [← ReceiptPhysicalExchange.physicalSwap_start]
    have hAdj : unitaryOp (lift W).symm = W.kit.split.left.pull (unitaryOp W.phase.symm) := by
      calc
        _ = (unitaryOp (lift W)).adjoint := (lift W).adjoint_eq_symm.symm
        _ = _ := by rw [lift_op]; exact liftPhaseAdjoint W.kit.split W.phase
    have he : unitaryOp (branch W true) = ReceiptPhysicalExchange.physicalSwap W := by
      ext y
      simp only [ReceiptPhysicalExchange.physicalSwap, ← lift_op W, ← hAdj, mul_apply_eq_comp]
      rfl
    exact DFunLike.congr_fun he _

theorem branch_involutive (hR : 0 < R) (physical : Bool) :
    Function.Involutive (branch W physical) := by
  have hw := ordinary_involutive W hR
  cases physical
  · exact hw
  · intro v
    let U := lift W
    change U (W.W (U.symm (U (W.W (U.symm v))))) = v
    rw [U.symm_apply_apply, hw, U.apply_symm_apply]

end QG.Scalar.Binding.ReceiptPulseInvolution
