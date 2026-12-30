import QG.Scalar.Laboratory.Communication.Offers.DatedResidual
import QG.Scalar.Laboratory.Communication.Offers.TrialChecked

/-! Sum the two original retained-flag column errors for the dated trial read. -/

noncomputable section
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing
open private two_mul_sqrt_dated_flag_errors_le from QG.Scalar.Laboratory.Communication.Offers.DatedResidual

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} {A : OscFrame w ι}
  {n : ℕ} {δ : ℝ}

/-- The per-flag errors on the original waited fresh stock pay the exact
residual required for `freshTrial_checked_of_read`. -/
theorem trialDatedResidual_sqrt_le_of_centreColumnError {β : Type} [Fintype β]
    {press : β → (ι → ℕ) → ι → ℕ} (o : Fresh A press) (accepted : Bool) (zero : β)
    (T : β → Iso x.H x.H) (σ : State x.H) (dt : ℝ) (hδ : 0 ≤ δ) (hCard : Fintype.card β ≤ 32)
    (hError : ∀ i (accept : Bool), let f := if accept then none else some i
      centreColumnError (fun m => x.wait (c.length * dt) (freshBranch o i f (o.supply.stock.vec m)))
        (fun m => if accept = accepted then T (if accept then i else zero) (σ.vec m) else 0) ≤
          ENNReal.ofReal (clockProjectionBudget n 32 δ)) :
    2 * Real.sqrt (trialDatedResidual o accepted zero T σ dt) ≤ δ := by
  let u (i : β) (accept : Bool) (m : ℕ) :=
    x.wait (c.length * dt) (freshBranch o i (if accept then none else some i) (o.supply.stock.vec m))
  let v (i : β) (accept : Bool) (m : ℕ) :=
    if accept = accepted then T (if accept then i else zero) (σ.vec m) else 0
  have h := two_mul_sqrt_dated_flag_errors_le hCard hδ u v hError
  cases accepted <;> simpa [u, v, freshBranch, trialDatedResidual] using h

end QG.Scalar.Measurements.Laboratory
