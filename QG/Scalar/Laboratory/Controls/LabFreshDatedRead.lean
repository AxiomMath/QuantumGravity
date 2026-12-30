import QG.Scalar.Laboratory.Controls.LabDatedFlagComparison
import QG.Scalar.Laboratory.Controls.LabCalibrationIdeal

/-! One dated comparison for each of the original calibration offers. -/

noncomputable section
open scoped Classical InnerProductSpace
namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab

variable {β : Type} [Fintype β]
variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} {A : OscFrame w ι}
variable {press : β → (ι → ℕ) → ι → ℕ}

/-- The original fresh check on the specified input promise follows
from the dated column residual against a supply with the exact
terminal calibration law. It retains the original nested record flag. -/
theorem labFresh_checked_of_dated_columns
    (o : QG.Canonical.Timing.Fresh A press) (accepted : Bool) (zero : β)
    (D : Channel x.H (Register Report)) (ideal : Pull (Register β) (Register Report))
    (dt δ : ℝ) (P : Set (State (Register β))) (U : Supply β x.H o.joint)
    (hU : ∀ M F, U.output.pull (o.split.left.pull (D.pull M) * o.split.right.pull F) =
      if accepted then ev (ket none) F • ideal M
      else ev (ket zero) (ideal M) •
        ∑ i, ∑ j, ⟪ket (some i), F (ket (some j))⟫_ℂ • mu i j)
    (V : Iso o.joint o.joint)
    (hV : ∀ u f, V (o.split.pair u f) = o.split.pair (x.wait (c.length * dt) u) f)
    (hδ : 2 * Real.sqrt (∑ i : β, ∑' n,
      ‖V (o.supply.enter i (o.supply.stock.vec n)) - U.enter i (U.stock.vec n)‖ ^ 2) ≤ δ) :
    o.checked accepted zero D ideal dt δ P := by
  obtain ⟨E, S, Φ, Ψ, hActual, hIdeal, hError⟩ :=
    labSupply_fullFlags_of_dated_columns o.supply U o.split D (c.length * dt) δ P V hV hδ
  exact ⟨E, S, Φ.pull, Ψ.pull, hActual, fun M F => (hIdeal.2.2 M F).trans (hU M F), hError⟩

end QG.Scalar.Laboratory
