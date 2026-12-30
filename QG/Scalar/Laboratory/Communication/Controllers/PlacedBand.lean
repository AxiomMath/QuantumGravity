import QG.Scalar.Laboratory.Communication.Controllers.ControllerRequest

/-! The common placement of the exact controller request on the original
labels, shared by the entrance and flight comparisons. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition Canonical.InstalledSupply
open ScalarModel.Lab (Program Labels projection)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w₀ w : Field x} {k m r j : ℕ}
  {E₀ : Equipment w₀ 1 (linkCount k)} {install₀ : Program → State x.H}
  {F₀ : Canonical.Spares.Frame E₀.D m} {ε M ρ κ δ R η : ℝ}
  {P : UnitTable E₀ install₀ F₀ ε M ρ κ δ}
  (K : UnitController E₀ install₀ F₀ P R η r)
  (E : Equipment w (physicalS j) (linkCount k)) (b : Budget k)
  (labels : Labels x j) (hj : 2 ≤ j)
  (hc : ‖carry (E₀.B.scaling (physicalS j)) K.d‖ ≤ physicalS j)
  (e : ℕ ≃ Occupations (StageIndex (linkCount k)) m r)
  (cut : Op x.H) (support : projection labels cut)
  {f : Factors x} (hA : Assigned x f)
  (fixed : ∀ v, QG.Scalar.Integration.registeredLateProduct f (cut v) = cut v)
  (fit : (K.request E b labels hj hc e).PriorFit c x.F.energy (QG.Scalar.Integration.registeredPrincipalProduct f) cut)

/-- Register the placed controller with the bank, drive, request, and
projection used by the two comparisons. -/
def UnitController.placedBand : Canonical.Timing.StockBand E.modes j (tolerance k) :=
  installedBand b E.D (ScaledBank.bank E₀.B (PresetScale.unit_fock E₀) E.hS K.bank)
    (K.scaledClockPlane E) (carry (E₀.B.scaling (physicalS j)) K.d)
    (ScaledBank.conjugateRows_bank E₀.B (PresetScale.unit_fock E₀) E.hS K.bank K.conjugate)
    labels QG.Scalar.Laboratory.LabTriangle.triangle (K.request E b labels hj hc e)
    (interaction_shifted labels hj (carry (E₀.B.scaling (physicalS j)) K.d))
    cut support hA fixed fit

/-- Coverage of the placed request is exactly the coverage premise of
the signed-flight rule on this stock band and these preset columns. -/
theorem UnitController.placedBand_covers
    (hCover : (K.request E b labels hj hc e).Covers cut) :
    let U := K.placedBand E b labels hj hc e cut support hA fixed fit
    (E.request U.labels hj U.E U.d U.symmetry.1 hc (K.scaledPulse e j)).Covers U.P := hCover

end QG.Scalar.Measurements.Laboratory
