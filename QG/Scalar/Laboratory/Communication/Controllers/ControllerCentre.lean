import QG.Scalar.Laboratory.Communication.Controllers.ControllerScale
import QG.Scalar.Laboratory.Communication.Offers.ScaledCentre
import QG.Scalar.Laboratory.Communication.Offers.ScaledList

/-! The physical centre estimates use the same carried pulse, shifted
reset, and circle, with the actual ordinary rows of the scaled equipment. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition Canonical.InstalledSupply Canonical.Timing
open ScalarModel.Lab (Program pilotShift)
open AlignedReset

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w₀ w : Field x} {n m j : ℕ}
  {E₀ : Equipment w₀ 1 n} {install : Program → State x.H}
  {F : Canonical.Spares.Frame E₀.D m} {ε M ρ κ δ R η : ℝ}
  {P : UnitTable E₀ install F ε M ρ κ δ}

def UnitTable.scaledTrajectory (P : UnitTable E₀ install F ε M ρ κ δ)
    (E : Equipment w (physicalS j) n) (s : Preset) : Trajectory (P.scaledCircle E s) :=
  let hAxes := StageScaling.axes_dilate E.hS E₀.axes E.axes
  ScaledTrajectory.trajectory E₀.a E₀.B E₀.b E₀.hx E.hS hAxes.1 hAxes.2 (P s).trajectory

/-- Both physical centre estimates hold for the selected controller at
its unchanged tolerance, using the ordinary rows of the actual equipment. -/
theorem UnitController.scaledPulse_centre (E : Equipment w (physicalS j) n)
    (hD : E.D = ScaledSpares.stageOrdinary E₀ E) (U : StockBand E.modes j ε)
    (K : UnitController E₀ install F P R η U.r)
    (hModes : U.modes = ScaledBank.bank E₀.B (PresetScale.unit_fock E₀) E.hS K.bank)
    (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle) (hDrive : U.d = carry (E₀.B.scaling (physicalS j)) K.d)
    (e : ℕ ≃ Occupations (StageIndex n) m U.r) (s : Preset) :
    PhysicalCentreEstimates U (P.scaledTrajectory E s) s (K.scaledPulse e j s)
      (fun i => pilotShift E.modes (PresetTable.means E₀ install s)
        ((ordinaryReset (ScaledSpares.stageSpares E₀ E F) e).vec i)) E.ordinaryRows η := by
  let hAxes := StageScaling.axes_dilate E.hS E₀.axes E.axes
  have hVec (i : ℕ) :
      pilotShift E.modes (PresetTable.means E₀ install s)
          ((ordinaryReset (ScaledSpares.stageSpares E₀ E F) e).vec i) =
        E₀.B.scaling (physicalS j)
          (pilotShift E₀.modes (PresetTable.means E₀ install s) ((ordinaryReset F e).vec i)) := by
    rw [ordinaryReset_stageSpares_vec]
    exact ScaledReset.pilotShift_scaling E₀.B (PresetScale.unit_fock E₀) E.hS hAxes.2 _ _
  rw [← ScaledList.ordinaryRows_scale E₀ E hD]
  exact circleCentreEstimates_scaling E₀.a E₀.B E₀.b E₀.hx hAxes.1 hAxes.2
    (PresetScale.unit_fock E₀) U hB (P s).trajectory K.bank s K.conjugate.1 hDrive
    (K.pulse e s) (K.scaledPulse e j s) (K.scaledPulse_vec e j s) _ _ hVec _
    (K.centre e s) hModes

end QG.Scalar.Measurements.Laboratory
