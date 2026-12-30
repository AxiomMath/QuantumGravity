import QG.Scalar.Laboratory.Communication.Controllers.TrajectoryBounds
import QG.Scalar.Laboratory.Communication.Offers.PilotDeficit
import QG.Scalar.Laboratory.Communication.Offers.PilotDeficitSum
import QG.Scalar.Laboratory.Communication.Offers.ScaledCentre
import QG.Scalar.Laboratory.Communication.Controllers.Demodulation

/-! The incoming physical centre error against the uncompressed dated target. -/

noncomputable section

open Set
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory.PresetTable

open ScalarModel Canonical.Timing Canonical.InstalledSupply
open ScalarModel.Lab (Program centres pilotShift)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ} {ε : ℝ}
  {E : Equipment w (physicalS j) n} {install : Program → State x.H} {s : Preset}
  {U : StockBand E.modes j ε} {m : ℕ} {F : Canonical.Spares.Frame U.D m}
  {C : Circle U.D (physicalS j) ε (means E install s) (gates E install s) (slots E install s)}
  {G : ℝ → Unitary x.H x.H} {M R κ : ℝ}
  {I : QG.Scalar.Laboratory.InstalledDialModes F U.r} {T : Columns x.H (Clock U.r → ℕ)} {d R₀ : ℝ}

local notation "S" => physicalS j
local notation "e" => R * (3 / M) * 5 + κ

/-- The complete incoming squared centre error is uniform over all active
physical dates and charges only the aggregate pilot error and centre tolerance. -/
theorem centre_pre_datedPilot_le (h : PilotTrajectoryControl C G M R κ) (P : Trajectory C)
    (hSharp : SignedBank.SharpStock I T d R₀ U.modes) (σ τ : State x.H)
    (hVacant : ∀ i, σ.vec i ∈ range (U.D.V 0)) {V : Set (Op x.H)} {η : ℝ}
    (hCentre : PhysicalCentreEstimates U P s τ
      (fun i => pilotShift E.modes (means E install s) (σ.vec i)) V η)
    (hη : 0 < η) (hηMax : η ≤ 1 / 2) (hWeight : 1 - η ≤ C.weight U.r)
    (a : Icc (-S) (4 * S)) :
    centreColumnError (fun i => lowWait U centres (a + S) (τ.vec i))
      (fun i => uncompressedClockSum C T s a
        (x.F.D (datedPilotLabel E.modes (means E install s) (a / S)) (G (a / S) (σ.vec i)))) ≤
      ENNReal.ofReal (512 * (η + e^2)) := by
  let actual (i : ℕ) := lowWait U centres (a + S) (τ.vec i)
  let target (i : ℕ) := x.F.D (datedPilotLabel E.modes (means E install s) (a / S)) (G (a / S) (σ.vec i))
  let fibre (i : ℕ) (θ : ℝ) := P.U θ a (pilotShift E.modes (means E install s) (σ.vec i))
  let lifted (i : ℕ) := liftPacket U.modes C s a (fibre i)
  let radius (i : ℕ) := e * ‖σ.vec i‖
  have he : 0 ≤ e := by positivity [h.motion_pos, h.cutoff_pos, h.allowance_nonneg]
  have hw : 0 < C.weight U.r := by linarith
  have hDef (i : ℕ) : ‖uncompressedClockSum C T s a (target i) - lifted i‖ ^ 2 +
        4 * ‖lifted i‖ ^ 2 ≤ (2 + 2 / (C.weight U.r)^2) * ‖target i‖ ^ 2 +
          10 * (radius i)^2 / (C.weight U.r)^2 := by
    obtain ⟨hCont, hBound⟩ := pilot_pre_trajectory_bounds h P a (σ.vec i) (hVacant i)
    exact liftPacket_reflected_deficit P E.hS hSharp hw s a (target i)
      hCont (mul_nonneg he (norm_nonneg _)) hBound
  have hActualMass : (∑' i, ENNReal.ofReal (‖actual i‖ ^ 2)) = 1 := by
    simpa only [actual, QG.Scalar.Laboratory.labLowWait_norm] using state_square_sum τ
  have hTargetMass : (∑' i, ENNReal.ofReal (‖target i‖ ^ 2)) = 1 := by
    simpa only [target, LinearIsometryEquiv.norm_map] using state_square_sum σ
  have hRadius : (∑' i, ENNReal.ofReal ((radius i)^2)) ≤ ENNReal.ofReal (e^2) := by
    simp only [radius, mul_pow, ENNReal.ofReal_mul (sq_nonneg e),
      ENNReal.tsum_mul_left, state_square_sum, mul_one, le_refl]
  have hClose : (∑' i, ENNReal.ofReal (‖actual i - lifted i‖ ^ 2)) ≤ ENNReal.ofReal (4 * η^2) :=
    (hCentre.pre a a.property).trans (ENNReal.ofReal_le_ofReal (by nlinarith only [sq_nonneg η]))
  exact pilotDeficit_sum_le actual target lifted (fun i => uncompressedClockSum C T s a (target i))
    radius hη hηMax hWeight hDef hActualMass hTargetMass hRadius hClose

end QG.Scalar.Measurements.Laboratory.PresetTable
