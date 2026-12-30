import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalTransportLimit
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalShiftedWindow

/-! The finite-design reference and center at the original rounded visit. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (Opening)
open scoped Classical NNReal Topology

namespace QG.Scalar.Microscopic.PhysicalCutCenter

open QG.Scalar.Evaporation AutonomousMomentTransport AutonomousScoreLimit AutonomousScoreTransport
open AutonomousScoreVariance TerminalWalkCalibration TerminalWalkScore
open MainMassReference MainMassFlight PhysicalThird PhysicalScoreCovariance
open PhysicalVarianceQuadrature PhysicalProjectedTransport PhysicalShiftedWindow

variable {F : Barrier} {c : Constants} {x : Realized c} {f : Factors x} {v : Field x}
  {J : ℝ} {B : QG.Canonical.BH.System v f J F} {s : IdleLaw.Setting}

local notation "stepAt" => QG.Canonical.BH.IdleLaw.stepAt
local notation "date" => QG.Canonical.BH.IdleLaw.date

/-- Time units in which one physical contact has duration `L / M²`. -/
def visitTimeScale (P : Opening B s) : ℝ := (1 + P.d.ε) * s.2.1 ^ 3

private theorem period_div_timeScale (P : Opening B s) (hM : 0 < s.2.1) :
    period P.d / visitTimeScale P = physicalStep s := by
  have hε : 0 < P.d.ε := P.d.allowed.2.2.2.2.2.1.1
  have he : 0 < 1 + P.d.ε := by positivity
  unfold period visitTimeScale physicalStep
  field_simp [hM.ne', he.ne']

/-- The finite-design center for a particular completed visit, in local
fluctuation units. This number is the offset of a Gaussian comparison. -/
def visitCenter (P : Opening B s) {lo : ℝ}
    (flight : RateBand (mainMassRate P.d F) lo (IdleLaw.mass s P.initial / s.2.1)) (n : ℕ) : ℝ :=
  s.2.1 * (flightEntropy flight ((n : ℝ) * physicalStep s) -
    P.d.rate * (physicalSample flight n) ^ 2)

/-- Fill in the comparison fields at the registered visit. The original
opening, visit count, and supplied centering offset are retained. -/
def visitCut (P : Opening B s) (R u y center : ℝ)
    (domain : StationaryDomain P.d) (hinit : P.initial ∈ stationaryUsed P.d)
    (hM : 0 < s.2.1) (hL : 0 < length₂ s) {lo : ℝ} (hlo : 0 < lo)
    (flight : RateBand (mainMassRate P.d F) lo (IdleLaw.mass s P.initial / s.2.1)) : Cut F where
  setting := s
  mesh := P.d
  gates := P.gates
  domain := domain
  steps := stepAt P R u y
  initial := P.initial
  initial_mem := hinit
  radius := s.2.1
  radius_pos := hM
  contactLength := length₂ s
  contactLength_nonneg := hL.le
  startDate := date P u 0 / visitTimeScale P
  center := center
  reference j i := if i = 0 then physicalSample flight j
    else flightEntropy flight ((j : ℝ) * physicalStep s)
  derivative j := physicalDriftDerivative P.d F (physicalSample flight j)
  drift := physicalDrift P.d F
  flow t := flight.position (t - date P u 0 / visitTimeScale P)
  covariance := mainCovariance P.d F
  covariance_nonneg j _ r := by
    rw [ite_eq_left rfl]
    exact mainCovariance_nonneg P.d F hM hL (hlo.trans_le (flight.position_mem _).1) r

section Visit

variable (P : Opening B s) (R u y center : ℝ)
  (domain : StationaryDomain P.d) (hinit : P.initial ∈ stationaryUsed P.d)
  (hM : 0 < s.2.1) (hL : 0 < length₂ s) {lo : ℝ} (hlo : 0 < lo)
  (flight : RateBand (mainMassRate P.d F) lo (IdleLaw.mass s P.initial / s.2.1))

local notation "W₀" => visitCut P R u y center domain hinit hM hL hlo flight

theorem visitCut_date (j : ℕ) :
    cutDate W₀ j = date P u j / visitTimeScale P := by
  change date P u 0 / visitTimeScale P + (j : ℝ) * physicalStep s = _
  rw [← period_div_timeScale P hM, ← mul_div_assoc, ← add_div]
  congr 1
  unfold QG.Canonical.BH.IdleLaw.date
  push_cast
  ring

/-- The discrete backward row supplied to the actual innovations. -/
theorem visitCut_row (j : ℕ) (i : Fin 2) :
    (W₀).row j i =
      let row := backwardRow (physicalStep s)
        (fun k => physicalDriftDerivative P.d F (physicalSample flight k))
        (terminalScoreRow P.d (physicalSample flight (stepAt P R u y))) (stepAt P R u y) (j + 1)
      if i = 0 then row i else row i / s.2.1 := rfl

theorem visitCut_installed
    (ht : (stepAt P R u y : ℝ) * physicalStep s ≤ flight.duration) :
    InstalledMassFlow W₀ ∧ InstalledEntropyReference W₀ ∧ InstalledDerivative W₀ := by
  exact ⟨⟨lo, flight, ht, fun _ _ => rfl⟩,
    ⟨lo, flight, ht, fun _ _ => rfl⟩, fun _ _ _ => rfl⟩

/-- Both centers are in the original local fluctuation units. -/
theorem visitCut_centerError :
    cutoffCenterError W₀ = |visitCenter P flight (stepAt P R u y) - center| := by
  unfold cutoffCenterError visitCenter
  change |(s.2.1 ^ 2 * flightEntropy flight ((stepAt P R u y : ℝ) * physicalStep s) -
      s.2.1 ^ 2 * P.d.rate * (physicalSample flight (stepAt P R u y)) ^ 2) / s.2.1 - center| = _
  congr 1
  field_simp [hM.ne']

/-- Reinsert exactly the chosen centering offset and the old surprisal,
then return to the original observation radius. -/
theorem visitCut_observedScore (oldSurprisal : ℝ) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (w : WordPath (stepAt P R u y)) :
    centeredScore P.gates (stepAt P R u y) P.initial R₀ 0 w + oldSurprisal / R₀ =
      s.2.1 / R₀ *
        (centeredScore (W₀).gates (W₀).steps (W₀).initial (W₀).radius (W₀).center w + (W₀).center +
          oldSurprisal / s.2.1) := by
  unfold centeredScore
  dsimp only [visitCut]
  field_simp [hR₀.ne', hM.ne']
  ring

end Visit

end QG.Scalar.Microscopic.PhysicalCutCenter
