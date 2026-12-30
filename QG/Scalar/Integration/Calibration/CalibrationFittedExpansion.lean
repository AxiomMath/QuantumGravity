import QG.Scalar.Integration.Calibration.RegisteredCalibrationEnergy
import QG.Scalar.Integration.Calibration.UniformCalibrationPacket

/-! Separate the uniform classical packet slope from the fitted spectral error. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness QG.Approximation
open Canonical.BH.Calibration QG.Scalar.Geometry.PriorGaussian
open private calibrationReferenceLabel calibrationMoveLabel
  from QG.Scalar.Integration.Calibration.RegisteredCalibrationEnergy

section Static

variable {c : Constants} {x : Realized c} {w : Field x} {J : ℝ} {prior : Prior}
  {S : ScalarModel.BH.Shape} {δ : ℝ} {g : ScalarModel.BH.Geometry S δ} {A : Canonical.BH.Continuation g J}
  {a : ℝ} {n : ℕ} (T : Control prior w A a n)

/-- Error in the signed fitted increment on a single unloaded density,
relative to the finite classical increment of the calibrated packet. -/
def calibrationRelativeDilationError (E : Shear c) (sectors : Sectors x.H)
    (basis : WhiteBasis) (R : ℝ) (s₀ : Amp) : ℝ :=
  let f := calibrationReferenceLabel (c := c) R (A.y a)
  let b := calibrationMoveLabel T R
  let d := dilate (length c R) s₀
  let ρ := calibrationUnloaded T R s₀
  R * (staticCalibrationMean E sectors basis ρ (f + b) d -
    staticCalibrationMean E sectors basis ρ f d) -
    c.mass * (R ^ 2 * (T.mass.energy
      (packet (A.y a) (multiplier T.diff T.mass • T.velocity) ((R⁻¹)^2)) -
        T.mass.energy (A.y a)))

theorem calibrationDilationRemainder_eq_fitted
    (E : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis) (R : ℝ) (s₀ : Amp) :
    calibrationDilationRemainder T E sectors basis R s₀ =
      calibrationRelativeDilationError T E sectors basis R s₀ + c.mass *
        (R ^ 2 * (T.mass.energy
          (packet (A.y a) (multiplier T.diff T.mass • T.velocity) ((R⁻¹)^2)) -
            T.mass.energy (A.y a)) - multiplier T.diff T.mass * T.mass.energy (A.y a)) := by
  unfold calibrationDilationRemainder calibrationRelativeDilationError
  dsimp only
  ring

end Static

variable {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
  {F : FactorFamily (elementaryBoundary c)}
  {p : CutPlan F.finalLaws P m} {q : CutPlan F.stopLaws P k}
  {o s : OperatingData completedHilbert} {J : ℝ} {prior : Prior}
  {barrier : Barrier}
  (B : Canonical.BH.System (Fields.field F.finalLaws p o) (registeredFactors F p o) J barrier)
  (h : RegisteredPair F p q o s)
  (D : ∀ i a n, Difference prior n ((B.pair.ref i).evolution.tangent a prior.date))
  (M : ∀ i a, ℕ → Branch ((B.pair.ref i).evolution.y a) ((B.pair.ref i).evolution.a a))
  (v : Bool → ℝ → ℕ → Amp)
  (hScale : ∀ i a n, scaleGen (toAmp units ((B.pair.ref i).evolution.y a)) (v i a n))
  (hSmooth : ∀ i a n, SmoothEnergy (toEnergy units (v i a n)))

local notation "U₀" => RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen B h D M v hScale hSmooth
local notation "s₁" => RegisteredPair.pairedGaussianRecentering B h D M v hScale hSmooth

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The original receiver energy test follows from the signed fitted
covariance and dilation errors, and a uniform classical
packet slope at each fixed stage on each compact set of dates. -/
theorem RegisteredPair.receiverEnergy_of_fittedExpansionAndSlope
    (hBlank : ∀ i a n, normAmp ((B.pair.ref i).evolution.y a) = 0 → ∀ l, (D i a n).weight l = 0)
    (hNonzero : ∀ i a n, normAmp ((B.pair.ref i).evolution.y a) ≠ 0 →
      0 < (M i a n).energy ((B.pair.ref i).evolution.y a))
    (hSlope : ∀ n i (K : Set ℝ), IsCompact K → ∀ ε > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ a ∈ K, normAmp ((B.pair.ref i).evolution.y a) ≠ 0 →
        |R ^ 2 * ((M i a n).energy (packet ((B.pair.ref i).evolution.y a)
          (multiplier (D i a n) (M i a n) • v i a n) (R⁻¹ ^ 2)) -
            (M i a n).energy ((B.pair.ref i).evolution.y a)) -
          multiplier (D i a n) (M i a n) * (M i a n).energy ((B.pair.ref i).evolution.y a)| ≤ ε)
    (hSpectral : ∀ n i (K : Set ℝ), IsCompact K → ∀ ε > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ a ∈ K, normAmp ((B.pair.ref i).evolution.y a) ≠ 0 →
        |calibrationCovarianceRemainder (U₀ i a n) (lateShear c) completedSectors whiteBasis R
          (s₁ i a n R) + calibrationRelativeDilationError (U₀ i a n) (lateShear c)
            completedSectors whiteBasis R (s₁ i a n R)| ≤ ε) :
    ∀ n i (K : Set ℝ), IsCompact K → ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ a ∈ K,
      |energyError (U₀ i a n) R| ≤ ε := by
  apply RegisteredPair.receiverEnergy_of_staticRemainders B h D M v hScale hSmooth hBlank hNonzero
  dsimp only
  intro n i K hK ε hε
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  filter_upwards [hSpectral n i K hK (ε / 2) (by positivity),
    hSlope n i K hK (ε / (2 * c.mass)) (by positivity)] with R hFit hClassical
  intro a ha hNB
  let T := U₀ i a n
  let shift := s₁ i a n R
  have hSpec := RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen_spec B h D M v hScale hSmooth i a n
  have hD : T.diff = D i a n := hSpec.1
  have hM : T.mass = M i a n := hSpec.2.1
  have hV : T.velocity = v i a n := hSpec.2.2.1
  change |calibrationCovarianceRemainder T (lateShear c) completedSectors whiteBasis R shift +
    calibrationDilationRemainder T (lateShear c) completedSectors whiteBasis R shift| ≤ ε
  rw [calibrationDilationRemainder_eq_fitted, ← add_assoc]
  have hMass : |c.mass * (R ^ 2 * (T.mass.energy
      (packet ((B.pair.ref i).evolution.y a) (multiplier T.diff T.mass • T.velocity) ((R⁻¹)^2)) -
        T.mass.energy ((B.pair.ref i).evolution.y a)) -
        multiplier T.diff T.mass * T.mass.energy ((B.pair.ref i).evolution.y a))| ≤ ε / 2 := by
    rw [hM, hD, hV, abs_mul, abs_of_pos hm]
    calc
      _ ≤ c.mass * (ε / (2 * c.mass)) := mul_le_mul_of_nonneg_left (hClassical a ha hNB) hm.le
      _ = ε / 2 := by field_simp
  exact (abs_add_le _ _).trans ((add_le_add (hFit a ha hNB) hMass).trans (by linarith))

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The original receiver energy test follows from the signed fitted
covariance and dilation errors, and the jointly continuous classical
packet derivative at each fixed stage on each compact set of dates. -/
theorem RegisteredPair.receiverEnergy_of_fittedExpansion
    (hBlank : ∀ i a n, normAmp ((B.pair.ref i).evolution.y a) = 0 → ∀ l, (D i a n).weight l = 0)
    (hNonzero : ∀ i a n, normAmp ((B.pair.ref i).evolution.y a) ≠ 0 →
      0 < (M i a n).energy ((B.pair.ref i).evolution.y a))
    (hDerivative : ∀ n i (K : Set ℝ), IsCompact K →
      ∃ η > (0 : ℝ), ∃ rate : ℝ × ℝ → ℝ,
        ContinuousOn rate (K ×ˢ Icc 0 η) ∧
        (∀ a ∈ K, ∀ t ∈ Icc 0 η, HasDerivAt
          ((M i a n).energy ∘ packet ((B.pair.ref i).evolution.y a)
            (multiplier (D i a n) (M i a n) • v i a n)) (rate (a, t)) t) ∧
        (∀ a ∈ K, rate (a, 0) =
          multiplier (D i a n) (M i a n) * (M i a n).energy ((B.pair.ref i).evolution.y a)))
    (hSpectral : ∀ n i (K : Set ℝ), IsCompact K → ∀ ε > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ a ∈ K, normAmp ((B.pair.ref i).evolution.y a) ≠ 0 →
        |calibrationCovarianceRemainder (U₀ i a n) (lateShear c) completedSectors whiteBasis R
          (s₁ i a n R) + calibrationRelativeDilationError (U₀ i a n) (lateShear c)
            completedSectors whiteBasis R (s₁ i a n R)| ≤ ε) :
    ∀ n i (K : Set ℝ), IsCompact K → ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ a ∈ K,
      |energyError (U₀ i a n) R| ≤ ε := by
  apply RegisteredPair.receiverEnergy_of_fittedExpansionAndSlope B h D M v hScale hSmooth
    hBlank hNonzero _ hSpectral
  intro n i K hK ε hε
  obtain ⟨η, hη, rate, hRate, hDer, hZero⟩ := hDerivative n i K hK
  filter_upwards [calibration_packet_classical_uniform hK (fun a => M i a n)
    (fun a => v i a n) (fun a => multiplier (D i a n) (M i a n)) hη rate hDer hRate hZero ε hε]
    with R hClassical
  exact fun a ha _ => hClassical a ha

end QG.Scalar.Integration
