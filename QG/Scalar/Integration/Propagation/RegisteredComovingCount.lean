import QG.Scalar.Integration.Calibration.CalibrationComovingCount
import QG.Scalar.Integration.Calibration.RegisteredCalibrationTail
import QG.Scalar.Integration.Propagation.RegisteredComovingCalibration

/-! The selected receiver's full comoving test from its low-count comparison. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness QG.Approximation
open Canonical.BH.Calibration QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

variable {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
  {F : FactorFamily (elementaryBoundary c)}
  {p : CutPlan F.finalLaws P m} {q : CutPlan F.stopLaws P k}
  {o s : OperatingData completedHilbert} {J : ℝ} {prior : Prior} {barrier : Barrier}
  (B : Canonical.BH.System (Fields.field F.finalLaws p o) (registeredFactors F p o) J barrier)
  (h : RegisteredPair F p q o s)
  (D : ∀ i a n, Difference prior n ((B.pair.ref i).evolution.tangent a prior.date))
  (M : ∀ i a, ℕ → Branch ((B.pair.ref i).evolution.y a) ((B.pair.ref i).evolution.a a))
  (v : Bool → ℝ → ℕ → Amp)
  (hScale : ∀ i a n, scaleGen (toAmp units ((B.pair.ref i).evolution.y a)) (v i a n))
  (hSmooth : ∀ i a n, SmoothEnergy (toEnergy units (v i a n)))

local notation "x₀" => finalCut F p o
local notation "T₀" => RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen B h D M v hScale hSmooth
local notation "s₀" => RegisteredPair.pairedGaussianRecentering B h D M v hScale hSmooth

set_option maxHeartbeats 1000000 in
/-- At one fixed prior stage and on each compact set of original dates,
any positive-power occupation cutoff suffices. The finite-carrier
columns can be used through equality of normal-state readings. -/
theorem RegisteredPair.comovingFit_of_count
    (n : ℕ) (i : Bool) (K : Set ℝ) (hK : IsCompact K)
    (N : ℝ → ℝ) (q₀ e : ℕ) (C : ℝ)
    (hCut : ∀ᶠ R in atTop, 0 < N R ∧ R ≤ (N R) ^ q₀)
    (hLow : ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ a ∈ K,
      normAmp ((B.pair.ref i).evolution.y a) ≠ 0 →
      ∃ (ρ : State (x₀).H) (z zLow : lp (fun _ : ℕ => (x₀).H.E) 2),
        SameState (calibrationUnloaded (T₀ i a n) R (s₀ i a n R)) ρ ∧
        calibrationMovedEnergyGraph (T₀ i a n) (lateShear c) completedSectors whiteBasis
          R (s₀ i a n R) ρ.vec z ∧
        calibrationMovedEnergyGraph (T₀ i a n) (lateShear c) completedSectors whiteBasis
          R (s₀ i a n R) (fun j => (x₀).F.number.P (Iio (N R)) (ρ.vec j)) zLow ∧
        ‖z‖ + ‖zLow‖ ≤ C * R ^ e ∧
        |calibrationComovingCountError (T₀ i a n) (lateShear c) completedSectors whiteBasis
          R ρ (N R) zLow| ≤ ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ a ∈ K,
      normAmp ((B.pair.ref i).evolution.y a) ≠ 0 →
        |calibrationComovingFittedError (T₀ i a n) (lateShear c) completedSectors whiteBasis
          R (s₀ i a n R)| ≤ ε := by
  obtain ⟨A, hA, hTail⟩ := RegisteredPair.pairedGaussianRecentering_numberTail_uniform
    B h D M v hScale hSmooth (fun _ => K) (fun _ => hK) n (2 * (q₀ * (e + 2)))
  intro ε hε
  let H := c.length * (√A * C)
  have hε₂ : 0 < ε / 2 := half_pos hε
  filter_upwards [hCut, hLow (ε / 2) hε₂,
    eventually_ge_atTop (max 1 (H / (ε / 2)))] with R hN hData hLarge
  intro a ha hn
  have hR := (le_max_left _ _).trans hLarge
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨ρ, z, zLow, hSame, hGraph, hGraphLow, hNorm, hFit⟩ := hData a ha hn
  have hOccupation := hTail i a ha R hR₀ (N R) hN.1
  rw [sameLaw (x₀).F.number hSame] at hOccupation
  have herr := calibrationComovingFittedError_countPolynomial (T₀ i a n) (lateShear c)
    completedSectors whiteBasis hR (s₀ i a n R) ρ hSame hN.1 hA q₀ e hN.2 z zLow hNorm
    hOccupation hGraph hGraphLow
  have hSmall : H / R ≤ ε / 2 := by
    apply (div_le_iff₀ hR₀).2
    rw [mul_comm]
    exact (div_le_iff₀ hε₂).1 ((le_max_right _ _).trans hLarge)
  let f := calibrationComovingFittedError (T₀ i a n) (lateShear c) completedSectors whiteBasis
    R (s₀ i a n R)
  let g := calibrationComovingCountError (T₀ i a n) (lateShear c) completedSectors whiteBasis
    R ρ (N R) zLow
  change |f| ≤ ε
  calc
    _ = |(f - g) + g| := by rw [sub_add_cancel]
    _ ≤ |f - g| + |g| := abs_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (herr.trans hSmall) hFit
    _ = ε := by ring

set_option maxHeartbeats 1800000 in
/-- The actual receiver energy test needs the low-count fitted
comparison and the local stationary ray data on the same Gaussian
controls. The cutoff and graph degree can depend on the fixed stage and
compact set of dates. -/
theorem RegisteredPair.receiverEnergy_of_stationaryComovingCount
    (E : Bool → StationaryEnergy units)
    (hLow : ∀ n i (K : Set ℝ), IsCompact K →
      ∃ (N : ℝ → ℝ) (q₀ e : ℕ) (C : ℝ),
        (∀ᶠ R in atTop, 0 < N R ∧ R ≤ (N R) ^ q₀) ∧
        ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ a ∈ K,
          normAmp ((B.pair.ref i).evolution.y a) ≠ 0 →
          ∃ (ρ : State (x₀).H) (z zLow : lp (fun _ : ℕ => (x₀).H.E) 2),
            SameState (calibrationUnloaded (T₀ i a n) R (s₀ i a n R)) ρ ∧
            calibrationMovedEnergyGraph (T₀ i a n) (lateShear c) completedSectors whiteBasis
              R (s₀ i a n R) ρ.vec z ∧
            calibrationMovedEnergyGraph (T₀ i a n) (lateShear c) completedSectors whiteBasis
              R (s₀ i a n R) (fun j => (x₀).F.number.P (Iio (N R)) (ρ.vec j)) zLow ∧
            ‖z‖ + ‖zLow‖ ≤ C * R ^ e ∧
            |calibrationComovingCountError (T₀ i a n) (lateShear c) completedSectors whiteBasis
              R ρ (N R) zLow| ≤ ε) :
    ∃ δ > (0 : ℝ),
      (∀ i a n, normAmp ((B.pair.ref i).evolution.y a) = 0 → ∀ j, (D i a n).weight j = 0) →
      (∀ i a n, normAmp ((B.pair.ref i).evolution.y a) ≠ 0 →
        0 < (M i a n).energy ((B.pair.ref i).evolution.y a)) →
      (∀ n i (K : Set ℝ), IsCompact K → ∃ C V ρ : ℝ, 0 < ρ ∧ ∀ a ∈ K,
        normAmp ((B.pair.ref i).evolution.y a) ≠ 0 →
          xNorm 6 ((B.pair.ref i).evolution.y a) ≤ δ ∧
          (∀ t ∈ Ioo (-ρ) ρ,
            let u := packet ((B.pair.ref i).evolution.y a)
              (multiplier (D i a n) (M i a n) • v i a n) t
            (M i a n).lift u = (E i).lift u) ∧
          |multiplier (D i a n) (M i a n)| ≤ C ∧
          xNorm 6 (toEnergy units (v i a n)) ≤ V ∧
          HasDerivAt ((M i a n).energy ∘ packet ((B.pair.ref i).evolution.y a) (v i a n))
            ((M i a n).energy ((B.pair.ref i).evolution.y a)) 0) →
      ∀ n i (K : Set ℝ), IsCompact K → ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ a ∈ K,
        |energyError (T₀ i a n) R| ≤ ε := by
  obtain ⟨δ, hδ, hEnergy⟩ := RegisteredPair.receiverEnergy_of_stationaryComovingLocalLift
    B h D M v hScale hSmooth E
  refine ⟨δ, hδ, fun hBlank hNonzero hRays => hEnergy hBlank hNonzero hRays ?_⟩
  intro n i K hK
  obtain ⟨N, q₀, e, C, hCut, hSmall⟩ := hLow n i K hK
  exact RegisteredPair.comovingFit_of_count B h D M v hScale hSmooth n i K hK N q₀ e C hCut hSmall

end QG.Scalar.Integration
