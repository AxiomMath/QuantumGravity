import QG.Scalar.Integration.Calibration.CalibrationComovingCharge
import QG.Scalar.Integration.Calibration.StationaryControlSlope

/-! Use the stationary reduced energy and the signed comoving fit on the
already selected Gaussian controls. -/

noncomputable section

open Filter Set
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

local notation "U₀" => RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen B h D M v hScale hSmooth
local notation "s₀" => RegisteredPair.pairedGaussianRecentering B h D M v hScale hSmooth

set_option maxHeartbeats 1700000 in
set_option backward.isDefEq.respectTransparency false in
/-- One stationary ball works for both references. At each fixed stage
the multiplier and velocity need only be bounded on the compact date set.
Branch agreement is required only on a common initial segment of the
actual scaled packet at those dates.
The spectral input is the single signed comoving comparison on the
selected moved Gaussian and fresh vacuum. -/
theorem RegisteredPair.receiverEnergy_of_stationaryComovingLocalLift (E : Bool → StationaryEnergy units) :
    ∃ δ > (0 : ℝ),
      (∀ i a n, normAmp ((B.pair.ref i).evolution.y a) = 0 → ∀ j, (D i a n).weight j = 0) →
      (∀ i a n, normAmp ((B.pair.ref i).evolution.y a) ≠ 0 →
        0 < (M i a n).energy ((B.pair.ref i).evolution.y a)) →
      (∀ n i (K : Set ℝ), IsCompact K → ∃ C V ρ : ℝ, 0 < ρ ∧ ∀ a ∈ K,
        normAmp ((B.pair.ref i).evolution.y a) ≠ 0 →
          xNorm 6 ((B.pair.ref i).evolution.y a) ≤ δ ∧
          (∀ t ∈ Ioo (-ρ) ρ,
            let u := packet ((B.pair.ref i).evolution.y a) (multiplier (D i a n) (M i a n) • v i a n) t
            (M i a n).lift u = (E i).lift u) ∧ |multiplier (D i a n) (M i a n)| ≤ C ∧
          xNorm 6 (toEnergy units (v i a n)) ≤ V ∧
          HasDerivAt ((M i a n).energy ∘ packet ((B.pair.ref i).evolution.y a) (v i a n))
            ((M i a n).energy ((B.pair.ref i).evolution.y a)) 0) →
      (∀ n i (K : Set ℝ), IsCompact K → ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ a ∈ K,
        normAmp ((B.pair.ref i).evolution.y a) ≠ 0 →
          |calibrationComovingFittedError (U₀ i a n) (lateShear c) completedSectors
            whiteBasis R (s₀ i a n R)| ≤ ε) →
      ∀ n i (K : Set ℝ), IsCompact K → ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ a ∈ K,
        |energyError (U₀ i a n) R| ≤ ε := by
  choose r hr hStationary using fun i => stationaryControlSlope_uniform_of_localLift (E i)
  refine ⟨min (r false) (r true), lt_min (hr false) (hr true), fun hBlank hNonzero hRays hFit => ?_⟩
  have hRadius (i : Bool) : min (r false) (r true) ≤ r i := by
    cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  apply RegisteredPair.receiverEnergy_of_fittedExpansionAndSlope B h D M v hScale hSmooth
    hBlank hNonzero
  · intro n i K hK ε hε
    obtain ⟨C, V, ρ, hρ, hData⟩ := hRays n i K hK
    have hSpec := RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen_spec B h D M v hScale hSmooth
    have hRays' (a : ℝ) (ha : a ∈ K) (hn : normAmp ((B.pair.ref i).evolution.y a) ≠ 0) :
        xNorm 6 ((B.pair.ref i).evolution.y a) ≤ r i ∧
        (∀ t ∈ Ioo (-ρ) ρ,
          let u := packet ((B.pair.ref i).evolution.y a)
            (multiplier (U₀ i a n).diff (U₀ i a n).mass • (U₀ i a n).velocity) t
          (U₀ i a n).mass.lift u = (E i).lift u) ∧
        Amplitude (U₀ i a n).velocity ∧ SmoothEnergy (toEnergy units (U₀ i a n).velocity) ∧
        |multiplier (U₀ i a n).diff (U₀ i a n).mass| ≤ C ∧
        xNorm 6 (toEnergy units (U₀ i a n).velocity) ≤ V ∧
        HasDerivAt ((U₀ i a n).mass.energy ∘ packet ((B.pair.ref i).evolution.y a) (U₀ i a n).velocity)
          ((U₀ i a n).mass.energy ((B.pair.ref i).evolution.y a)) 0 := by
      obtain ⟨hδ, hLift, hMult, hVel, hSlope⟩ := hData a ha hn
      obtain ⟨hd, hm, hv, _⟩ := hSpec i a n
      rw [hd, hm, hv]
      exact ⟨hδ.trans (hRadius i), hLift, (hScale i a n).1, hSmooth i a n, hMult, hVel, hSlope⟩
    filter_upwards [hStationary i (fun a => U₀ i a n) K hρ hRays' ε hε] with R hSlope
    intro a ha hn
    obtain ⟨hd, hm, hv, _⟩ := hSpec i a n
    simpa only [hd, hm, hv] using hSlope a ha hn
  · intro n i K hK ε hε
    have hNorm : 0 < c.mass / c.hbar :=
      div_pos (Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)) c.quantum
    filter_upwards [eventually_gt_atTop (0 : ℝ), hFit n i K hK (ε / (c.mass / c.hbar))
      (div_pos hε hNorm)] with R hR hBound
    intro a ha hn
    rw [calibrationSignedRemainder_eq_comoving _ _ _ _ hR, abs_mul, abs_of_pos hNorm]
    exact (mul_le_mul_of_nonneg_left (hBound a ha hn) hNorm.le).trans_eq
      (by rw [mul_comm, div_mul_cancel₀ _ hNorm.ne'])

set_option maxHeartbeats 1700000 in
set_option backward.isDefEq.respectTransparency false in
theorem RegisteredPair.receiverEnergy_of_stationaryComoving (E : Bool → StationaryEnergy units) :
    ∃ δ > (0 : ℝ),
      (∀ i a n, normAmp ((B.pair.ref i).evolution.y a) = 0 → ∀ j, (D i a n).weight j = 0) →
      (∀ i a n, normAmp ((B.pair.ref i).evolution.y a) ≠ 0 →
        0 < (M i a n).energy ((B.pair.ref i).evolution.y a)) →
      (∀ n i (K : Set ℝ), IsCompact K → ∃ C V : ℝ, ∀ a ∈ K,
        normAmp ((B.pair.ref i).evolution.y a) ≠ 0 →
          xNorm 6 ((B.pair.ref i).evolution.y a) ≤ δ ∧
          (M i a n).lift = (E i).lift ∧ |multiplier (D i a n) (M i a n)| ≤ C ∧
          xNorm 6 (toEnergy units (v i a n)) ≤ V ∧
          HasDerivAt ((M i a n).energy ∘ packet ((B.pair.ref i).evolution.y a) (v i a n))
            ((M i a n).energy ((B.pair.ref i).evolution.y a)) 0) →
      (∀ n i (K : Set ℝ), IsCompact K → ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ a ∈ K,
        normAmp ((B.pair.ref i).evolution.y a) ≠ 0 →
          |calibrationComovingFittedError (U₀ i a n) (lateShear c) completedSectors
            whiteBasis R (s₀ i a n R)| ≤ ε) →
      ∀ n i (K : Set ℝ), IsCompact K → ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ a ∈ K,
        |energyError (U₀ i a n) R| ≤ ε := by
  obtain ⟨δ, hδ, hEnergy⟩ := RegisteredPair.receiverEnergy_of_stationaryComovingLocalLift
    B h D M v hScale hSmooth E
  refine ⟨δ, hδ, fun hBlank hNonzero hRays hFit => hEnergy hBlank hNonzero ?_ hFit⟩
  intro n i K hK
  obtain ⟨C, V, hData⟩ := hRays n i K hK
  refine ⟨C, V, 1, zero_lt_one, ?_⟩
  intro a ha hn
  obtain ⟨hSize, hLift, hm, hv, hd⟩ := hData a ha hn
  exact ⟨hSize, fun _ _ => congrFun hLift _, hm, hv, hd⟩

end QG.Scalar.Integration
