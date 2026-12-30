import QG.Scalar.Geometry.MassVariation.MixedCompactGraph
import QG.Scalar.Integration.Calibration.RegisteredMixedCovarianceRigidity
import QG.Scalar.Integration.Calibration.CalibrationFittedExpansion

/-! Compact selected order-six graphs at the two original registered
    continuations, using the same lift as the installed calibration. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff NNReal

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite QG.Approximation Boson Witness
open Canonical Canonical.BH.Calibration QG.Geometry
open Canonical.BH.RegularFlow (Phase coordinates)
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet QG.Scalar.Geometry.PriorGaussian

open private toEnergy_real_smul from QG.Scalar.Geometry.MassVariation.MassRayScale

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

section Continuation

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- A compact selected chart on the actual order-six energy coordinates.
Its norm controls the native auxiliary increment. -/
structure SelectedCompactChart (A : Canonical.BH.Continuation g J) (a r : ℝ) (L : ℝ≥0) (n : ℕ) where
  graph : Phase → AuxiliarySlot → ScalarCompletion 6
  atZero : graph 0 = 0
  smooth : ContDiffOn ℝ n graph (ball 0 r)
  lipschitz : LipschitzOnWith L graph (ball 0 r)
  select : ∀ Y : Amp, SmoothEnergy Y → xNorm 6 (Y - A.y a) < r →
    let p := coordinates 6 Y - coordinates 6 (A.y a)
    phaseSixAuxiliary (A.a a) (p, graph p) = A.solve a Y ∧
      Energy.Stationary units Y 0 (A.solve a Y) ∧ ‖graph p‖ ≤ (L : ℝ) * xNorm 6 (Y - A.y a)

/-- The original signed packet and the installed calibration lift agree
with the chart on the whole rescaled interval. -/
def SelectedCompactChart.SignedPacket {A : Canonical.BH.Continuation g J} {a r : ℝ} {L : ℝ≥0} {n : ℕ}
    (Z : SelectedCompactChart A a r L n) (M : Branch (A.y a) (A.a a)) (v : Amp) : Prop :=
  ∀ t : ℝ, |t| < r / covarianceScale v →
    let Y := packet (A.y a) v t
    let p := (covarianceScale v * t) • coordinates 6 (toEnergy units (normalizedCovariance v))
    p = coordinates 6 Y - coordinates 6 (A.y a) ∧
      phaseSixAuxiliary (A.a a) (p, Z.graph p) = A.solve a Y ∧
      A.solve a Y = M.lift Y ∧
      Energy.Stationary units Y 0 (M.lift Y) ∧
      ‖Z.graph p‖ ≤ (L : ℝ) * xNorm 6 (Y - A.y a) ∧
      Integrable (massRayDensity (A.y a) (A.solve a) v t) ∧
      M.energy Y = ∫ x, massRayDensity (A.y a) (A.solve a) v t x

theorem SelectedCompactChart.signedPacket {A : Canonical.BH.Continuation g J} {a r : ℝ} {L : ℝ≥0} {n : ℕ}
    (Z : SelectedCompactChart A a r L n) {M : Branch (A.y a) (A.a a)}
    (hM : M.lift = A.solve a) {v : Amp} (hv : SmoothEnergy (toEnergy units v)) :
    Z.SignedPacket M v := by
  intro t ht Y p
  let w := toEnergy units (normalizedCovariance v)
  let s := covarianceScale v * t
  have hw := normalizedCovariance_smooth hv
  have hy : SmoothEnergy (A.y a) := (A.lift a).2.1
  have hs : |s| < r := by
    dsimp only [s]
    rw [abs_mul, abs_of_pos (covarianceScale_pos v)]
    exact (lt_div_iff₀' (covarianceScale_pos v)).mp ht
  have hPacket : A.y a + s • w = Y := packet_normalizedCovariance (A.y a) v t
  have hY : SmoothEnergy Y := fun k => x_add (hy k) (x_smul t (hv k))
  have hNear : xNorm 6 (Y - A.y a) < r := by
    rw [← hPacket, add_comm (A.y a), add_sub_cancel_right, xNorm_smul s (hw 6)]
    exact ((mul_le_mul_of_nonneg_left (normalizedCovariance_xNorm hv) (abs_nonneg s)).trans_eq
      (mul_one _)).trans_lt hs
  have hCoord : p = coordinates 6 Y - coordinates 6 (A.y a) := by
    rw [← hPacket, coordinates_add (hy 6) (x_smul s (hw 6)), add_comm (coordinates 6 (A.y a)),
      add_sub_cancel_right, coordinates_smul s (hw 6)]
  obtain ⟨hSelect, hStationary, hLip⟩ := Z.select Y hY hNear
  obtain ⟨hInt, hAction⟩ := massDensity_integral hStationary
  refine ⟨hCoord, hCoord.symm ▸ hSelect, by rw [hM], by rwa [hM],
    hCoord.symm ▸ hLip, hInt, ?_⟩
  simpa only [Branch.energy, hM, massRayDensity] using hAction

end Continuation

/-- Both original continuations admit a common positive radius and
Lipschitz bound, uniformly on their specified compact sets of dates. -/
theorem continuations_selected_compact_chart {P : Bool → ScalarModel.BH.Shape} {δ J : ℝ}
    {g : ∀ i, ScalarModel.BH.Geometry (P i) δ} (A : ∀ i, Canonical.BH.Continuation (g i) J)
    (K : Bool → Set ℝ) (hK : ∀ i, IsCompact (K i)) (n : ℕ) :
    ∃ r > (0 : ℝ), ∃ L : ℝ≥0, 0 < L ∧ ∀ i a, a ∈ K i → Nonempty (SelectedCompactChart (A i) a r L n) := by
  choose r hr L hGraph using fun i => continuation_selected_mixed_compact (A i) (hK i) n
  let r₀ := min (r false) (r true)
  let L₀ := max (L false) (L true) + 1
  refine ⟨r₀, lt_min (hr false) (hr true), L₀, by dsimp [L₀]; positivity, ?_⟩
  intro i a ha
  have hRadius : r₀ ≤ r i := by
    cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hL : L i ≤ L₀ := by
    apply le_trans _ (le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ 1 from zero_le))
    cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hBall : ball (0 : Phase) r₀ ⊆ ball 0 (r i) := ball_subset_ball hRadius
  obtain ⟨Z, hZero, hSmooth, hLip, _, hSelect⟩ := hGraph i ⟨a, ha⟩
  refine ⟨⟨Z, hZero, hSmooth.mono hBall, (hLip.mono hBall).weaken hL, ?_⟩⟩
  intro Y hY hNear p
  obtain ⟨hEq, hStationary, hBound⟩ := hSelect Y hY (hNear.trans_le hRadius)
  exact ⟨hEq, hStationary, hBound.trans
    (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hL) (Real.sqrt_nonneg _))⟩

section Registered

variable {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
    {F : FactorFamily (elementaryBoundary c)}
    {p : CutPlan F.finalLaws P m} {q : CutPlan F.stopLaws P k}
    {o s : OperatingData completedHilbert} {J : ℝ} {prior : Prior} {barrier : Barrier}
    (B : Canonical.BH.System (Fields.field F.finalLaws p o) (registeredFactors F p o) J barrier)
    (h : RegisteredPair F p q o s)
    (D : ∀ i a n, Difference prior n ((B.pair.ref i).evolution.tangent a prior.date))
    (v : Bool → ℝ → ℕ → Amp)
    (hScale : ∀ i a n, scaleGen (toAmp units ((B.pair.ref i).evolution.y a)) (v i a n))
    (hSmooth : ∀ i a n, SmoothEnergy (toEnergy units (v i a n)))

private abbrev registeredSelectedBranches (i : Bool) (a : ℝ) (_ : ℕ) :
    Branch ((B.pair.ref i).evolution.y a) ((B.pair.ref i).evolution.a a) :=
  selectedMixedCalibrationBranch mixedScalarRigidity (B.pair.ref i).evolution a

local notation "M₀" => registeredSelectedBranches B
local notation "T₀" => RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen B h D M₀ v hScale hSmooth
local notation "s₀" => RegisteredPair.pairedGaussianRecentering B h D M₀ v hScale hSmooth

/-- The installed chart and selected calibration coincide on the full
signed interval of every covariance direction and of the original native
velocity, including the velocity multiplied by the registered multiplier. -/
theorem RegisteredPair.pairedCompactCalibration
    (K : Bool → Set ℝ) (hK : ∀ i, IsCompact (K i)) (n : ℕ) :
    ∃ r > (0 : ℝ), ∃ L : ℝ≥0, 0 < L ∧ ∀ i a, a ∈ K i →
      let A := (B.pair.ref i).evolution
      ∃ Z : SelectedCompactChart A a r L n, ∀ j,
        let T := T₀ i a j
        let H := selectedCovarianceDensityHessian (D i a j) (A.y a) (A.solve a)
        T.diff = D i a j ∧ T.velocity = v i a j ∧ T.mass.lift = A.solve a ∧
        (∀ l : Fin T.diff.size, Z.SignedPacket T.mass (T.diff.dir l)) ∧
        Z.SignedPacket T.mass T.velocity ∧
        Z.SignedPacket T.mass (multiplier T.diff T.mass • T.velocity) ∧
        T.diff.contract T.mass.hessian = H ∧ multiplier T.diff T.mass = -H / 2 ∧
        ∀ R > (0 : ℝ),
          let f := R • dilate (length c R) (toAmp units (A.y a))
          let b := s₀ i a j R
          calibrationCovarianceRemainder T (lateShear c) completedSectors whiteBasis R b =
            R * (staticCalibrationMean (lateShear c) completedSectors whiteBasis
                  (calibrationUnloaded T R b) f (dilate (length c R) b) -
                staticCalibrationGround (x := finalCut F p o) (lateShear c)
                  completedSectors whiteBasis f) - c.mass * (H / 2) := by
  obtain ⟨r, hr, L, hL, hChart⟩ := continuations_selected_compact_chart
    (fun i => (B.pair.ref i).evolution) K hK n
  obtain ⟨_, _, _, _, _, _, _, hCov⟩ :=
    RegisteredPair.pairedGaussian_covarianceCoefficient_of_scalar_rigidity B h D v hScale hSmooth
      mixedScalarRigidity K hK
  refine ⟨r, hr, L, hL, ?_⟩
  intro i a ha A
  obtain ⟨Z⟩ := hChart i a ha
  refine ⟨Z, ?_⟩
  intro j T H
  obtain ⟨hDiff, hMass, hVelocity, _⟩ :=
    RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen_spec B h D M₀ v hScale hSmooth i a j
  have hLift : T.mass.lift = A.solve a := by
    change (T₀ i a j).mass.lift = _
    rw [hMass]
    exact selectedMixedCalibrationBranch_lift mixedScalarRigidity A a
  have hV : SmoothEnergy (toEnergy units T.velocity) := by
    change SmoothEnergy (toEnergy units (T₀ i a j).velocity)
    rw [hVelocity]
    exact hSmooth i a j
  have hScaled : SmoothEnergy (toEnergy units (multiplier T.diff T.mass • T.velocity)) := by
    rw [toEnergy_real_smul]
    exact fun k => x_smul _ (hV k)
  obtain ⟨_, hHess, hMult, hRem⟩ := (hCov i).2 a ha j
  exact ⟨hDiff, hVelocity, hLift, fun l => Z.signedPacket hLift (T.diff.regular l).2,
    Z.signedPacket hLift hV, Z.signedPacket hLift hScaled, hHess, hMult, hRem⟩

/-- On the installed controls, retain the physical signed trace
    comparison and uniform classical slope as separate inputs to the
    receiver energy limit. -/
theorem RegisteredPair.receiverEnergy_of_selectedCompactCalibration
    (hBlank : ∀ i a n, normAmp ((B.pair.ref i).evolution.y a) = 0 → ∀ l, (D i a n).weight l = 0)
    (hSlope : ∀ n i (K : Set ℝ), IsCompact K → ∀ ε > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ a ∈ K, normAmp ((B.pair.ref i).evolution.y a) ≠ 0 →
        let y := (B.pair.ref i).evolution.y a
        let M := M₀ i a n
        let μ := multiplier (D i a n) M
        |R ^ 2 * (M.energy (packet y (μ • v i a n) (R⁻¹ ^ 2)) - M.energy y) - μ * M.energy y| ≤ ε)
    (hTrace : ∀ n i (K : Set ℝ), IsCompact K → ∀ ε > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ a ∈ K, normAmp ((B.pair.ref i).evolution.y a) ≠ 0 →
        let T := T₀ i a n
        let b := s₀ i a n R
        |calibrationCovarianceRemainder T (lateShear c) completedSectors whiteBasis R b +
          calibrationRelativeDilationError T (lateShear c) completedSectors whiteBasis R b| ≤ ε) :
    ∀ n i (K : Set ℝ), IsCompact K → ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ a ∈ K,
      |energyError (T₀ i a n) R| ≤ ε := by
  apply RegisteredPair.receiverEnergy_of_fittedExpansionAndSlope B h D M₀ v hScale hSmooth
    hBlank _ hSlope hTrace
  intro i a n _
  simpa only [Branch.energy, (M₀ i a n).base,
    Canonical.BH.represents.energy ((B.pair.ref i).evolution.lift a)] using (zero_lt_one : (0 : ℝ) < 1)

end Registered

end QG.Scalar.Integration
