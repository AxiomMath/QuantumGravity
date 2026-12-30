import QG.Scalar.Geometry.Radial.Mesh.SelectedScaleGenerator
import QG.Scalar.Integration.Calibration.SelectedCalibrationMass
import QG.Scalar.Integration.Calibration.RegisteredCovariancePrice
import QG.Scalar.Integration.Calibration.NativeSelectedCovarianceBudget
import QG.Scalar.Integration.Calibration.CalibrationComovingCharge

/-! The registered receiver on the original selected scale generator,
native covariance difference and signed comoving comparison. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness
open QG.Approximation hiding multiplier
open Canonical.BH.Calibration QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

open private registeredSelectedBranches from QG.Scalar.Integration.Calibration.RegisteredCompactCalibration

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
  {F : FactorFamily (elementaryBoundary c)}
  {p : CutPlan F.finalLaws P m} {q : CutPlan F.stopLaws P k}
  {o s : OperatingData completedHilbert} {J : ℝ} {barrier : Barrier}
  (B : Canonical.BH.System (Fields.field F.finalLaws p o) (registeredFactors F p o) J barrier)

local notation "M₀" => registeredSelectedBranches B

/-- The scale generator is fixed for a reference before any stage. -/
def registeredSelectedScaleDirection (i : Bool) : ℝ → Amp :=
  (continuation_selected_scaleGenerator (B.pair.ref i).evolution).choose

theorem registeredSelectedScaleDirection_spec (i : Bool) :
    (∀ a, scaleGen (toAmp units ((B.pair.ref i).evolution.y a)) (registeredSelectedScaleDirection B i a) ∧
      SmoothEnergy (toEnergy units (registeredSelectedScaleDirection B i a))) ∧
    ∀ (K : Set ℝ), IsCompact K → ∀ m : ℕ, ∃ V ≥ (0 : ℝ), ∀ a ∈ K,
      xNorm m (toEnergy units (registeredSelectedScaleDirection B i a)) ≤ V :=
  (continuation_selected_scaleGenerator (B.pair.ref i).evolution).choose_spec

local notation "v₀" => (fun (i : Bool) (a : ℝ) (_ : ℕ) => registeredSelectedScaleDirection B i a)

private theorem registeredSelectedScaleGen (i : Bool) (a : ℝ) (_ : ℕ) :
    scaleGen (toAmp units ((B.pair.ref i).evolution.y a)) (registeredSelectedScaleDirection B i a) :=
  ((registeredSelectedScaleDirection_spec B i).1 a).1

private theorem registeredSelectedScaleSmooth (i : Bool) (a : ℝ) (_ : ℕ) :
    SmoothEnergy (toEnergy units (registeredSelectedScaleDirection B i a)) :=
  ((registeredSelectedScaleDirection_spec B i).1 a).2

local notation "hScale₀" => registeredSelectedScaleGen B
local notation "hSmooth₀" => registeredSelectedScaleSmooth B

private theorem registeredSelectedBranch_lift (i : Bool) (a : ℝ) (n : ℕ) :
    (M₀ i a n).lift = (B.pair.ref i).evolution.solve a :=
  selectedMixedCalibrationBranch_lift mixedScalarRigidity (B.pair.ref i).evolution a

variable
  (reg : ∀ (i : Bool) (a : ℝ) (n : ℕ), ∀ j : Fin (Geometry.prior.count n),
    SmoothEnergy (toEnergy units (((B.pair.ref i).evolution.tangent a Geometry.prior.date).inverse (Geometry.prior.e j))) ∧
    SmoothEnergy (toEnergy units (((B.pair.ref i).evolution.tangent a Geometry.prior.date).inverse (Complex.I • Geometry.prior.e j))))

/-- The installed covariance is the literal native split at the given
prior, including the original definition's blank case. -/
def registeredNativeSelectedDifference (i : Bool) (a : ℝ) (n : ℕ) :
    Difference Geometry.prior n ((B.pair.ref i).evolution.tangent a Geometry.prior.date) :=
  nativeCalibrationDifference (B.pair.ref i).evolution Geometry.prior a n
    (fun hz => (continuation_calibration_nonblank (B.pair.ref i).evolution a hz).elim)
    (fun _ j => reg i a n j)

local notation "D₀" => registeredNativeSelectedDifference B reg

/-- The two start-of-stage inputs to the registered refinement, with the
exact unit base mass and classical first derivative. -/
theorem registeredNativeSelected_scheduleInputs :
    (∀ i a n, normAmp ((B.pair.ref i).evolution.y a) = 0 →
      (∀ j : Fin (D₀ i a n).size, (D₀ i a n).weight j = 0) ∧ v₀ i a n =ᵐ[(volume : Measure Space3)] 0) ∧
    (∀ i a n, normAmp ((B.pair.ref i).evolution.y a) ≠ 0 →
      0 < (M₀ i a n).energy ((B.pair.ref i).evolution.y a) ∧
      HasDerivAt ((M₀ i a n).energy ∘ packet ((B.pair.ref i).evolution.y a) (v₀ i a n))
        ((M₀ i a n).energy ((B.pair.ref i).evolution.y a)) (0 : ℝ)) := by
  refine ⟨fun i a _ hz => (continuation_calibration_nonblank (B.pair.ref i).evolution a hz).elim, ?_⟩
  intro i a n _
  refine ⟨by rw [continuation_calibration_mass_eq_one]; exact zero_lt_one, ?_⟩
  simpa only [one_smul, one_mul] using
    continuation_selected_massSlope_of_scaleGen (B.pair.ref i).evolution a (M₀ i a n)
      (registeredSelectedBranch_lift B i a n) (hScale₀ i a n) (hSmooth₀ i a n) 1

variable (h : RegisteredPair F p q o s)

/-- The exact registered controls shared by the covariance price and
the spectral and energy comparisons. -/
def RegisteredPair.selectedReceiverControls :
    ∀ i a n, Control Geometry.prior (Fields.field F.finalLaws p o) (B.pair.ref i).evolution a n :=
  RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen B h D₀ M₀ v₀ hScale₀ hSmooth₀

/-- The recentering of those same controls in the fitted comparison. -/
def RegisteredPair.selectedReceiverRecentering : Bool → ℝ → ℕ → ℝ → Amp :=
  RegisteredPair.pairedGaussianRecentering B h D₀ M₀ v₀ hScale₀ hSmooth₀

local notation "T₀" => RegisteredPair.selectedReceiverControls B reg h
local notation "s₀" => RegisteredPair.selectedReceiverRecentering B reg h

theorem RegisteredPair.selectedReceiverControls_spec (i : Bool) (a : ℝ) (n : ℕ) :
    (T₀ i a n).diff = D₀ i a n ∧ (T₀ i a n).mass = M₀ i a n ∧
      (T₀ i a n).velocity = registeredSelectedScaleDirection B i a ∧
      ∀ R > 0, physical (T₀ i a n) R :=
  RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen_spec B h D₀ M₀ v₀ hScale₀ hSmooth₀ i a n

/-- At one stage and reference, the finite inverse-quadrature price bounds
the multiplier and its entire loaded covariance direction on compact dates. -/
theorem RegisteredPair.selectedReceiverCovariancePrice
    (i : Bool) (n : ℕ) {K : Set ℝ} (hK : IsCompact K) {U : ℝ} (hU : 0 ≤ U)
    (hInverse : ∀ a ∈ K, ∀ j : Fin (Geometry.prior.count n),
      xNorm 6 (toEnergy units (((B.pair.ref i).evolution.tangent a Geometry.prior.date).inverse (Geometry.prior.e j))) ≤ U ∧
      xNorm 6 (toEnergy units (((B.pair.ref i).evolution.tangent a Geometry.prior.date).inverse (Complex.I • Geometry.prior.e j))) ≤ U) :
    ∃ L > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ V ≥ (0 : ℝ), ∀ a ∈ K,
      let Q := (Geometry.prior.count n : ℝ) * (1 + (2 + (Geometry.prior.count n : ℝ) * L ^ 2) * U) ^ 2
      let T := T₀ i a n
      let μ := multiplier T.diff T.mass
      |μ| ≤ C * Q / 2 ∧ covarianceScale (μ • T.velocity) ≤ 1 + (C * Q / 2) * V ∧
        xNorm 6 (toEnergy units (registeredSelectedScaleDirection B i a)) ≤ V := by
  obtain ⟨V, hV, hVel⟩ := (registeredSelectedScaleDirection_spec B i).2 K hK 6
  obtain ⟨L, hL, hCov⟩ := nativeCalibration_covarianceBudget_uniform (B.pair.ref i).evolution hK n
    (fun a _ hz => (continuation_calibration_nonblank (B.pair.ref i).evolution a hz).elim)
    (fun a _ _ => reg i a n) hU (fun a ha _ => hInverse a ha)
  obtain ⟨C, hC, hPrice⟩ := RegisteredPair.pairedSelectedCovarianceLoad_uniform
    B h D₀ v₀ hScale₀ hSmooth₀ i n hK (S := K) Subset.rfl hCov hVel
  refine ⟨L, hL, C, hC, V, hV, fun a ha => ?_⟩
  exact ⟨(hPrice a ha).1, (hPrice a ha).2, hVel a ha⟩

/-- The native receiver energy tends to zero uniformly at each fixed stage
on each compact set of continuation dates. The signed fitted comparison
uses the exact registered controls and their chosen recentering. -/
theorem RegisteredPair.selectedReceiverEnergy
    (hInverse : ∀ n i (K : Set ℝ), IsCompact K → ∃ U ≥ (0 : ℝ), ∀ a ∈ K,
      ∀ j : Fin (Geometry.prior.count n),
        xNorm 6 (toEnergy units (((B.pair.ref i).evolution.tangent a Geometry.prior.date).inverse (Geometry.prior.e j))) ≤ U ∧
        xNorm 6 (toEnergy units (((B.pair.ref i).evolution.tangent a Geometry.prior.date).inverse (Complex.I • Geometry.prior.e j))) ≤ U)
    (hFit : ∀ n i (K : Set ℝ), IsCompact K → ∀ ε > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ a ∈ K,
        |calibrationComovingFittedError (T₀ i a n) (lateShear c) completedSectors whiteBasis
          R (s₀ i a n R)| ≤ ε) :
    ∀ n i (K : Set ℝ), IsCompact K → ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ a ∈ K,
      |energyError (T₀ i a n) R| ≤ ε := by
  apply RegisteredPair.receiverEnergy_of_selectedCompactCalibration B h D₀ v₀ hScale₀ hSmooth₀
  · exact fun i a _ hz => (continuation_calibration_nonblank (B.pair.ref i).evolution a hz).elim
  · intro n i K hK ε hε
    obtain ⟨U, hU, hU₀⟩ := hInverse n i K hK
    obtain ⟨L, _, C, hC, V, _, hPrice⟩ :=
      RegisteredPair.selectedReceiverCovariancePrice B reg h i n hK hU hU₀
    let Q := (Geometry.prior.count n : ℝ) * (1 + (2 + (Geometry.prior.count n : ℝ) * L ^ 2) * U) ^ 2
    have hLoad (a : ℝ) (ha : a ∈ K) : |multiplier (D₀ i a n) (M₀ i a n)| ≤ C * Q / 2 := by
      obtain ⟨hd, hm, _, _⟩ := RegisteredPair.selectedReceiverControls_spec B reg h i a n
      have hBound : |multiplier (T₀ i a n).diff (T₀ i a n).mass| ≤ C * Q / 2 := (hPrice a ha).1
      rwa [hd, hm] at hBound
    have hSlope := continuation_selected_scaleGen_packetSlope_uniform (B.pair.ref i).evolution hK
      (fun a => M₀ i a n) (registeredSelectedScaleDirection B i)
      (fun a => multiplier (D₀ i a n) (M₀ i a n)) (S := univ) (V := V)
      (show 0 ≤ C * Q / 2 by dsimp [Q]; positivity)
      (fun a _ _ => registeredSelectedBranch_lift B i a n)
      (fun a _ _ => hScale₀ i a n) (fun a _ _ => hSmooth₀ i a n)
      (fun a ha _ => hLoad a ha) (fun a ha _ => (hPrice a ha).2.2) ε hε
    filter_upwards [hSlope] with R hR
    exact fun a ha _ => hR a ha (mem_univ a)
  · intro n i K hK ε hε
    have hMass : 0 < c.mass / c.hbar :=
      div_pos (Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)) c.quantum
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hFit n i K hK (ε / (c.mass / c.hbar)) (div_pos hε hMass)] with R hR hBound
    intro a ha _
    change |calibrationCovarianceRemainder (T₀ i a n) (lateShear c) completedSectors
        whiteBasis R (s₀ i a n R) +
      calibrationRelativeDilationError (T₀ i a n) (lateShear c) completedSectors
        whiteBasis R (s₀ i a n R)| ≤ ε
    let E := calibrationComovingFittedError (T₀ i a n) (lateShear c) completedSectors
      whiteBasis R (s₀ i a n R)
    have hSigned := calibrationSignedRemainder_eq_comoving (T₀ i a n)
      (lateShear c) completedSectors whiteBasis hR (s₀ i a n R)
    calc
      _ = |(c.mass / c.hbar) * E| := congrArg abs hSigned
      _ = (c.mass / c.hbar) * |E| := by rw [abs_mul, abs_of_pos hMass]
      _ ≤ (c.mass / c.hbar) * (ε / (c.mass / c.hbar)) :=
        mul_le_mul_of_nonneg_left (hBound a ha) hMass.le
      _ = ε := by rw [mul_comm, div_mul_cancel₀ _ hMass.ne']

end QG.Scalar.Integration
