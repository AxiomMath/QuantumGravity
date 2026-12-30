import QG.Scalar.Geometry.CalibrationNative.RegisteredCalibrationSelectedCube

/-! Low-energy projection bound on the original preparations. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Geometry

open QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness Recognition QG.Spectral QG.Approximation
open Canonical.BH.Calibration QG.Scalar.Geometry QG.Scalar.Geometry.PriorGaussian QG.Scalar.Fields
open private calibrationReferenceLabel calibrationMoveLabel from QG.Scalar.Integration.Calibration.RegisteredCalibrationEnergy
open private densityColumns from QG.Scalar.Integration.Calibration.CalibrationStaticGraph

open scoped InnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096

variable {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
  {family : FactorFamily (elementaryBoundary c)}
  {p : CutPlan family.finalLaws P m} {q : CutPlan family.stopLaws P k}
  {o s : OperatingData completedHilbert} {J : ℝ} {barrier : Barrier}
  (B : Canonical.BH.System (Fields.field family.finalLaws p o) (registeredFactors family p o) J barrier)
  (reg : ∀ (i : Bool) (a : ℝ) (n : ℕ), ∀ j : Fin (Geometry.prior.count n),
    SmoothEnergy (toEnergy units (((B.pair.ref i).evolution.tangent a Geometry.prior.date).inverse
      (Geometry.prior.e j))) ∧
    SmoothEnergy (toEnergy units (((B.pair.ref i).evolution.tangent a Geometry.prior.date).inverse
      (Complex.I • Geometry.prior.e j))))
  (h : RegisteredPair family p q o s)

local notation "T₀" => RegisteredPair.selectedReceiverControls B reg h
local notation "s₀" => RegisteredPair.selectedReceiverRecentering B reg h
local notation "x₀" => finalCut family p o

private theorem calibrationAmplifiedNorm_eq_of_sameState {H : Hilbert} {ρ σ : State H}
    (h : SameState ρ σ) (A : Op H) :
    ‖amplify ℕ A (densityColumns ρ)‖ = ‖amplify ℕ A (densityColumns σ)‖ := by
  have hNorm (τ : State H) : ‖amplify ℕ A (densityColumns τ)‖ ^ 2 =
      (τ.read (A.adjoint.comp A)).re := by
    rw [← (idleSquare (amplify ℕ A (densityColumns τ))).tsum_eq, Density.read,
      Complex.re_tsum (readSum τ (A.adjoint.comp A)).summable]
    apply tsum_congr
    intro j
    rw [amplifyApply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    change ‖A (τ.vec j)‖ ^ 2 = ((‖A (τ.vec j)‖ : ℂ) ^ 2).re
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have he := congrArg Complex.re (h (A.adjoint.comp A))
  rw [← hNorm, ← hNorm] at he
  nlinarith only [he, norm_nonneg (amplify ℕ A (densityColumns ρ)),
    norm_nonneg (amplify ℕ A (densityColumns σ))]

private theorem calibrationTruncationError_eq_of_sameState {x : Realized c} {w : Field x}
    {pr : Prior} {P : ScalarModel.BH.Shape} {d J : ℝ} {g : ScalarModel.BH.Geometry P d}
    {A : Canonical.BH.Continuation g J} {a : ℝ} {n : ℕ}
    (T : Control pr w A a n) (E : Shear c) (S : Sectors x.H) (basis : WhiteBasis)
    (R : ℝ) (s : Amp) {ρ σ : State x.H} (h : SameState ρ σ) :
    calibrationNativeTruncationError T E S basis R s ρ 1 1 =
      calibrationNativeTruncationError T E S basis R s σ 1 1 := by
  dsimp only [calibrationNativeTruncationError]
  rw [calibrationAmplifiedNorm_eq_of_sameState h]

/-- The sum of the original moved and fresh low-energy projection norms,
multiplied by physical length, is uniformly `O(L^(-1/20))` at fixed stage. -/
theorem RegisteredPair.selectedReceiverNativeLow
    (K : Bool → Set ℝ) (hK : ∀ i, IsCompact (K i)) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∃ D ≥ (0 : ℝ), ∀ᶠ R in atTop, ∀ i a, a ∈ K i →
      let L := length c R
      let T := T₀ i a n
      let s := s₀ i a n R
      let f := calibrationReferenceLabel (c := c) R ((B.pair.ref i).evolution.y a)
      let bₘ := selectedReceiverCenterEnergy (lateShear c) L
        (calibrationNativeTruncatedLabel L (f + calibrationMoveLabel T R))
      let b𝒻 := selectedReceiverCenterEnergy (lateShear c) L (calibrationNativeTruncatedLabel L f)
      L * calibrationNativeLowPrice T (lateShear c) completedSectors whiteBasis R s bₘ b𝒻 ≤
        C * L⁻¹ + D * L ^ (-(1 / 20) : ℝ) := by
  obtain ⟨κ, U, hU, hCube⟩ := RegisteredPair.selectedReceiverNativeCubes B reg h K hK n
  obtain ⟨b, hb, hCenter⟩ := RegisteredPair.selectedReceiverNativeCenters B reg h K hK n
  choose carrier₂ hReplace using fun i =>
    RegisteredPair.selectedReceiverNativeReplacement B reg h i n (hK i)
  choose V hV hTail using fun i => hReplace i 2
  let C := max U (max (V false) (V true))
  have hC : 0 ≤ C := hU.le.trans (le_max_left _ _)
  refine ⟨C, hC, (2 / b)^3 * C, by positivity, ?_⟩
  have hℓ : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hLength : Tendsto (length c) atTop atTop := by unfold length; exact tendsto_id.atTop_mul_const hℓ
  filter_upwards [hCenter, eventually_ge_atTop (1 : ℝ), hLength.eventually (eventually_ge_atTop (1 : ℝ))]
    with R hCenterR hR hL i a ha L T s f bₘ b𝒻
  have hL₀ := zero_lt_one.trans_le hL
  let ρ := installCarrierDensity (x₀).F (carrier T.diff) (κ i a) L
  let σ := installCarrierDensity (x₀).F (carrier T.diff) (carrier₂ i a) L
  obtain ⟨hSame, zₘ, z𝒻, hzₘ, hz𝒻, hNorm⟩ := hCube i a ha hR hL
  obtain ⟨hSame₂, hError⟩ := hTail i a ha hR hL
  have he : SameState ρ σ := fun O => (hSame O).symm.trans (hSame₂ O)
  have hV₀ : V i ≤ C := (show V i ≤ max (V false) (V true) by cases i <;> simp).trans (le_max_right _ _)
  have hTail' : calibrationNativeTruncationError T (lateShear c) completedSectors whiteBasis R s ρ 1 1 ≤
      C * L⁻¹ ^ 2 :=
    (calibrationTruncationError_eq_of_sameState T (lateShear c) completedSectors whiteBasis R s he).le.trans
      (hError.trans (mul_le_mul_of_nonneg_right hV₀ (sq_nonneg _)))
  have hNorm' : ‖zₘ‖ + ‖z𝒻‖ ≤ C * L ^ (39 / 20 : ℝ) :=
    hNorm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hL₀.le _))
  have hCenters := hCenterR i a ha
  exact calibration_scaledNativeLowPrice_of_eqSeven T (lateShear c) completedSectors whiteBasis R s ρ hSame
    hL₀ hb hCenters.2 hCenters.1 (by simp) (by simp) zₘ z𝒻 hzₘ hz𝒻 hNorm' hTail'

end QG.Scalar.Geometry
