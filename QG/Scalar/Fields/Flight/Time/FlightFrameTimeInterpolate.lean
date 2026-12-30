import QG.Scalar.Fields.Flight.Time.FlightFrameRestore
import QG.Scalar.Fields.Flight.Grazing.FlightGrazingInterpolation
import QG.Scalar.Fields.Flight.Time.FlightFrameInterpolate

/-! Interpolate the physical time-velocity error with its energy norm. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet
  (amplitude_norm_of_X amplitude_velocity normAmp_sub_le_add vectorField_X0)

open private annulus_indicator_valid from QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability
open private amplitude_ae normAmp_ae from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private weighted_amp_of_bound normAmp_weighted_le weighted_amp_pair
  from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private toAmp_sub_eq from QG.Scalar.Geometry.Flow.TangentAmplitude

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

theorem flight_frame_time_interpolate (c : Constants) {l : ℝ} (hl : 1 ≤ l)
    (u : amplitudeSpace) {g : Amp} (hg : X 2 g) :
    let d := flightFrameRestore c l u - vectorField g
    Amplitude (toAmp c d) ∧ normAmp (toAmp c d)^2 ≤
      ((Real.sqrt c.hbar)⁻¹ * ‖u‖ + c.hbar⁻¹ * normAmp g) * normAmp d := by
  intro d
  let S : Set Space3 := {k | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}
  let weight (k : Space3) : ℝ := (Real.sqrt (c.hbar * ‖k‖))⁻¹
  let W : Space3 → ℝ := S.indicator weight
  obtain ⟨hu, hPoint⟩ := flight_frame_rep u
  have hNorm : normAmp (frameRep u.val) = ‖u‖ :=
    (ampLp_norm hu).symm.trans (congrArg norm (congrArg Subtype.val hPoint))
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hW : Measurable W := by
    apply Measurable.indicator _ hS
    dsimp only [weight]
    fun_prop
  have hNonneg : 0 ≤ (Real.sqrt c.hbar)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hBound (k : Space3) : |W k| ≤ (Real.sqrt c.hbar)⁻¹ := by
    by_cases hk : k ∈ S
    · rw [show W k = weight k from indicator_of_mem hk _,
        show weight k = (Real.sqrt (c.hbar * ‖k‖))⁻¹ from rfl,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact inv_anti₀ (Real.sqrt_pos.2 c.quantum)
        (Real.sqrt_le_sqrt (le_mul_of_one_le_right c.quantum.le hk.1))
    · rw [show W k = 0 from indicator_of_notMem hk _, abs_zero]
      exact hNonneg
  have hRestore : toAmp c (flightFrameRestore c l u) =ᵐ[volume] S.indicator (frameRep u.val) :=
    toAmp_toEnergy c _
  have hRestoreAmp : Amplitude (toAmp c (flightFrameRestore c l u)) :=
    amplitude_ae (annulus_indicator_valid hS hu) hRestore.symm
  have hRestoreDouble : toAmp c (toAmp c (flightFrameRestore c l u)) =ᵐ[volume]
      weightedAmp (frameRep u.val) W := by
    filter_upwards [hRestore] with k hk
    change weight k • toAmp c (flightFrameRestore c l u) k = W k • frameRep u.val k
    rw [hk]
    by_cases h : k ∈ S
    · rw [indicator_of_mem h, show W k = weight k from indicator_of_mem h _]
    · rw [indicator_of_notMem h, show W k = 0 from indicator_of_notMem h _, smul_zero, zero_smul]
  have hRestoreDoubleAmp : Amplitude (toAmp c (toAmp c (flightFrameRestore c l u))) :=
    amplitude_ae (weighted_amp_of_bound hu hW hNonneg hBound) hRestoreDouble.symm
  have hRestoreNorm : normAmp (toAmp c (toAmp c (flightFrameRestore c l u))) ≤
      (Real.sqrt c.hbar)⁻¹ * ‖u‖ := by
    rw [normAmp_ae hRestoreDouble, ← hNorm]
    exact normAmp_weighted_le hu hW hNonneg hBound

  -- As in flight_grazing_interpolation, the two reciprocal weights cancel the velocity weight.
  let r : ℂ := (-Complex.I) * (c.hbar : ℂ)⁻¹
  have hVelocityDouble : toAmp c (toAmp c (vectorField g)) =ᵐ[volume] r • g := by
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    let q := Real.sqrt (c.hbar * ‖k‖)
    have hKn : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
    have hSq : (q : ℂ)^2 = (c.hbar : ℂ) * (‖k‖ : ℂ) := by
      exact_mod_cast Real.sq_sqrt (mul_nonneg c.quantum.le (norm_nonneg k))
    have hCancel : ((q : ℂ)⁻¹)^2 * (‖k‖ : ℂ) = (c.hbar : ℂ)⁻¹ := by
      rw [inv_pow, hSq, mul_inv_rev, mul_comm (‖k‖ : ℂ)⁻¹ (c.hbar : ℂ)⁻¹,
        mul_assoc, inv_mul_cancel₀ hKn, mul_one]
    funext i
    change (q⁻¹ : ℝ) • ((q⁻¹ : ℝ) • (-Complex.I * (‖k‖ : ℂ) * g k i)) =
      (-Complex.I * (c.hbar : ℂ)⁻¹) * g k i
    simp only [Complex.real_smul, Complex.ofReal_inv]
    calc
      _ = (-Complex.I * (((q : ℂ)⁻¹)^2 * (‖k‖ : ℂ))) * g k i := by ring
      _ = _ := by rw [hCancel]
  have hgAmp := (amplitude_norm_of_X hg).1
  have hScaled := amplitude_smul r hgAmp
  have hVelocityDoubleAmp : Amplitude (toAmp c (toAmp c (vectorField g))) :=
    amplitude_ae hScaled hVelocityDouble.symm
  have hVelocityNorm : normAmp (toAmp c (toAmp c (vectorField g))) =
      c.hbar⁻¹ * normAmp g := by
    rw [normAmp_ae hVelocityDouble, ← ampLp_norm hScaled, ampLp_smul r hgAmp,
      norm_smul, ampLp_norm hgAmp]
    dsimp only [r]
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr c.quantum.le)]

  have hd : Amplitude d :=
    amplitude_sub ((amplitude_norm_of_X ((flight_frame_restore c hl).1 u 2)).1)
      (X_zero_iff.mp (vectorField_X0 hg))
  have hToAmp : toAmp c d = toAmp c (flightFrameRestore c l u) - toAmp c (vectorField g) :=
    toAmp_sub_eq c _ _
  have hdAmp : Amplitude (toAmp c d) := by
    rw [hToAmp]
    exact amplitude_sub hRestoreAmp (amplitude_velocity c hg)
  have hdDouble : Amplitude (toAmp c (toAmp c d)) := by
    rw [hToAmp, toAmp_sub_eq]
    exact amplitude_sub hRestoreDoubleAmp hVelocityDoubleAmp
  have hdNorm : normAmp (toAmp c (toAmp c d)) ≤
      (Real.sqrt c.hbar)⁻¹ * ‖u‖ + c.hbar⁻¹ * normAmp g := by
    rw [hToAmp, toAmp_sub_eq]
    exact (normAmp_sub_le_add hRestoreDoubleAmp hVelocityDoubleAmp).trans
      (add_le_add hRestoreNorm hVelocityNorm.le)
  have hPair : pairAmp (toAmp c d) (toAmp c d) = pairAmp d (toAmp c (toAmp c d)) :=
    weighted_amp_pair _ _ _
  refine ⟨hdAmp, ?_⟩
  calc
    normAmp (toAmp c d)^2 = (pairAmp (toAmp c d) (toAmp c d)).re := by
      rw [pair_norm_sq hdAmp, ← Complex.ofReal_pow, Complex.ofReal_re]
    _ = (pairAmp d (toAmp c (toAmp c d))).re := congrArg Complex.re hPair
    _ ≤ ‖pairAmp d (toAmp c (toAmp c d))‖ := Complex.re_le_norm _
    _ ≤ normAmp d * normAmp (toAmp c (toAmp c d)) := pair_bound hd hdDouble
    _ ≤ _ := by
      rw [mul_comm (normAmp d)]
      exact mul_le_mul_of_nonneg_right hdNorm (Real.sqrt_nonneg _)

end QG.Scalar.Fields
