import QG.Scalar.Measurements.Stations.Writing.StationWeylPlane
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The Weyl commutator along the clipped drive is controlled by one pairing. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Witness QG.Recognition

set_option autoImplicit false

open private stationWeylPlane_mul from QG.Scalar.Measurements.Stations.Writing.StationWeylPlane

theorem stationRimPhase {H K Y : Hilbert} (S : Sectors H) (J : Split H K Y)
    {p g : Amp} (hp : Amplitude p) (hg : Amplitude g) (t : ℝ) (v : Y.E) :
    ‖stationWeyl S J p (stationWeyl S J (t • g) v) -
      stationWeyl S J (t • g) (stationWeyl S J p v)‖ ≤
      2 * ‖pairAmp p g‖ * ‖v‖ * |t| := by
  let q : Amp := t • g
  have hq : Amplitude q := amplitude_smul (t : ℂ) hg
  have hPhaseOne (a b : Amp) : ‖ordinaryPhase a b - 1‖ ≤ ‖pairAmp a b‖ := by
    calc
      _ ≤ |(pairAmp a b).im| := by
        simpa only [ordinaryPhase, neg_mul, ← mul_neg, ← Complex.ofReal_neg,
          Real.norm_eq_abs, abs_neg] using
          (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(pairAmp a b).im))
      _ ≤ _ := Complex.abs_im_le_norm _
  have hScaled : ‖pairAmp p q‖ = |t| * ‖pairAmp p g‖ := by
    change ‖pairAmp p ((t : ℂ) • g)‖ = _
    rw [pair_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hReverse : ‖pairAmp q p‖ = ‖pairAmp p q‖ := by
    rw [← pair_conj p q, Complex.norm_conj]
  have hPhase : ‖ordinaryPhase p q - ordinaryPhase q p‖ ≤ 2 * (|t| * ‖pairAmp p g‖) := by
    calc
      _ = ‖(ordinaryPhase p q - 1) - (ordinaryPhase q p - 1)‖ :=
        congrArg (fun z : ℂ => ‖z‖) (by abel)
      _ ≤ ‖ordinaryPhase p q - 1‖ + ‖ordinaryPhase q p - 1‖ := norm_sub_le _ _
      _ ≤ ‖pairAmp p q‖ + ‖pairAmp q p‖ :=
        add_le_add (hPhaseOne p q) (hPhaseOne q p)
      _ = _ := by rw [hReverse, ← two_mul, hScaled]
  let W := stationWeyl S J (p + q)
  have hW : ‖W‖ ≤ 1 :=
    (pullNorm J.left.toOperation _).trans
      (S.displacement (p + q)).toLinearIsometry.norm_toContinuousLinearMap_le
  have hv : ‖W v‖ ≤ ‖v‖ := by
    simpa only [one_mul] using
      (W.le_opNorm v).trans (mul_le_mul_of_nonneg_right hW (norm_nonneg v))
  change ‖stationWeyl S J p (stationWeyl S J q v) -
    stationWeyl S J q (stationWeyl S J p v)‖ ≤ _
  rw [stationWeylPlane_mul S J hp hq, stationWeylPlane_mul S J hq hp, add_comm q p,
    ← sub_smul, norm_smul]
  change ‖ordinaryPhase p q - ordinaryPhase q p‖ * ‖W v‖ ≤ _
  calc
    _ ≤ (2 * (|t| * ‖pairAmp p g‖)) * ‖v‖ :=
      mul_le_mul hPhase hv (norm_nonneg _) (by positivity)
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
