import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationNorms
import QG.Scalar.Fields.Operators.LabelDual
import QG.Scalar.Measurements.NullFaces.Operators.FaceLocalizedGreenProbe
import QG.Boson.TripleBound

/-! Continuous real forms for the two calibration tapers. -/

noncomputable section

open MeasureTheory Filter
open scoped ComplexConjugate

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private orbit_calibration_taper_measurable orbit_calibration_taper_bounds from
  QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationNorms
open private faceGreen_weight_bounded from QG.Scalar.Measurements.NullFaces.Operators.FaceLocalizedGreenProbe
open private normAmp_eq_integral_density from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private integral_mul_le_sqrt from QG.Boson.TripleBound

set_option autoImplicit false

private theorem taper_valid_bound (j : ℕ) (a : Fin 2) {z : Amp} (hz : Amplitude z) :
    Amplitude (weightAmp (orbitCalibrationTaper j a) z) ∧
      normAmp (weightAmp (orbitCalibrationTaper j a) z) ≤ normAmp z := by
  simpa only [one_mul] using faceGreen_weight_bounded (orbit_calibration_taper_measurable j a)
    zero_le_one (fun k => (abs_of_nonneg (orbit_calibration_taper_bounds j a k).1).trans_le
      (orbit_calibration_taper_bounds j a k).2) hz

private theorem taper_screen_bound (j : ℕ) (a : Fin 2) (x : screenSpace) :
    Amplitude (weightAmp (orbitCalibrationTaper j a) (frameRep x)) ∧
      normAmp (weightAmp (orbitCalibrationTaper j a) (frameRep x)) ≤ ‖x‖ := by
  have hNorm : normAmp (frameRep x) = ‖x‖ := by
    calc
      _ = ‖ampLp (frameRep x)‖ := (ampLp_norm (screen_valid x)).symm
      _ = ‖(x : RealFrameAmbient)‖ := by rw [screen_rep]
      _ = ‖x‖ := Submodule.norm_coe x
  obtain ⟨hv, hn⟩ := taper_valid_bound j a (screen_valid x)
  exact ⟨hv, hn.trans_eq hNorm⟩

/-- The continuous real pairing after applying the calibration taper to both
screen amplitudes. -/
def orbitTaperForm (j : ℕ) (a : Fin 2) : screenSpace →L[ℝ] screenSpace →L[ℝ] ℝ := by
  let T := orbitCalibrationTaper j a
  let W (x : screenSpace) := weightAmp T (frameRep x)
  have hW (x : screenSpace) : Amplitude (W x) ∧ normAmp (W x) ≤ ‖x‖ :=
    taper_screen_bound j a x
  let F (x y : screenSpace) := (pairAmp (W x) (W y)).re
  have hAdd (x y v : screenSpace) : F (x + y) v = F x v + F y v := by
    have he : W (x + y) =ᵐ[volume] W x + W y := by
      filter_upwards [frameRep_add (x : RealFrameAmbient) (y : RealFrameAmbient)] with k hk
      change (T k : ℂ) • frameRep ((x : RealFrameAmbient) + (y : RealFrameAmbient)) k = _
      simp only [hk, W, weightAmp, Pi.add_apply, smul_add]
    simp only [F, realFrame_pair_congr he EventuallyEq.rfl,
      pair_add_left (hW x).1 (hW y).1 (hW v).1, Complex.add_re]
  have hSmul (r : ℝ) (x y : screenSpace) : F (r • x) y = r • F x y := by
    have he : W (r • x) =ᵐ[volume] (r : ℂ) • W x := by
      filter_upwards [frameRep_smul (r : ℂ) (x : RealFrameAmbient)] with k hk
      change (T k : ℂ) • frameRep ((r : ℂ) • (x : RealFrameAmbient)) k =
        (r : ℂ) • ((T k : ℂ) • frameRep x k)
      rw [hk, Pi.smul_apply, smul_comm]
    simp only [F, realFrame_pair_congr he EventuallyEq.rfl, pair_smul_left, Complex.conj_ofReal,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul]
  have hSymm (x y : screenSpace) : F x y = F y x := by
    dsimp only [F]
    rw [← pair_conj (W x) (W y), Complex.conj_re]
  let L := LinearMap.mk₂ ℝ F hAdd hSmul
    (fun x y v => by rw [hSymm x (y + v), hAdd, hSymm y x, hSymm v x])
    (fun r x y => by rw [hSymm x (r • y), hSmul, hSymm y x])
  refine L.mkContinuous₂ 1 (fun x y => ?_)
  change ‖F x y‖ ≤ 1 * ‖x‖ * ‖y‖
  rw [Real.norm_eq_abs, one_mul]
  exact ((Complex.abs_re_le_norm _).trans (pair_bound (hW x).1 (hW y).1)).trans
    (mul_le_mul (hW x).2 (hW y).2 (Real.sqrt_nonneg _) (norm_nonneg _))

@[simp] theorem orbitTaperForm_apply (j : ℕ) (a : Fin 2) (x y : screenSpace) :
    orbitTaperForm j a x y =
      (pairAmp (weightAmp (orbitCalibrationTaper j a) (frameRep x))
        (weightAmp (orbitCalibrationTaper j a) (frameRep y))).re := rfl

/-- The Lebesgue integral representation with the squared taper as kernel. -/
theorem orbit_taper_form_kernel (j : ℕ) (a : Fin 2) (x y : screenSpace) :
    orbitTaperForm j a x y =
      (∫ p : Space3, (orbitCalibrationTaper j a p : ℂ) ^ 2 *
        ∑ i : Component, conj (frameRep x p i) * frameRep y p i).re := by
  rw [orbitTaperForm_apply, pairAmp]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    dsimp only
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [weightAmp, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
    ring

theorem orbit_taper_form_symm (j : ℕ) (a : Fin 2) (x y : screenSpace) :
    orbitTaperForm j a x y = orbitTaperForm j a y x := by
  rw [orbitTaperForm_apply, orbitTaperForm_apply, ← pair_conj, Complex.conj_re]

theorem orbit_taper_form_diag (j : ℕ) (a : Fin 2) (x : screenSpace) :
    orbitTaperForm j a x x = normAmp (weightAmp (orbitCalibrationTaper j a) (frameRep x)) ^ 2 := by
  simp only [orbitTaperForm_apply, pair_norm_sq (taper_valid_bound j a (screen_valid x)).1,
    ← Complex.ofReal_pow, Complex.ofReal_re]

theorem orbit_taper_form_bound (j : ℕ) (a : Fin 2) (x y : screenSpace) :
    |orbitTaperForm j a x y| ≤ normAmp (weightAmp (orbitCalibrationTaper j a) (frameRep x)) *
      normAmp (weightAmp (orbitCalibrationTaper j a) (frameRep y)) :=
  (Complex.abs_re_le_norm _).trans (pair_bound (taper_valid_bound j a (screen_valid x)).1
    (taper_valid_bound j a (screen_valid y)).1)

theorem orbit_taper_form_screen_bound (j : ℕ) (a : Fin 2) (x y : screenSpace) :
    |orbitTaperForm j a x y| ≤ ‖x‖ * ‖y‖ := by
  exact (orbit_taper_form_bound j a x y).trans
    (mul_le_mul (taper_screen_bound j a x).2 (taper_screen_bound j a y).2
      (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Pointwise domination of the squared taper transfers the multiplier cost
from the first amplitude to a weighted norm of the second one. -/
theorem orbit_taper_multiplier_bound (j : ℕ) (a : Fin 2) {m w : Space3 → ℝ}
    {K : ℝ} (hK : 0 ≤ K) {z u : Amp} (hz : Amplitude z) (hu : Amplitude u)
    (hm : Amplitude (weightAmp m z)) (hw : Amplitude (weightAmp w u))
    (h : ∀ p, |m p| * (orbitCalibrationTaper j a p) ^ 2 ≤ K * |w p|) :
    |(pairAmp (weightAmp (orbitCalibrationTaper j a) (weightAmp m z))
      (weightAmp (orbitCalibrationTaper j a) u)).re| ≤ K * normAmp z * normAmp (weightAmp w u) := by
  let T := orbitCalibrationTaper j a
  let A := weightAmp T (weightAmp m z)
  let B := weightAmp T u
  let G := weightAmp w u
  let N (f : Amp) (p : Space3) := Real.sqrt (fibreNormSq (f p))
  have hSq (f : Amp) (p : Space3) : N f p ^ 2 = fibreNormSq (f p) :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hN (f : Amp) (hf : Amplitude f) : MemLp (N f) 2 volume := by
    have hm : AEStronglyMeasurable (N f) volume :=
      Real.continuous_sqrt.comp_aestronglyMeasurable (integrable_fibreNormSq hf).aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq hm).mpr
    simp_rw [hSq]
    exact integrable_fibreNormSq hf
  have hNorm (f : Amp) (hf : Amplitude f) : Real.sqrt (∫ p, N f p ^ 2) = normAmp f := by
    simp_rw [hSq]
    exact (normAmp_eq_integral_density hf).symm
  have hPoint (p : Space3) : ‖∑ i : Component, conj (A p i) * B p i‖ ≤ K * (N z p * N G p) := by
    calc
      _ ≤ ∑ i : Component, ‖conj (A p i) * B p i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Component, K * (‖z p i‖ * ‖G p i‖) := by
        apply Finset.sum_le_sum
        intro i _
        have hT : 0 ≤ T p := (orbit_calibration_taper_bounds j a p).1
        simp only [A, B, G, weightAmp, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_conj,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hT]
        calc
          _ = (|m p| * (T p) ^ 2) * (‖z p i‖ * ‖u p i‖) := by ring
          _ ≤ (K * |w p|) * (‖z p i‖ * ‖u p i‖) :=
            mul_le_mul_of_nonneg_right (h p) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = _ := by ring
      _ = K * ∑ i : Component, ‖z p i‖ * ‖G p i‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hK
  have hCS := integral_mul_le_sqrt (hN z hz) (hN G hw)
    (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
  change |(pairAmp A B).re| ≤ K * normAmp z * normAmp G
  calc
    _ ≤ ‖pairAmp A B‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ p, ‖∑ i : Component, conj (A p i) * B p i‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ p, K * (N z p * N G p) := integral_mono
      (amplitude_integrable (taper_valid_bound j a hm).1 (taper_valid_bound j a hu).1).norm
      (((hN z hz).integrable_mul (hN G hw)).const_mul K) hPoint
    _ = K * (∫ p, N z p * N G p) := integral_const_mul _ _
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa only [hNorm z hz, hNorm G hw] using hCS) hK

end QG.Scalar.Dynamics.Einstein
