import QG.Scalar.Scattering.DatedPackets.FastShearScale
import QG.Scalar.Fields.Probes.Moments.ResponseWeightedShear

/-! The averaged kernel representing the installed shear, its uncut
triangle bound, and the same coefficient at a moving physical scale. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields
open private trialRawEinsteinCubic trialEinsteinCubicBound trialEinsteinCubicBound_pos
  trialRawEinsteinCubic_measurable trialEinsteinCubicCoefficient_bound
  trialEinsteinCubicCoefficient_measurable from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
open private legScale constantScale constantScale_pos legScale_eq sqrt_mul_radius_div
  from QG.Boson.WhiteSymbol.Scaling
open private radius_ratio from QG.Scalar.Fields.Probes.Moments.ResponseWeightedSymbol
open private response_shear_symbol_agrees from QG.Scalar.Fields.Probes.Moments.ResponseWeightedShear
open private fastShear_white_average from QG.Scalar.Scattering.DatedPackets.FastShearScale

theorem fastShear_uncut_measurable (c : Constants) (a : Spins 3) :
    Measurable (fun k => fastShear_uncut c k a) := by
  have hm : Measurable (legScale c) := Finset.measurable_fun_prod _ fun j _ =>
    Measurable.sqrt ((measurable_const.mul (measurable_norm.comp (measurable_pi_apply j))).div_const 2)
  exact hm.complex_ofReal.mul (trialEinsteinCubicCoefficient_measurable c a)

/-- Uniform triangle bound down to arbitrarily small nonzero momenta. -/
theorem fastShear_price (c : Constants) :
    ∃ B > (0 : ℝ), ∀ k : Shell 3, (∀ j, k j ≠ 0) → (∑ j, k j) = 0 →
      ∀ a, ‖fastShear_uncut c k a‖ ≤ B / Real.sqrt (responseMinRadius k) := by
  let H := constantScale c
  let C := trialEinsteinCubicBound c
  have hH : 0 < H := constantScale_pos c
  have hC : 0 < C := trialEinsteinCubicBound_pos c
  refine ⟨H*C*(3*Real.sqrt 2), by positivity, fun k hk hplane a => ?_⟩
  let P := ∏ j, ‖k j‖
  let R := ∑ j, ‖k j‖
  have hP : 0 < P := Finset.prod_pos fun j _ => norm_pos_iff.mpr (hk j)
  rw [fastShear_uncut, norm_mul, Complex.norm_real, legScale_eq,
    Real.norm_of_nonneg (show 0 ≤ H * Real.sqrt P by positivity)]
  calc
    _ ≤ H * Real.sqrt P * (C * R / P) :=
      mul_le_mul_of_nonneg_left (trialEinsteinCubicCoefficient_bound c k hk a) (by positivity)
    _ = (H*C) * (Real.sqrt P * (R/P)) := by ring
    _ = (H*C) * (R / Real.sqrt P) := by rw [sqrt_mul_radius_div R P hP]
    _ ≤ (H*C) * (3 * Real.sqrt 2 / Real.sqrt (responseMinRadius k)) :=
      mul_le_mul_of_nonneg_left (radius_ratio hplane hk) (by positivity)
    _ = _ := by ring

/-- This is the kernel of the actual ordered vertex before spin projection. -/
def fastShear_kernel (c : Constants) (cut : ShearCut) (k : Shell 3) (a : Spins 3) : ℂ :=
  (cut.weight k : ℂ) * fastShear_uncut c k a

theorem fastShear_physical (c : Constants) :
    ∃ B > (0 : ℝ), ∀ A : Shear c,
      (∀ a, Measurable (fun k => fastShear_kernel c A.cut k a)) ∧
      (∀ k a i, ‖fastShear_kernel c A.cut k a‖ ≤ B * shellMajorant A.cut.first (k i)) ∧
      ∀ u v w : realFrameSpace, A.A u v w = (∑ a : Spins 3,
        ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => fastShear_kernel c A.cut k a)
          (frameRep u) (frameRep v) (frameRep w) p).re := by
  have hT (k : Shell 3) (hk : ∀ j, k j ≠ 0) (a : Spins 3) :
      ‖trialRawEinsteinCubic c k a‖ ≤
        trialEinsteinCubicBound c * (∑ j, ‖k j‖) / ∏ j, ‖k j‖ :=
    ((cubic_symbol c).choose_spec.choose_spec.2.2 k hk).2 a
  obtain ⟨D, hD, hDyadic⟩ := dyadic_bound
  obtain ⟨B, hB, hScaled⟩ :=
    WhiteSymbol.scaledSymbol_bound c (trialEinsteinCubicBound_pos c) hD hT hDyadic
  refine ⟨B, hB, fun A => ?_⟩
  have he : fastShear_kernel c A.cut =
      WhiteSymbol.average (WhiteSymbol.scaledSymbol c A.cut (trialRawEinsteinCubic c)) :=
    funext fun k => funext fun a => (fastShear_white_average c A.cut k a).symm
  rw [he]
  exact ⟨WhiteSymbol.measurable_average
      (WhiteSymbol.measurable_scaledSymbol c A.cut (trialRawEinsteinCubic_measurable c)),
    WhiteSymbol.average_bound (M := fun q => B * shellMajorant A.cut.first q) (hScaled A.cut),
    response_shear_symbol_agrees A (trialRawEinsteinCubic_measurable c)
      (trialRawEinsteinCubic_diagonal c) (hScaled A.cut)⟩

theorem fastShear_plane (c : Constants) (cut : ShearCut) {L : ℝ} (hL : 0 < L)
    (z : Space3 × Space3) (hz : ∀ j, planeTriple z j ≠ 0) (a : Spins 3) :
    (Real.sqrt L⁻¹ : ℂ) * fastShear_kernel c cut (planeTriple (L⁻¹ • z)) a =
      (rareShearFilter cut L z : ℂ) * fastShear_uncut c (planeTriple z) a := by
  have he : planeTriple (L⁻¹ • z) = L⁻¹ • planeTriple z := by
    funext i
    fin_cases i <;> simp [planeTriple, smul_sub]
  unfold rareShearFilter fastShear_kernel
  rw [he, ← fastShear_white_average, fastShear_scale c cut (inv_pos.mpr hL) _ hz]

end QG.Scalar.Scattering
