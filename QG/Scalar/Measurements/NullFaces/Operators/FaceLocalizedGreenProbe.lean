import QG.Boson.AmpSpace
import QG.Boson.LabelBounds

/-! The actual continuous `C_h` probe on a lower annulus and the uniform
positive half-energy estimate when that lower cutoff is removed. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson

private theorem faceGreen_weight_bounded {m : Space3 → ℝ} (hm : Measurable m)
    {B : ℝ} (hB : 0 ≤ B) (hBound : ∀ k, |m k| ≤ B)
    {w : Amp} (hw : Amplitude w) :
    Amplitude (weightAmp m w) ∧ normAmp (weightAmp m w) ≤ B * normAmp w := by
  have hScaled := amplitude_smul (B : ℂ) hw
  have hDom (k : Space3) (i : Component) : ‖weightAmp m w k i‖ ≤ ‖((B : ℂ) • w) k i‖ := by
    change ‖(m k : ℂ) • w k i‖ ≤ ‖(B : ℂ) • w k i‖
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hB]
    exact mul_le_mul_of_nonneg_right (hBound k) (norm_nonneg _)
  have hMW : Amplitude (weightAmp m w) := by
    refine ⟨fun i => (hScaled.1 i).mono ?_ (ae_of_all _ fun k => hDom k i), ?_⟩
    · exact (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.smul
        (hw.1 i).aestronglyMeasurable
    · exact hw.2.mono fun k hk => screen_smul (m k : ℂ) hk
  refine ⟨hMW, ?_⟩
  rw [← ampLp_norm hMW, ← ampLp_norm hw, ← Real.norm_of_nonneg hB, ← Complex.norm_real, ← norm_smul, ← ampLp_smul _ hw]
  apply Lp.norm_le_norm_of_ae_le
  simp only [ampLp, dite_eq_left hMW, dite_eq_left hScaled]
  filter_upwards [(packFrame_memLp _ hMW).coeFn_toLp, (packFrame_memLp _ hScaled).coeFn_toLp] with k hk hl
  rw [hk, hl, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hDom k i) 2)

/-- The weighted incident probe on the original momentum annulus. The lower
cutoff is separate from the fixed upper cutoff. -/
def faceGreenAnnularProbe (hbar δ R : ℝ) (w : Amp) : Amp :=
  weightAmp (fun k => (Icc δ R).indicator (fun a => 1 + (Real.sqrt a)⁻¹) (hbar * ‖k‖)) w

/-- The actual real momentum multiplier transposes exactly against the
Lebesgue one-body pairing. -/
theorem faceGreenAnnularProbe_transpose (hbar δ R : ℝ) (w f : Amp) :
    pairAmp (faceGreenAnnularProbe hbar δ R w) f =
      pairAmp w (faceGreenAnnularProbe hbar δ R f) := by
  apply integral_congr_ae
  refine ae_of_all _ fun k => Finset.sum_congr rfl fun i _ => ?_
  simp only [faceGreenAnnularProbe, weightAmp, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
  ring

/-- On the rotated real local space `iM`, the signed transpose of the
master current uses `-1/2` in the label map. -/
theorem faceGreenAnnularProbe_rotatedTranspose (hbar δ R : ℝ) (w f : Amp) :
    (pairAmp w (faceGreenAnnularProbe hbar δ R (Complex.I • f))).re =
      -(pairAmp (faceGreenAnnularProbe hbar δ R w) f).im := by
  rw [← faceGreenAnnularProbe_transpose, pair_smul_right, Complex.I_mul_re]

/-- The annular probe belongs to the screened carrier for each positive
lower cutoff. Its displayed bound is only used to establish its domain. -/
theorem faceGreenAnnularProbe_norm {hbar δ R : ℝ} (hδ : 0 < δ)
    {w : Amp} (hw : Amplitude w) :
    Amplitude (faceGreenAnnularProbe hbar δ R w) ∧
      normAmp (faceGreenAnnularProbe hbar δ R w) ≤ (1 + (Real.sqrt δ)⁻¹) * normAmp w := by
  apply faceGreen_weight_bounded _ (by positivity) _ hw
  · apply (Measurable.indicator _ measurableSet_Icc).comp (by fun_prop)
    exact measurable_const.add Real.continuous_sqrt.measurable.inv
  · intro k
    by_cases hk : hbar * ‖k‖ ∈ Icc δ R
    · rw [indicator_of_mem hk, abs_of_nonneg (by positivity)]
      exact add_le_add_right (inv_anti₀ (Real.sqrt_pos.2 hδ) (Real.sqrt_le_sqrt hk.1)) 1
    · rw [indicator_of_notMem hk, abs_zero]
      positivity

/-- The positive half-energy factor removes the singularity of the incoming
Green probe, with constant independent of the lower cutoff. -/
theorem faceGreenAnnularProbe_halfEnergy {hbar δ R : ℝ} (hδ : 0 < δ)
    {w : Amp} (hw : Amplitude w) :
    let u := faceGreenAnnularProbe hbar δ R w
    let q := weightAmp (fun k => Real.sqrt (hbar * ‖k‖)) u
    Amplitude q ∧ normAmp q ≤ (1 + Real.sqrt R) * normAmp w := by
  let m := fun k : Space3 => (Icc δ R).indicator (fun a => 1 + Real.sqrt a) (hbar * ‖k‖)
  have he : weightAmp (fun k => Real.sqrt (hbar * ‖k‖)) (faceGreenAnnularProbe hbar δ R w) = weightAmp m w := by
    funext k i
    let a := hbar * ‖k‖
    change (Real.sqrt a : ℂ) * ((((Icc δ R).indicator (fun t => 1 + (Real.sqrt t)⁻¹) a : ℝ) : ℂ) * w k i) = (m k : ℂ) * w k i
    rw [← mul_assoc]
    by_cases ha : a ∈ Icc δ R
    · have hs := (Real.sqrt_pos.2 (hδ.trans_le ha.1)).ne'
      have hm : m k = 1 + Real.sqrt a := indicator_of_mem ha _
      rw [indicator_of_mem ha, hm, ← Complex.ofReal_mul]
      have hω : Real.sqrt a * (1 + (Real.sqrt a)⁻¹) = 1 + Real.sqrt a := by
        rw [mul_add, mul_one, mul_inv_cancel₀ hs, add_comm]
      rw [hω]
    · have hm : m k = 0 := indicator_of_notMem ha _
      rw [indicator_of_notMem ha, hm, Complex.ofReal_zero, mul_zero, zero_mul]
  dsimp only
  rw [he]
  apply faceGreen_weight_bounded _ (by positivity) _ hw
  · apply (Measurable.indicator _ measurableSet_Icc).comp (by fun_prop)
    exact measurable_const.add Real.continuous_sqrt.measurable
  · intro k
    by_cases hk : hbar * ‖k‖ ∈ Icc δ R
    · rw [show m k = 1 + Real.sqrt (hbar * ‖k‖) from indicator_of_mem hk _, abs_of_nonneg (by positivity)]
      exact add_le_add_right (Real.sqrt_le_sqrt hk.2) 1
    · rw [show m k = 0 from indicator_of_notMem hk _, abs_zero]
      positivity

/-- Every fixed positive energy power is controlled uniformly down to the
full low cutoff. This estimate concerns the energy amplitude itself and
holds even when the inverse-half multiplier is unbounded. -/
theorem faceGreenAnnularProbe_energyPower {hbar δ R : ℝ} (hh : 0 < hbar) (hR : 0 ≤ R)
    (j : ℕ) {w : Amp} (hw : Amplitude w) :
    let u := faceGreenAnnularProbe hbar δ R w
    let h := fun k : Space3 => hbar * ‖k‖
    let q := weightAmp (fun k => (1 + h k) ^ j * Real.sqrt (h k)) u
    Amplitude q ∧ normAmp q ≤ ((1 + R) ^ j * (1 + Real.sqrt R)) * normAmp w := by
  let m := fun k : Space3 => (Icc δ R).indicator (fun a => (1 + a) ^ j * (1 + Real.sqrt a)) (hbar * ‖k‖)
  let q := weightAmp (fun k => (1 + hbar * ‖k‖) ^ j * Real.sqrt (hbar * ‖k‖))
    (faceGreenAnnularProbe hbar δ R w)
  have he : q =ᵐ[volume] weightAmp m w := by
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    funext i
    let a := hbar * ‖k‖
    change (((1 + a) ^ j * Real.sqrt a : ℝ) : ℂ) *
      ((((Icc δ R).indicator (fun t => 1 + (Real.sqrt t)⁻¹) a : ℝ) : ℂ) * w k i) = (m k : ℂ) * w k i
    rw [← mul_assoc, ← Complex.ofReal_mul]
    by_cases ha : a ∈ Icc δ R
    · have hs := (Real.sqrt_pos.2 (mul_pos hh (norm_pos_iff.mpr hk))).ne'
      have hm : m k = (1 + a) ^ j * (1 + Real.sqrt a) := indicator_of_mem ha _
      rw [indicator_of_mem ha, hm, mul_assoc]
      have hh' : Real.sqrt a * (1 + (Real.sqrt a)⁻¹) = 1 + Real.sqrt a := by
        rw [mul_add, mul_one, mul_inv_cancel₀ hs, add_comm]
      rw [hh']
    · rw [indicator_of_notMem ha, show m k = 0 from indicator_of_notMem ha _, mul_zero]
  have hm : Measurable m := by
    apply (Measurable.indicator _ measurableSet_Icc).comp (by fun_prop)
    exact ((measurable_const.add measurable_id).pow_const j).mul
      (measurable_const.add Real.continuous_sqrt.measurable)
  have hBound (k : Space3) : |m k| ≤ (1 + R) ^ j * (1 + Real.sqrt R) := by
    by_cases hk : hbar * ‖k‖ ∈ Icc δ R
    · rw [show m k = (1 + hbar * ‖k‖) ^ j * (1 + Real.sqrt (hbar * ‖k‖)) from indicator_of_mem hk _,
        abs_of_nonneg (by positivity)]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add_right hk.2 1) _)
        (add_le_add_right (Real.sqrt_le_sqrt hk.2) 1) (by positivity) (by positivity)
    · rw [show m k = 0 from indicator_of_notMem hk _, abs_zero]
      positivity
  obtain ⟨hAmp, hNorm⟩ := faceGreen_weight_bounded hm (by positivity) hBound hw
  have hQ : Amplitude q := by
    refine ⟨fun i => (hAmp.1 i).ae_eq (he.symm.fun_comp fun a => a i), ?_⟩
    filter_upwards [he, hAmp.2] with k hk hs
    exact hk.symm ▸ hs
  change Amplitude q ∧ normAmp q ≤ _
  refine ⟨hQ, ?_⟩
  rwa [← ampLp_norm hQ, ampLp_congr hQ hAmp he, ampLp_norm hAmp]

end QG.Scalar.Laboratory
