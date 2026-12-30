import QG.Scalar.Fields.Returns.Closing.RareReturnWickPullback
import QG.Scalar.Fields.Returns.Closing.RareReturnWickAnnularPair

/-! Dilation of the contracted momentum integrals into ordinary energy coordinates. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Removal
open private firstLeg_apply integral_firstLeg from QG.Boson.Removal.Spin

def rareReturn_dilatedShell (L : ℝ) (K : Shell 3 → ℂ) : Shell 3 → ℂ :=
  fun k => (L ^ (-3/2 : ℝ) : ℝ) * K (fun j => L⁻¹ • k j)

theorem rareReturn_dilatedShell_measurable (L : ℝ) {K : Shell 3 → ℂ} (hK : Measurable K) :
    Measurable (rareReturn_dilatedShell L K) := by
  unfold rareReturn_dilatedShell
  exact measurable_const.mul (hK.comp (measurable_pi_iff.mpr fun j =>
    (measurable_pi_apply j).const_smul L⁻¹))

private theorem firstLeg_dilatedShell_apply {L : ℝ} (hL : 0 < L) (K : Shell 3 → ℂ)
    (a : Component) (f : Amp) (p : MomentumPair) :
    firstLeg a (rareReturn_dilatedShell L K) (dilate L⁻¹ f) (L • p) =
      ((L^3 : ℝ)⁻¹ : ℝ) * firstLeg a K f p := by
  have hsmul (q : Space3) : L⁻¹ • (L • q) = q := by
    rw [smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
  have hsmul' : -(L • p.1) - L • p.2 = L • (-p.1 - p.2) := by
    rw [smul_sub, smul_neg]
  have he : (fun j : Fin 3 => L⁻¹ • (![-(L • p.1) - L • p.2, L • p.1, L • p.2] : Shell 3) j) =
      ![-p.1 - p.2, p.1, p.2] := by
    funext j
    fin_cases j
    · change L⁻¹ • (-(L • p.1) - L • p.2) = -p.1 - p.2
      rw [hsmul', hsmul]
    · exact hsmul p.1
    · exact hsmul p.2
  rw [hsmul'] at he
  simp only [firstLeg_apply, rareReturn_dilatedShell, Prod.smul_fst, Prod.smul_snd,
    dilate, hsmul', hsmul]
  rw [he]
  rw [← Real.rpow_neg_eq_inv_rpow]
  have hpow : L ^ (-3/2 : ℝ) * L ^ (-(3/2) : ℝ) = (L^3)⁻¹ := by
    rw [← Real.rpow_add hL, show (-3/2 : ℝ) + -(3/2) = -(3 : ℕ) by norm_num,
      Real.rpow_neg hL.le, Real.rpow_natCast]
  rw [← hpow, Complex.ofReal_mul]
  ring

set_option maxHeartbeats 600000 in
/-- The form in the pulled-back frame is computed by the exactly rescaled
first-leg contraction, with ordinary Lebesgue measure on the two retained legs. -/
theorem rareReturn_dilated_pair_symbol {L : ℝ} (hL : 0 < L) (K : Shell 3 → ℂ)
    (a b d : Component) (f : Amp) (u v : realFrameSpace) :
    (∫ p, spinTriple a b d K f (frameRep (dilationFrame hL u)) (frameRep (dilationFrame hL v)) p) =
      ∫ p, firstLeg a (rareReturn_dilatedShell L K) (dilate L⁻¹ f) p *
        frameRep u p.1 b * frameRep v p.2 d := by
  rw [← integral_firstLeg]
  let E (p : MomentumPair) := firstLeg a (rareReturn_dilatedShell L K) (dilate L⁻¹ f) p *
    frameRep u p.1 b * frameRep v p.2 d
  let _ : (volume : Measure MomentumPair).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hDim : Module.finrank ℝ MomentumPair = 6 := by
    norm_num [Module.finrank_prod, finrank_euclideanSpace_fin]
  have hpow : L^(3/2 : ℝ) * L^(3/2 : ℝ) = L^3 := by
    rw [← Real.rpow_add hL, show (3/2 : ℝ) + 3/2 = (3 : ℕ) by norm_num, Real.rpow_natCast]
  calc
    _ = ∫ p, (L^6 : ℝ) • E (L • p) := by
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (dilationFrame_rep hL u),
        Measure.quasiMeasurePreserving_snd.ae (dilationFrame_rep hL v)] with p hp hq
      rw [hp, hq]
      simp only [E, firstLeg_dilatedShell_apply hL, dilate, Prod.smul_fst, Prod.smul_snd,
        Complex.real_smul]
      rw [show L^6 = L^3 * L^3 by ring, ← hpow]
      push_cast
      field_simp [hL.ne']
    _ = ∫ p, E p := by
      rw [integral_smul, Measure.integral_comp_smul_of_nonneg volume E L (hR := hL.le),
        hDim, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hL.ne'), one_smul]

end QG.Scalar.Fields
