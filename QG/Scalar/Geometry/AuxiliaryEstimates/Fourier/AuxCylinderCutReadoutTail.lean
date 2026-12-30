import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCutLimit
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderEnvelopeLeibniz
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxProductReconstruct

/-! Strong high-frequency tail prices for the actual Fourier readout,
including ordinary angular and spatial jets. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem cylinderWeightedMode_measurable_of_pair (s : ℕ) {f : PhaseFrequency → ℂ}
    (hf : Measurable f) : Measurable (cylinderWeightedMode s (fun l k => f (l, k))) := by
  apply measurable_from_prod_countable_right
  intro l
  have hw : Continuous (fun k : Space3 => (((1 + (l : ℝ) ^ 2 + ‖k‖ ^ 2) ^ s : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).pow _)
  exact hw.measurable.mul (hf.comp (measurable_const.prodMk measurable_id))

theorem eLpNorm_cylinderWeightedMode_cut_sub_le (n s h : ℕ) (f : CylinderL2) :
    eLpNorm (cylinderWeightedMode s (fun l k => (cylinderCut n f - f) (l, k))) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal (((1 + (n : ℝ) ^ 2) ^ h)⁻¹) *
        eLpNorm (cylinderWeightedMode (s + h) (fun l k => f (l, k))) 2 phaseFrequencyMeasure := by
  let B : ℝ := ((1 + (n : ℝ) ^ 2) ^ h)⁻¹
  have hB : 0 ≤ B := by dsimp [B]; positivity
  rw [show ENNReal.ofReal B = ‖B‖ₑ by rw [← ofReal_norm, Real.norm_of_nonneg hB],
    ← eLpNorm_const_smul B]
  apply eLpNorm_mono_ae (cylinderWeightedMode_measurable_of_pair s
    (Lp.stronglyMeasurable (cylinderCut n f - f)).measurable).aestronglyMeasurable
  filter_upwards [cylinderCut_ae n f, Lp.coeFn_sub (cylinderCut n f) f] with p hp hsub
  let A := 1 + (p.1 : ℝ) ^ 2 + ‖p.2‖ ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hB]
  change ‖((A ^ s : ℝ) : ℂ) * (cylinderCut n f - f) p‖ ≤
    B * ‖((A ^ (s + h) : ℝ) : ℂ) * f p‖
  rw [hsub, Pi.sub_apply, hp]
  by_cases hmem : p ∈ cylinderCutSet n
  · simp [hmem]
    positivity
  · rw [indicator_of_notMem hmem, zero_sub, norm_mul, norm_neg, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hA _), Real.norm_of_nonneg (pow_nonneg hA _)]
    have hfreq : (n : ℝ) ^ 2 ≤ (p.1 : ℝ) ^ 2 + ‖p.2‖ ^ 2 := by
      by_cases hl : |(p.1 : ℝ)| ≤ n
      · have hk : (n : ℝ) < ‖p.2‖ := lt_of_not_ge fun hh => hmem
          ⟨hl, by simpa only [mem_closedBall, dist_zero_right] using hh⟩
        exact (pow_le_pow_left₀ (by positivity) hk.le 2).trans (le_add_of_nonneg_left (sq_nonneg _))
      · have hh : (n : ℝ) < |(p.1 : ℝ)| := lt_of_not_ge hl
        exact ((pow_le_pow_left₀ (by positivity) hh.le 2).trans_eq (sq_abs _)).trans
          (le_add_of_nonneg_right (sq_nonneg _))
    have hpow : (1 + (n : ℝ) ^ 2) ^ h ≤ A ^ h :=
      pow_le_pow_left₀ (by positivity) (by dsimp [A]; linarith) _
    have hBA : 1 ≤ B * A ^ h := by
      apply (le_inv_mul_iff₀ (by positivity)).mpr
      simpa only [mul_one] using hpow
    calc
      _ ≤ (B * A ^ h) * (A ^ s * ‖f p‖) := le_mul_of_one_le_left (by positivity) hBA
      _ = _ := by rw [pow_add]; ring

/-- Every ordinary jet in a discarded Fourier tail has a pointwise
bound from higher cylindrical Sobolev control. The constant is uniform
in cutoff, carrier, phase, position and choice of differentiation slots. -/
theorem exists_evalMode_cylinderCut_jet_tail_bound :
    ∃ K : ℝ≥0∞, K < ∞ ∧
      ∀ {m : ℕ} (I : Fin m → Index) (S : Finset (Fin m)) (r h n : ℕ)
        (_hS : S.card ≤ 2 * r) (f : CylinderL2) (Q θ : ℝ) (x : Space3),
        let d := ⇑(cylinderCut n f - f)
        let g (l : ℤ) (k : Space3) := cylinderEnvelopeJet I S d (l, k)
        ‖evalMode Q g θ x‖ₑ ≤ K * ENNReal.ofReal (((1 + (n : ℝ) ^ 2) ^ h)⁻¹) *
          eLpNorm (cylinderWeightedMode (r + 2 + h) (fun l k => f (l, k))) 2 phaseFrequencyMeasure := by
  obtain ⟨K, hK, hprice⟩ := exists_developedSource_cylinderL2_constant
  refine ⟨‖(auxFourierNormalization : ℂ)‖ₑ * K, ENNReal.mul_lt_top enorm_lt_top hK, ?_⟩
  intro m I S r h n hS f Q θ x
  let d := ⇑(cylinderCut n f - f)
  let g (l : ℤ) (k : Space3) := cylinderEnvelopeJet I S d (l, k)
  have hd : Measurable d := (Lp.stronglyMeasurable (cylinderCut n f - f)).measurable
  have hg : Measurable (cylinderEnvelopeJet I S d) := cylinderEnvelopeJet_measurable I S hd
  have hgmode (l : ℤ) : Measurable (g l) := hg.comp (measurable_const.prodMk measurable_id)
  have hW : eLpNorm (cylinderWeightedMode 2 g) 2 phaseFrequencyMeasure ≤
      eLpNorm (cylinderWeightedMode (r + 2) (fun l k => d (l, k))) 2 phaseFrequencyMeasure := by
    apply eLpNorm_mono (cylinderWeightedMode_measurable_of_pair 2 hg).aestronglyMeasurable
    intro p
    let A := 1 + (p.1 : ℝ) ^ 2 + ‖p.2‖ ^ 2
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hj := norm_cylinderEnvelopeJet_le I S hS d p
    change ‖((A ^ 2 : ℝ) : ℂ) * cylinderEnvelopeJet I S d p‖ ≤ ‖((A ^ (r + 2) : ℝ) : ℂ) * d p‖
    rw [norm_mul, pow_add, Complex.ofReal_mul, mul_comm (((A ^ r : ℝ) : ℂ)) _, mul_assoc, norm_mul]
    exact mul_le_mul_of_nonneg_left hj (norm_nonneg _)
  have hb := (hW.trans (eLpNorm_cylinderWeightedMode_cut_sub_le n (r + 2) h f))
  calc
    _ ≤ ‖(auxFourierNormalization : ℂ)‖ₑ * modeSourceNorm 0 1 g :=
      evalMode_enorm_le Q θ x fun l => (hgmode l).aestronglyMeasurable
    _ ≤ ‖(auxFourierNormalization : ℂ)‖ₑ *
        (K * eLpNorm (cylinderWeightedMode 2 g) 2 phaseFrequencyMeasure) :=
      mul_le_mul' le_rfl ((le_max_left _ _).trans (hprice 0 hgmode))
    _ ≤ _ := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hb)

end QG.Scalar.Geometry.AuxiliaryPrice
