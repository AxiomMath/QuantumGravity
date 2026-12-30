import QG.Scalar.Integration.Calibration.SelectedScaleFourierMoments

/-! Two-sided moments and the pointwise limit of the selected scalar scale quotient. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Integration

open QG.ScalarModel QG.Canonical.BH QG.Scalar.Geometry
open private physicalEnergy physicalEnergy_continuousOn physicalEnergy_euler
  from QG.Scalar.Geometry.Radial.Evolution.RadialFourierEuler

set_option autoImplicit false

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The physical scalar quotient is measurable in frequency for every scale. -/
theorem continuation_physicalEnergy_dilation_quotient_measurable (A : Continuation g J)
    (t L : ℝ) :
    Measurable (dilationSpectrumQuotient (physicalEnergy (A.y t)) L) := by
  have hE := measurable_of_continuousOn_compl_singleton 0 (physicalEnergy_continuousOn A t)
  have hScaled := hE.comp (continuous_id.const_smul L).measurable
  unfold dilationSpectrumQuotient
  have hScalar : Measurable (fun _ : Space3 => (L - 1)⁻¹) := measurable_const
  exact hScalar.smul ((measurable_const.mul hScaled).sub hE)

/-- Radial differentiability gives the two-sided quotient limit at each nonzero
frequency, and Lebesgue a.e. convergence of measurable quotients gives measurability. -/
theorem continuation_physicalEnergy_dilation_limit (A : Continuation g J) (t : ℝ) :
    ∃ z : Space3 → ℂ, AEStronglyMeasurable z volume ∧
      ∀ k : Space3, k ≠ 0 →
        Tendsto (fun L => dilationSpectrumQuotient (physicalEnergy (A.y t)) L k)
          (𝓝[≠] (1 : ℝ)) (𝓝 (z k)) := by
  obtain ⟨_, _, hEuler⟩ := physicalEnergy_euler A t
  let E := physicalEnergy (A.y t)
  have hPoint (k : Space3) : ∃ z : ℂ, k ≠ 0 →
      Tendsto (fun L => dilationSpectrumQuotient E L k) (𝓝[≠] (1 : ℝ)) (𝓝 z) := by
    by_cases hk : k = 0
    · exact ⟨0, fun h => (h hk).elim⟩
    let r := ‖k‖
    let v := r⁻¹ • k
    have hr : 0 < r := norm_pos_iff.mpr hk
    have hv : ‖v‖ = 1 := norm_smul_inv_norm hk
    have hRay (L : ℝ) : (L * r) • v = L • k := by
      change (L * r) • (r⁻¹ • k) = L • k
      rw [mul_smul, smul_smul r, mul_inv_cancel₀ hr.ne', one_smul]
    obtain ⟨d, hd, _⟩ := (hEuler v hv r hr).2
    have hd' : HasDerivAt (fun u : ℝ => E (u • v)) d (1 * r) := by
      simpa only [one_mul] using hd
    have hLinear : HasDerivAt (fun L : ℝ => L * r) r 1 := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id (1 : ℝ)).mul_const r
    have hRadial : HasDerivAt (fun L : ℝ => E (L • k)) (r • d) 1 := by
      simpa only [Function.comp_def, hRay] using hd'.scomp 1 hLinear
    have hSquare := (hasDerivAt_id (1 : ℝ)).pow 2
    change HasDerivAt (fun L : ℝ => L ^ 2) ((2 : ℝ) * 1 ^ (2 - 1 : ℕ) * 1) 1
      at hSquare
    norm_num at hSquare
    have hOrbit := hSquare.smul hRadial
    refine ⟨r • d + (2 : ℝ) • E k, fun _ => ?_⟩
    have hSlope : slope ((fun L : ℝ => L ^ 2) • (fun L : ℝ => E (L • k))) 1 =
        fun L => dilationSpectrumQuotient E L k := by
      funext L
      change (L - 1)⁻¹ • (L ^ 2 • E (L • k) - (1 : ℝ) ^ 2 • E ((1 : ℝ) • k)) = _
      rw [one_pow, one_smul, one_smul, dilationSpectrumQuotient]
      simp only [Complex.real_smul, Complex.ofReal_pow]
    simpa only [hSlope, one_pow, one_smul] using hOrbit.tendsto_slope
  choose z hz using hPoint
  refine ⟨z, ?_, hz⟩
  exact aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (1 : ℝ))
    (fun L => (continuation_physicalEnergy_dilation_quotient_measurable A t L).aestronglyMeasurable)
    ((Measure.ae_ne volume (0 : Space3)).mono fun k hk => hz k hk)

private theorem dilationSpectrumQuotient_reciprocal (S : Space3 → ℂ) {L : ℝ}
    (hL : 0 < L) (hNe : L ≠ 1) (k : Space3) :
    dilationSpectrumQuotient S L k = L • dilationSpectrumQuotient S L⁻¹ (L • k) := by
  have hLC : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hNeC : (L : ℂ) ≠ 1 := by exact_mod_cast hNe
  have hDenom : (L : ℂ)⁻¹ - 1 = (1 - (L : ℂ)) / (L : ℂ) := by
    field_simp
  simp only [dilationSpectrumQuotient, smul_smul, inv_mul_cancel₀ hL.ne', one_smul,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_sub,
    Complex.ofReal_one, hDenom]
  field_simp [sub_ne_zero.mpr hNeC, sub_ne_zero.mpr hNeC.symm]
  ring

/-- On compact dates the same order of frequency moment bounds both the two-sided
quotients near scale one and their limiting values. -/
theorem continuation_compact_physicalEnergy_dilation_moment_twoSided (A : Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ k : Space3, k ≠ 0 →
      (∀ L ∈ Icc (1 / 2 : ℝ) 2, L ≠ 1 →
        ‖k‖ ^ m * ‖dilationSpectrumQuotient (physicalEnergy (A.y t)) L k‖ ≤ C) ∧
      (∀ z : ℂ, Tendsto (fun L => dilationSpectrumQuotient (physicalEnergy (A.y t)) L k)
        (𝓝[≠] (1 : ℝ)) (𝓝 z) → ‖k‖ ^ m * ‖z‖ ≤ C) := by
  obtain ⟨C, hC, hRight⟩ := continuation_compact_physicalEnergy_dilation_moment A hK m
  refine ⟨2 ^ m * C, by positivity, fun t ht k hk => ?_⟩
  let S := physicalEnergy (A.y t)
  have hTwoSided (L : ℝ) (hI : L ∈ Icc (1 / 2 : ℝ) 2) (hNe : L ≠ 1) :
      ‖k‖ ^ m * ‖dilationSpectrumQuotient S L k‖ ≤ 2 ^ m * C := by
    rcases lt_or_gt_of_ne hNe with hLeft | hLarge
    · have hL : 0 < L := (by norm_num : 0 < (1 / 2 : ℝ)).trans_le hI.1
      have hRec₁ : 1 < L⁻¹ := (one_lt_inv₀ hL).mpr hLeft
      have hRec₂ : L⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hL).mpr (by linarith [hI.1])
      have hScaled := hRight t ht L⁻¹ hRec₁ hRec₂ (L • k) (smul_ne_zero hL.ne' hk)
      have hNorm : ‖k‖ = L⁻¹ * ‖L • k‖ := by
        rw [norm_smul, Real.norm_of_nonneg hL.le, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
      have hFactor : L⁻¹ ^ m * L ≤ 2 ^ m :=
        (mul_le_of_le_one_right (by positivity) hLeft.le).trans
          (pow_le_pow_left₀ (inv_nonneg.mpr hL.le) hRec₂ m)
      rw [dilationSpectrumQuotient_reciprocal S hL hNe, norm_smul, Real.norm_of_nonneg hL.le]
      calc
        ‖k‖ ^ m * (L * ‖dilationSpectrumQuotient S L⁻¹ (L • k)‖) =
            (L⁻¹ ^ m * L) * (‖L • k‖ ^ m * ‖dilationSpectrumQuotient S L⁻¹ (L • k)‖) := by
          conv_lhs => rw [hNorm, mul_pow]
          ring
        _ ≤ (L⁻¹ ^ m * L) * C := mul_le_mul_of_nonneg_left hScaled (by positivity)
        _ ≤ 2 ^ m * C := mul_le_mul_of_nonneg_right hFactor hC
    · exact (hRight t ht L hLarge hI.2 k hk).trans
        (le_mul_of_one_le_left hC (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
  refine ⟨hTwoSided, fun z hz => ?_⟩
  apply le_of_tendsto (hz.norm.const_mul (‖k‖ ^ m))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds
    (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)), self_mem_nhdsWithin]
    with L hI hNe
  exact hTwoSided L hI hNe

end QG.Scalar.Integration
