import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstFlightCommutedCoefficient

/-! Ordinary Fourier L¹ control of the actual normalized coefficient tails. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private eLpNorm_cylinderMode_L1_eq from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private cylinderWeight_le_auxModeWeight from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxDevelopedSourceBudget
open private formalTaylorTail_lt_top from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCoefficientSeries

private theorem weightedMode_measurable_strong (m : ℕ) {f : ModeDensity} {l : ℤ}
    (hf : Measurable (f l)) : Measurable (weightedMode m f l) :=
  (Complex.continuous_ofReal.comp (by unfold auxModeWeight ScalarModel.bracket; fun_prop)).measurable.mul hf

private theorem modeSourceNorm_one_eq_cylinderIntegral (m : ℕ) {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) :
    eLpNorm (fun p : PhaseFrequency => weightedMode m f p.1 p.2) 1 phaseFrequencyMeasure =
      modeSourceNorm m 1 f := by
  have hm (l : ℤ) := weightedMode_measurable_strong m (hf l)
  rw [eLpNorm_one_eq_lintegral_enorm (measurable_from_prod_countable_right hm).aestronglyMeasurable,
    phaseFrequencyMeasure, lintegral_prod _ (measurable_from_prod_countable_right hm).enorm.aemeasurable,
    lintegral_count]
  unfold modeSourceNorm
  exact tsum_congr fun l => (eLpNorm_one_eq_lintegral_enorm (hm l).aestronglyMeasurable).symm

theorem eLpNorm_rescaled_L1_le_modeSourceNorm {ε : ℝ} (hε : |ε| ≤ 1)
    (m : ℕ) {f : ModeDensity} (hf : ∀ l, Measurable (f l)) :
    eLpNorm (cylinderRescaledMode ε m f) 1 phaseFrequencyMeasure ≤ modeSourceNorm (2*m) 1 f := by
  rw [← modeSourceNorm_one_eq_cylinderIntegral (2*m) hf]
  refine eLpNorm_mono (cylinderRescaledMode_measurable ε m hf).aestronglyMeasurable fun p => ?_
  rw [norm_weightedMode]
  let B := 1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hε₂ : ε^2 ≤ 1 := by
    rw [← sq_abs]
    simpa using pow_le_pow_left₀ (abs_nonneg ε) hε 2
  have hW : B ≤ 1+(p.1 : ℝ)^2+‖p.2‖^2 := by
    dsimp only [B]
    exact add_le_add_right (mul_le_of_le_one_left (sq_nonneg ‖p.2‖) hε₂) _
  simp only [cylinderRescaledMode,norm_mul,Complex.norm_real]
  change ‖B^m‖ * ‖f p.1 p.2‖ ≤ _
  rw [Real.norm_of_nonneg (pow_nonneg hB _)]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hB hW m).trans
    (cylinderWeight_le_auxModeWeight m p.1 p.2)) (norm_nonneg _)

theorem modeSourceNorm_one_le_cylinderWeighted (m : ℕ) {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) :
    modeSourceNorm m 1 f ≤ eLpNorm (cylinderWeightedMode m f) 1 phaseFrequencyMeasure := by
  rw [← modeSourceNorm_one_eq_cylinderIntegral m hf]
  refine eLpNorm_mono (measurable_from_prod_countable_right (fun l => weightedMode_measurable_strong m (hf l))).aestronglyMeasurable fun p => ?_
  let W : ℝ := 1 + (p.1 : ℝ)^2 + ‖p.2‖^2
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hl : Real.sqrt (1+(p.1 : ℝ)^2) ≤ Real.sqrt W :=
    Real.sqrt_le_sqrt (by dsimp [W]; linarith [sq_nonneg ‖p.2‖])
  have hk : ScalarModel.bracket p.2 ≤ Real.sqrt W := by
    apply (Real.le_sqrt (QG.Geometry.bracket_pos _).le hW).2
    rw [QG.Geometry.bracket_sq]
    dsimp [W]
    linarith [sq_nonneg (p.1 : ℝ)]
  have hBase : Real.sqrt (1+(p.1 : ℝ)^2) * ScalarModel.bracket p.2 ≤ W := by
    refine (mul_le_mul hl hk (QG.Geometry.bracket_pos _).le (Real.sqrt_nonneg _)).trans_eq ?_
    rw [← pow_two, Real.sq_sqrt hW]
  rw [norm_weightedMode]
  simp only [cylinderWeightedMode, norm_mul, Complex.norm_real]
  change auxModeWeight m p.1 p.2 * ‖f p.1 p.2‖ ≤ ‖W^m‖ * ‖f p.1 p.2‖
  rw [Real.norm_of_nonneg (pow_nonneg hW _)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (mul_nonneg (Real.sqrt_nonneg _) (QG.Geometry.bracket_pos _).le) hBase m) (norm_nonneg _)

theorem exists_normalizedCoefficient_weighted_L1 {c : Constants}
    (P : ReducedTaylorData c) (q : ReducedCoefficient) (s m : ℕ) :
    ∃ δ K : ℝ≥0∞, 0 < δ ∧ K < ∞ ∧
    ∀ (Z : ReducedComponent → HarmonicLp 1) {h : ℝ≥0∞}, h ≤ δ →
      P.Fits s Z →
      (∀ j, modeSourceNorm m 1 (sourceDensity s (Z j)) ≤ h) →
      modeSourceNorm m 1 (fun l k =>
        normalizedCylinderCoefficient s (coefficientTail P s Z q) (l,k)) ≤ K*h := by
  let p := P.series q
  let r := P.inner q
  let N : ℝ≥0∞ := (Fintype.card ReducedComponent : ℝ≥0∞)
  let C : ℝ≥0∞ := ‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((2 : ℝ)^m)
  let J := ∑' d : ℕ, ‖p (d+1)‖ₑ * (r : ℝ≥0∞)^d
  have hrp : (r : ℝ≥0∞) < p.radius := (P.inner_lt q).trans_le (P.hasSeries q).r_le
  have hr : 0 < r := P.inner_pos q
  have hJ : J < ∞ := formalTaylorTail_lt_top p hr hrp
  have hC : C < ∞ := ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top
  have hN : N < ∞ := ENNReal.natCast_lt_top _
  let T := max 1 (C*N)
  have hT : T < ∞ := max_lt ENNReal.one_lt_top (ENNReal.mul_lt_top hC hN)
  have hT₀ : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  have hr₀ : 0 < (r : ℝ≥0∞) := by exact_mod_cast hr
  refine ⟨(r : ℝ≥0∞)/T, ‖(auxFourierNormalization : ℂ)‖ₑ * (N*J),
    ENNReal.div_pos hr₀.ne' hT.ne, ENNReal.mul_lt_top enorm_lt_top (ENNReal.mul_lt_top hN hJ), ?_⟩
  intro Z h hh hFit hZ
  let F (j : ReducedComponent) := sourceDensity s (Z j)
  let b := coefficientTail P s Z q
  have hsmall : C * (N*h) ≤ (r : ℝ≥0∞) := by
    rw [← mul_assoc, mul_comm (C*N) h]
    exact (mul_le_mul_right (le_max_right 1 _) h).trans
      ((ENNReal.le_div_iff_mul_le (Or.inl hT₀.ne') (Or.inl hT.ne)).mp hh)
  have hb : ∀ l, sourceDensity s b l =ᵐ[volume]
      modeTaylorSeries (coordinateTaylorCoefficient p) F l :=
    (sourceTaylorSum_smooth_and_density s p Z hr hrp (hFit q)).2
  have hNorm : modeSourceNorm m 1 (sourceDensity s b) ≤ N*h*J := by
    rw [modeSourceNorm_congr_ae hb]
    exact (modeTaylorSeries_L1 m _ (fun j => sourceDensity_measurable s (Z j))).trans
      (modeTaylorMajorant_bound m _ _ hZ (fun d w => coordinateTaylorCoefficient_bound p ⟨d,w⟩) hsmall)
  rw [modeSourceNorm_congr_ae (cylinder_ae_section (normalizedCylinderCoefficient_ae s b)),
    modeSourceNorm_const_mul]
  change ‖(auxFourierNormalization : ℂ)‖ₑ * modeSourceNorm m 1 (sourceDensity s b) ≤ _
  exact (mul_le_mul_right hNorm ‖(auxFourierNormalization : ℂ)‖ₑ).trans_eq (by ac_rfl)

end QG.Scalar.Geometry.AuxiliaryPrice
