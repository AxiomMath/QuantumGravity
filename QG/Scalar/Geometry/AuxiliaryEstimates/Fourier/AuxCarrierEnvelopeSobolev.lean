import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderEnvelopeEnergy
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxDevelopedSourceBudget

/-! Sobolev embedding of the rescaled carrier envelope on the Fourier cylinder. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

/-- The weight for the ordinary envelope norm of order twice m, with
only the three spatial derivatives rescaled. -/
def cylinderRescaledMode (ε : ℝ) (m : ℕ) (f : ModeDensity) (p : PhaseFrequency) : ℂ :=
  ((1 + (p.1 : ℝ) ^ 2 + ε ^ 2 * ‖p.2‖ ^ 2) ^ m : ℝ) * f p.1 p.2

theorem cylinderRescaledMode_measurable (ε : ℝ) (m : ℕ) {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) : Measurable (cylinderRescaledMode ε m f) := by
  apply measurable_from_prod_countable_right
  intro l
  exact (show Continuous (fun k : Space3 =>
      (((1 + (l : ℝ) ^ 2 + ε ^ 2 * ‖k‖ ^ 2) ^ m : ℝ) : ℂ)) by fun_prop).measurable.mul (hf l)

private theorem inverseEnvelopeScale_measurePreserving {ε : ℝ} (hε : 0 < ε) :
    MeasurePreserving (fun p : PhaseFrequency => (p.1, ε⁻¹ • p.2)) phaseFrequencyMeasure
      (ENNReal.ofReal (ε ^ 3) • phaseFrequencyMeasure) := by
  refine ⟨measurable_fst.prodMk ((measurable_const_smul ε⁻¹).comp measurable_snd), ?_⟩
  unfold phaseFrequencyMeasure
  change Measure.map (Prod.map id (fun k : Space3 => ε⁻¹ • k)) (Measure.count.prod volume) = _
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_const_smul ε⁻¹), Measure.map_id,
    Measure.map_addHaar_smul volume (inv_ne_zero hε.ne'), finrank_euclideanSpace_fin, inv_pow, inv_inv,
    abs_of_nonneg (pow_nonneg hε.le _), Measure.prod_smul_right]

private theorem rescaledL2_eq {ε : ℝ} (hε : 0 < ε) (m : ℕ) {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) :
    eLpNorm (cylinderWeightedMode m (fun l k => f l (ε⁻¹ • k))) 2 phaseFrequencyMeasure =
      ENNReal.ofReal (ε ^ (3/2 : ℝ)) * eLpNorm (cylinderRescaledMode ε m f) 2 phaseFrequencyMeasure := by
  let F := cylinderRescaledMode ε m f
  let g (p : PhaseFrequency) := (p.1, ε⁻¹ • p.2)
  have he : cylinderWeightedMode m (fun l k => f l (ε⁻¹ • k)) = F ∘ g := by
    funext p
    simp only [cylinderWeightedMode, F, g, Function.comp_apply, cylinderRescaledMode, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hε.le), mul_pow]
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hε.ne', one_pow, one_mul]
  have hF := (cylinderRescaledMode_measurable ε m hf).aestronglyMeasurable (μ := phaseFrequencyMeasure)
  rw [he, eLpNorm_comp_measurePreserving (hF.smul_measure _) (inverseEnvelopeScale_measurePreserving hε),
    eLpNorm_smul_measure_of_ne_top (by norm_num) F _ hF]
  congr 1
  rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hε.le _) (by norm_num),
    ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
  norm_num

private theorem rescaledL1_eq {ε : ℝ} (hε : 0 < ε) {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) :
    modeSourceNorm 0 1 (fun l k => f l (ε⁻¹ • k)) =
      ENNReal.ofReal (ε ^ 3) * modeSourceNorm 0 1 f := by
  have hpres : MeasurePreserving (fun k : Space3 => ε⁻¹ • k) volume
      (ENNReal.ofReal (ε ^ 3) • volume) := by
    refine ⟨measurable_const_smul _, ?_⟩
    rw [Measure.map_addHaar_smul volume (inv_ne_zero hε.ne'), finrank_euclideanSpace_fin, inv_pow,
      inv_inv, abs_of_nonneg (pow_nonneg hε.le _)]
  have hw (u : ModeDensity) (l : ℤ) : weightedMode 0 u l = u l := by
    funext k
    simp [weightedMode, auxModeWeight]
  unfold modeSourceNorm
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro l
  rw [hw, hw]
  have hm := (hf l).aestronglyMeasurable (μ := volume)
  change eLpNorm (f l ∘ fun k => ε⁻¹ • k) 1 volume = _
  rw [eLpNorm_comp_measurePreserving (hm.smul_measure _) hpres,
    eLpNorm_smul_measure_of_ne_top (by norm_num) (f l) _ hm]
  simp

/-- The spatial volume factor in the pointwise bound is ε⁻³⁄².
The angular direction retains the original counting measure. -/
theorem exists_cylinderRescaledL1_bound : ∃ K : ℝ≥0∞, K < ∞ ∧
    ∀ {ε : ℝ}, 0 < ε → ∀ {f : ModeDensity}, (∀ l, Measurable (f l)) →
      modeSourceNorm 0 1 f ≤ K * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) *
        eLpNorm (cylinderRescaledMode ε 2 f) 2 phaseFrequencyMeasure := by
  obtain ⟨K, hK, hBase⟩ := exists_developedSource_cylinderL2_constant
  refine ⟨K, hK, ?_⟩
  intro ε hε f hf
  let J := ENNReal.ofReal (ε ^ 3)
  let R := ENNReal.ofReal (ε ^ (3/2 : ℝ))
  have hR0 : R ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hε _)).ne'
  have hJ0 : J ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hε _)).ne'
  have hJi : J ≠ ∞ := ENNReal.ofReal_ne_top
  have hRJ : R * R = J := by
    dsimp [R, J]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hε.le _), ← Real.rpow_add hε,
      show (3/2 : ℝ) + 3/2 = (3 : ℕ) by norm_num, Real.rpow_natCast]
  have hRe : R⁻¹ = ENNReal.ofReal (ε ^ (-3/2 : ℝ)) := by
    dsimp [R]
    rw [show (-3/2 : ℝ) = -(3/2) by ring, Real.rpow_neg hε.le,
      ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hε _)]
  have h := (le_max_left _ _).trans (hBase 0 (f := fun l k => f l (ε⁻¹ • k))
    (fun l => (hf l).comp (measurable_const_smul _)))
  rw [rescaledL1_eq hε hf, rescaledL2_eq hε 2 hf] at h
  change J * _ ≤ K * (R * _) at h
  have hfac : J⁻¹ * R = R⁻¹ := by
    rw [← hRJ, ENNReal.mul_inv (Or.inl hR0) (Or.inr hR0), mul_assoc,
      ENNReal.inv_mul_cancel hR0 ENNReal.ofReal_ne_top, mul_one]
  calc
    modeSourceNorm 0 1 f = J⁻¹ * (J * modeSourceNorm 0 1 f) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hJ0 hJi, one_mul]
    _ ≤ J⁻¹ * (K * (R * eLpNorm (cylinderRescaledMode ε 2 f) 2 phaseFrequencyMeasure)) :=
      mul_le_mul' le_rfl h
    _ = _ := by rw [← hRe, ← hfac]; ring

/-- The bound applies at every phase and spatial section of the original
carrier, with no price in the modulating frequency. -/
theorem exists_cylinderRescaled_sup_bound : ∃ K : ℝ≥0∞, K < ∞ ∧
    ∀ {ε : ℝ}, 0 < ε → ∀ {f : ModeDensity}, (∀ l, Measurable (f l)) →
      ∀ Q t x, ‖evalMode Q f t x‖ₑ ≤ K * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) *
        eLpNorm (cylinderRescaledMode ε 2 f) 2 phaseFrequencyMeasure := by
  obtain ⟨K, hK, hBound⟩ := exists_cylinderRescaledL1_bound
  refine ⟨‖(auxFourierNormalization : ℂ)‖ₑ * K, ENNReal.mul_lt_top enorm_lt_top hK, ?_⟩
  intro ε hε f hf Q t x
  refine (evalMode_enorm_le (s := 0) Q t x (fun l => (hf l).aestronglyMeasurable)).trans ?_
  simp only [mul_assoc]
  exact mul_le_mul' le_rfl (by simpa only [mul_assoc] using hBound hε hf)


/-- The ordered ordinary envelope derivatives in the rescaled variables. -/
def cylinderEnvelopeDifferentiated (ε : ℝ) {d : ℕ} (I : Fin d → Option Index)
    (f : ModeDensity) : ModeDensity := fun l k =>
  (∏ j, cylinderEnvelopeEnergySymbol ε (I j) (l,k)) * f l k

theorem cylinderEnvelopeDifferentiated_measurable (ε : ℝ) {d : ℕ} (I : Fin d → Option Index)
    {f : ModeDensity} (hf : ∀ l, Measurable (f l)) (l : ℤ) :
    Measurable (cylinderEnvelopeDifferentiated ε I f l) :=
  (Finset.measurable_prod _ fun j _ => (cylinderEnvelopeEnergySymbol_measurable ε (I j)).comp
    (measurable_const.prodMk measurable_id)).mul (hf l)

/-- Four ordinary envelope derivatives pay for taking the pointwise
trace. Thus an order-ten energy pays every derivative through order six. -/
theorem cylinderRescaledMode_derivative_le (ε : ℝ) {d m : ℕ} (hd : 4 + d ≤ 2 * m)
    (I : Fin d → Option Index) {f : ModeDensity} (hf : ∀ l, Measurable (f l)) :
    eLpNorm (cylinderRescaledMode ε 2 (cylinderEnvelopeDifferentiated ε I f)) 2 phaseFrequencyMeasure ≤
      eLpNorm (cylinderRescaledMode ε m f) 2 phaseFrequencyMeasure := by
  refine eLpNorm_mono (cylinderRescaledMode_measurable ε 2
    (cylinderEnvelopeDifferentiated_measurable ε I hf)).aestronglyMeasurable fun p => ?_
  let A := 1 + (p.1 : ℝ) ^ 2 + ε ^ 2 * ‖p.2‖ ^ 2
  have hA : 1 ≤ A := by
    dsimp [A]
    nlinarith [sq_nonneg (p.1 : ℝ), mul_nonneg (sq_nonneg ε) (sq_nonneg ‖p.2‖)]
  have hS :
      ‖(∏ j, cylinderEnvelopeEnergySymbol ε (I j) p) * f p.1 p.2‖ ^ 2 ≤
        A ^ d * ‖f p.1 p.2‖ ^ 2 := by
    rw [← sum_norm_sq_cylinderEnvelopeEnergyJet]
    exact Finset.single_le_sum (f := fun J : Fin d → Option Index =>
      ‖(∏ j, cylinderEnvelopeEnergySymbol ε (J j) p) * f p.1 p.2‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ I)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖(A ^ 2 : ℝ) • cylinderEnvelopeDifferentiated ε I f p.1 p.2‖ ^ 2 ≤
    ‖(A ^ m : ℝ) • f p.1 p.2‖ ^ 2
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hA) _),
    Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hA) _), mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  calc
    _ ≤ A ^ 4 * (A ^ d * ‖f p.1 p.2‖ ^ 2) := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = A ^ (4 + d) * ‖f p.1 p.2‖ ^ 2 := by rw [pow_add, mul_assoc]
    _ ≤ A ^ (m * 2) * ‖f p.1 p.2‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA (by omega)) (sq_nonneg _)

theorem exists_cylinderRescaled_derivative_sup_bound : ∃ K : ℝ≥0∞, K < ∞ ∧
    ∀ {ε : ℝ}, 0 < ε → ∀ {f : ModeDensity}, (∀ l, Measurable (f l)) →
      ∀ {d m : ℕ}, 4 + d ≤ 2 * m → ∀ (I : Fin d → Option Index) Q t x,
        ‖evalMode Q (cylinderEnvelopeDifferentiated ε I f) t x‖ₑ ≤
          K * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) * eLpNorm (cylinderRescaledMode ε m f) 2 phaseFrequencyMeasure := by
  obtain ⟨K, hK, h⟩ := exists_cylinderRescaled_sup_bound
  refine ⟨K, hK, ?_⟩
  intro ε hε f hf d m hd I Q t x
  exact (h hε (cylinderEnvelopeDifferentiated_measurable ε I hf) Q t x).trans
    (mul_le_mul' le_rfl (cylinderRescaledMode_derivative_le ε hd I hf))

end QG.Scalar.Geometry.AuxiliaryPrice
