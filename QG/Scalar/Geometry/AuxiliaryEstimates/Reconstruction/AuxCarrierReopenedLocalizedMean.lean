import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedLocalizedNegative
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedMeanRate
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanSourceBudget
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierJetFourier

/-! Local spatial Plancherel transfers the fixed-phase mean price to the
literal zero harmonic without loss in the translated centre. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private scaledMode_memLp_two from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxPhysicalLp
open private abs_carrierPhaseMean_le from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanSourceBudget
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace
open private cutoff_norm_lt_top from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderLocalizedInitial

private theorem localized_carrierMeanReadout {o : Space3} (β : ContDiffBump o) {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (h₁ : modeSourceNorm 0 1 f < ∞) (x : Space3) :
    carrierMeanReadout (localCarrierMode (carrierBumpFourier β) f) x =
      (β x : ℂ) * carrierMeanReadout f x := by
  rw [← evalMode_carrierMeanMode 0 0, carrierMeanMode_localCarrierMode,
    evalMode_localCarrierMode β (carrierMeanMode_measurable hf)
      ((modeSourceNorm_mean_le 0 1 hf).trans_lt h₁),
    evalMode_carrierMeanMode]

private theorem eLpNorm_carrierMeanReadout_eq {f : ModeDensity}
    (h₁ : Integrable (f 0)) (h₂ : MemLp (f 0) 2 volume) :
    eLpNorm (carrierMeanReadout f) 2 volume = eLpNorm (f 0) 2 volume := by
  have h := (scaledMode_memLp_two 0 0 0 h₁ h₂).2
  have e : (fun x => (auxFourierNormalization : ℂ) * auxFourierMode 0 f 0 x 0) =
      carrierMeanReadout f := by
    funext x
    rw [auxFourierMode_eq_phase_mul, carrierMeanReadout]
    simp [cis]
  exact e ▸ h

private theorem eLpNorm_of_mean_support {f : ModeDensity} (hf : ∀ l, Measurable (f l))
    (h₁ : modeSourceNorm 0 1 f < ∞) (h₂ : modeSourceNorm 0 2 f < ∞)
    {o : Space3} {r L : ℝ} (hL : 0 ≤ L)
    (hBound : ∀ x, ‖carrierMeanReadout f x‖ ≤ L)
    (hSupport : ∀ x ∉ closedBall o r, carrierMeanReadout f x = 0) :
    eLpNorm (f 0) 2 volume ≤
      ENNReal.ofReal L * (volume (closedBall (0 : Space3) r)) ^ (1/2 : ℝ) := by
  obtain ⟨hI,_⟩ := modeSourceNorm_L1_integrable (fun l => (hf l).aestronglyMeasurable) h₁
  have hL₂ : MemLp (f 0) 2 volume := by
    have h := (ENNReal.le_tsum (f := fun l => eLpNorm (weightedMode 0 f l) 2 volume)
      (0 : ℤ)).trans_lt h₂
    have he : weightedMode 0 f 0 = f 0 := by funext k; simp [weightedMode, auxModeWeight]
    rw [he] at h
    exact h
  rw [← eLpNorm_carrierMeanReadout_eq (hI 0) hL₂]
  let D := closedBall o r
  refine (eLpNorm_mono (g := D.indicator fun _ => (L : ℂ))
    (continuous_carrierMeanReadout (hI 0)).aestronglyMeasurable fun x => ?_).trans_eq ?_
  · by_cases hx : x ∈ D
    · rw [indicator_of_mem hx, Complex.norm_real, Real.norm_of_nonneg hL]
      exact hBound x
    · rw [indicator_of_notMem hx, hSupport x hx]
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall.nullMeasurableSet,
      eLpNorm_const' (L : ℂ) (by norm_num) ENNReal.ofNat_ne_top, Measure.restrict_apply_univ,
      ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hL,
      (volume : Measure Space3).addHaar_closedBall_center o]
    norm_num

/-- The spatial L² norm of the localized zero harmonic is bounded by
the physical sup norm of the mean and the volume of the fixed support
ball. The proof works for the rate before the Galerkin cut. -/
theorem eLpNorm_localized_carrierMean_le {o : Space3} (β : ContDiffBump o) {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (h₁ : modeSourceNorm 0 1 f < ∞)
    (h₂ : modeSourceNorm 0 2 f < ∞) {L : ℝ} (hL : 0 ≤ L)
    (hMean : ∀ x, ‖carrierMeanReadout f x‖ ≤ L) :
    eLpNorm (localCarrierMode (carrierBumpFourier β) f 0) 2 volume ≤
      ENNReal.ofReal L * (volume (closedBall (0 : Space3) β.rOut)) ^ (1/2 : ℝ) := by
  let G := localCarrierMode (carrierBumpFourier β) f
  let χ := carrierBumpFourier β
  have hχ := χ.continuous.measurable
  have hG := localCarrierMode_measurable hχ hf
  have H (p : ℝ≥0∞) (hp : p = 1 ∨ p = 2) (h : modeSourceNorm 0 p f < ∞) :
      modeSourceNorm 0 p G < ∞ :=
    (localCarrierMode_L1_right hp hχ hf).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top)
        (ENNReal.mul_lt_top (cutoff_norm_lt_top β 0 1) h))
  refine eLpNorm_of_mean_support hG (H 1 (Or.inl rfl) h₁) (H 2 (Or.inr rfl) h₂) (o := o) hL ?_ ?_
  · intro x
    rw [show carrierMeanReadout G x = _ from localized_carrierMeanReadout β hf h₁ x,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg β.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) β.le_one).trans (hMean x)
  · intro x hx
    have hβ : β x = 0 := β.zero_of_le_dist (le_of_lt (lt_of_not_ge hx))
    rw [show carrierMeanReadout G x = _ from localized_carrierMeanReadout β hf h₁ x]
    simp [hβ]

open private eLpNorm_two_sq_lintegral from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierJetFourier

private theorem eLpNorm_of_carrier_zero {F : PhaseFrequency → ℂ} (hF : Measurable F)
    (hZero : ∀ p, p.1 ≠ 0 → F p = 0) :
    eLpNorm F 2 phaseFrequencyMeasure = eLpNorm (fun x : Space3 => F (0,x)) 2 volume := by
  have hf : Measurable (fun x : Space3 => F (0,x)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  apply le_antisymm <;> apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  all_goals
    rw [ENNReal.rpow_two, ENNReal.rpow_two,
      eLpNorm_two_sq_lintegral _ hF.aestronglyMeasurable,
      eLpNorm_two_sq_lintegral _ hf.aestronglyMeasurable, phaseFrequencyMeasure,
      lintegral_prod _ ((hF.norm.pow_const 2).ennreal_ofReal).aemeasurable, lintegral_count,
      tsum_eq_single 0 (fun l hl => by simp [fun y : Space3 => hZero (l, y) hl])]

private theorem divided_zero_orderTen_weight_le (ε : ℝ) (k : Space3) :
    (1 + ε ^ 2 * ‖k‖ ^ 2) ^ 5 / ScalarModel.bracket k ≤
      32 + 32 * ε ^ 10 * ScalarModel.bracket k ^ 9 := by
  let b := ScalarModel.bracket k
  let u := ε ^ 2 * ‖k‖ ^ 2
  have hb : 0 < b := QG.Geometry.bracket_pos _
  have hb₁ : 1 ≤ b := QG.Geometry.one_le_bracket _
  have h₁ : (1 + u) ^ 5 ≤ 32 + 32 * (ε ^ 2 * b ^ 2) ^ 5 := by
    rcases le_total u 1 with hu | hu
    · have h := pow_le_pow_left₀ (show 0 ≤ 1 + u by dsimp [u]; positivity)
        (show 1 + u ≤ 2 by linarith only [hu]) 5
      norm_num at h
      exact h.trans (le_add_of_nonneg_right (by positivity))
    · have hu' : u ≤ ε ^ 2 * b ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg ε)
        rw [show b ^ 2 = 1 + ‖k‖ ^ 2 from QG.Geometry.bracket_sq k]
        linarith
      calc
        _ ≤ (2 * (ε ^ 2 * b ^ 2)) ^ 5 := by
          apply pow_le_pow_left₀ (by dsimp [u]; positivity)
          linarith only [hu, hu']
        _ ≤ _ := by rw [mul_pow]; norm_num
  have h₂ : 32 + 32 * (ε ^ 2 * b ^ 2) ^ 5 ≤
      (32 + 32 * ε ^ 10 * b ^ 9) * b := by
    calc
      _ = 32 + 32 * ε ^ 10 * b ^ 10 := by ring
      _ ≤ _ := by
        rw [add_mul, mul_assoc (32 * ε ^ 10), ← pow_succ]
        exact add_le_add (le_mul_of_one_le_right (show (0 : ℝ) ≤ 32 by norm_num) hb₁) le_rfl
  exact (div_le_iff₀ hb).mpr (h₁.trans h₂)

/-- For the order-ten homogeneous sine term the localized zero harmonic
splits into an unweighted spatial price and a rescaled order-nine
spatial price. The latter comes from the one derivative gained by
division and retains the factor ε to the tenth power. -/
theorem eLpNorm_carrierDividedRescaledMean_orderTen_le (Q ε : ℝ)
    {f : ModeDensity} (hf : ∀ l, Measurable (f l)) :
    eLpNorm (cylinderRescaledMode ε 5 (carrierDividedMode Q (carrierMeanMode f))) 2 phaseFrequencyMeasure ≤
      32 * eLpNorm (f 0) 2 volume +
        ENNReal.ofReal (32 * ε ^ 10) * eLpNorm (weightedMode 9 f 0) 2 volume := by
  let F := cylinderRescaledMode ε 5 (carrierDividedMode Q (carrierMeanMode f))
  have hF : Measurable F := cylinderRescaledMode_measurable ε 5
    (carrierDividedMode_measurable Q (carrierMeanMode_measurable hf))
  have hAtZero : ∀ p, p.1 ≠ 0 → F p = 0 := by
    intro p hp
    simp [F, cylinderRescaledMode, carrierDividedMode, carrierMeanMode, hp]
  rw [eLpNorm_of_carrier_zero hF hAtZero]
  let A : Space3 → ℂ := (32 : ℝ) • f 0
  let B : Space3 → ℂ := (32 * ε ^ 10 : ℝ) • weightedMode 9 f 0
  have hA : eLpNorm A 2 volume = 32 * eLpNorm (f 0) 2 volume := by
    rw [eLpNorm_const_smul, ← ofReal_norm]
    norm_num
  have hB : eLpNorm B 2 volume =
      ENNReal.ofReal (32 * ε ^ 10) * eLpNorm (weightedMode 9 f 0) 2 volume := by
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
  rw [← hA, ← hB]
  refine (eLpNorm_mono (g := A + B) (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    fun k => ?_).trans (eLpNorm_add_le (by norm_num))
  have hk : 0 < ScalarModel.bracket k := QG.Geometry.bracket_pos _
  have hsf : shiftedFrequency Q 0 k = k := by simp [shiftedFrequency]
  have hSrc : F (0,k) =
      ((((1 + ε ^ 2 * ‖k‖ ^ 2) ^ 5 / ScalarModel.bracket k : ℝ)) : ℂ) * f 0 k := by
    simp [F, cylinderRescaledMode, carrierDividedMode, carrierMeanMode, hsf, div_eq_mul_inv, mul_assoc]
  change ‖F (0,k)‖ ≤ ‖(A + B) k‖
  rw [hSrc, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (show 0 ≤ (1 + ε ^ 2 * ‖k‖ ^ 2) ^ 5 / ScalarModel.bracket k from by positivity)]
  have he : (A + B) k =
      ((32 + 32 * ε ^ 10 * ScalarModel.bracket k ^ 9 : ℝ) : ℂ) * f 0 k := by
    simp only [A, B, Pi.add_apply, Pi.smul_apply, Complex.real_smul, weightedMode, auxModeWeight,
      Int.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_one, one_mul]
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (divided_zero_orderTen_weight_le ε k) (norm_nonneg (f 0 k))

/-- The zero harmonic of the reopened time row reads the actual phase mean
of the reinitialized physical first derivative. -/
theorem CarrierReopenedFourierEntrance.timeMean_readout {c : Constants}
    {Q t τ : ℝ} {v : CarrierData} {Z : ℝ → Development} {a : ℝ → Aux} {B W : ℝ≥0∞}
    (E : CarrierReopenedFourierEntrance c Q t τ v Z a B W) (hW : W < ∞)
    (j : ReducedComponent) (x : Space3) :
    carrierMeanReadout (E.rate (0,j)) x =
      (carrierPhaseMean (2 * Real.pi)
        (fun θ => d4 (carrierField (E.extension θ) j) 0 (τ,x)) : ℂ) := by
  let f := E.rate (0,j)
  have hreal : evalMode 0 (carrierMeanMode f) 0 x = ((evalMode 0 (carrierMeanMode f) 0 x).re : ℂ) :=
    evalMode_eq_ofReal_re (by
      intro l
      by_cases hl : l = 0
      · subst l
        simpa only [carrierMeanMode, neg_zero, ite_true] using E.rate_reality (0,j) 0
      · have hn : -l ≠ 0 := neg_ne_zero.mpr hl
        simp [carrierMeanMode, hl, hn]) 0 x
  rw [evalMode_carrierMeanMode] at hreal
  change carrierMeanReadout f x = _
  rw [hreal, E.mean_rate_readout hW (0,j) x]

/-- Physical control of the zero harmonic of the exact reopened time
row. The sharp entrance bound can be used as the cap L, or a direct
cap on the physical phase average can be used in the preceding lemma. -/
theorem CarrierReopenedFourierEntrance.localized_timeMean_L2 {o : Space3} (β : ContDiffBump o)
    {c : Constants} {Q t τ : ℝ} {v : CarrierData} {Z : ℝ → Development} {a : ℝ → Aux}
    {B W : ℝ≥0∞} (E : CarrierReopenedFourierEntrance c Q t τ v Z a B W)
    (hW : W < ∞) (j : ReducedComponent) {L : ℝ} (hL : 0 ≤ L)
    (hRate : ∀ θ x, |d4 (carrierField (E.extension θ) j) 0 (τ,x)| ≤ L) :
    eLpNorm (localCarrierMode (carrierBumpFourier β) (E.rate (0,j)) 0) 2 volume ≤
      ENNReal.ofReal L * (volume (closedBall (0 : Space3) β.rOut)) ^ (1/2 : ℝ) := by
  let f := E.rate (0,j)
  have hf := E.rate_measurable (0,j)
  have h₁ : modeSourceNorm 0 1 f < ∞ :=
    (modeSourceNorm_order_mono (by decide : 0 ≤ 20) 1 f).trans_lt
      ((E.rate_bound (0,j) 1 (Or.inl rfl)).trans_lt hW)
  have h₂ : modeSourceNorm 0 2 f < ∞ :=
    (modeSourceNorm_order_mono (by decide : 0 ≤ 20) 2 f).trans_lt
      ((E.rate_bound (0,j) 2 (Or.inr rfl)).trans_lt hW)
  apply eLpNorm_localized_carrierMean_le β hf h₁ h₂ hL
  intro x
  rw [E.timeMean_readout hW j x, Complex.norm_real, Real.norm_eq_abs]
  apply abs_carrierPhaseMean_le (by positivity)
  intro θ _
  exact hRate θ x

end QG.Scalar.Geometry.AuxiliaryPrice
