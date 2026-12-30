import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierSelectedOfferScalar
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedSharpIncrement

/-! The ordinary Fourier configuration readout retained at the physical offer. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace
open private hasDerivAt_evalMode_re_le from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedSharpIncrement

/-- Keep every reduced component of the same uncut affine configuration.
This is the original L¹ entrance plus the ordinary developed increment. -/
theorem carrierUncut_offerConfigurationMode {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
    {Q ρ t : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
    (U : CarrierUncutEvolution c P M Q ρ a v₀) (ht : t + 1 ∈ Icc (-ρ) ρ)
    {J : ℝ≥0∞} (hJ : ∀ s f, (∀ l, Measurable (f l)) →
      max (modeSourceNorm s 1 f) (modeSourceNorm s 2 f) ≤
        J * eLpNorm (cylinderWeightedMode (s+2) f) 2 phaseFrequencyMeasure)
    (j : ReducedComponent) {A I : ℝ≥0∞}
    (ha : ModeConjugateSymmetric (sourceDensity 2 (a j)))
    (hA : modeSourceNorm 20 1 (sourceDensity 2 (a j)) ≤ A)
    (hI : eLpNorm (cylinderWeightedMode 22 (fun l ξ => U.state (t+1) (.inl j) (l,ξ)))
      2 phaseFrequencyMeasure ≤ I) :
    ∃ f : ModeDensity, (∀ l, Measurable (f l)) ∧ modeSourceNorm 20 1 f ≤ A + J * I ∧
      ∀ θ x, evalMode Q f θ x = (U.configurationField θ j (t+1,x) : ℂ) := by
  let f := sourceDensity 2 (a j + U.increment (t+1) j)
  let inc : ModeDensity := fun l ξ => U.state (t+1) (.inl j) (l,ξ)
  have hm (l : ℤ) : Measurable (inc l) :=
    (Lp.stronglyMeasurable (U.state (t+1) (.inl j))).measurable.comp (measurable_const.prodMk measurable_id)
  have he (l : ℤ) : f l =ᵐ[volume] (sourceDensity 2 (a j) + inc) l := by
    refine (sourceDensity_add 2 _ _ l).trans ?_
    filter_upwards [U.increment_density (t+1) ht j l] with ξ hξ
    simp only [Pi.add_apply, inc, hξ]
  refine ⟨f, sourceDensity_measurable 2 _, ?_, fun θ x => ?_⟩
  · rw [modeSourceNorm_congr_ae he]
    exact (modeSourceNorm_add_le 20 le_rfl _ _).trans
      (add_le_add hA (((le_max_left _ _).trans (hJ 20 inc hm)).trans (mul_le_mul_right hI J)))
  · change evalMode Q f θ x = ((evalMode Q f θ x).re : ℂ)
    rw [U.configuration_readout ht j θ x, evalMode_eq_ofReal_re ha θ x,
      evalMode_eq_ofReal_re ((cylinderRealityReflection_eq_iff _).mp (U.real (t+1) ht (.inl j))) θ x]
    simp


/-- Ordinary Fourier representatives of the configuration on the old
physical offer, with a common quadratic scale price. -/
def CarrierDevelopedOfferConfiguration (Q S η : ℝ) (J : ℝ≥0∞)
    (Z : ℝ → Development) (t : ℝ) : Prop :=
  ∀ j : ReducedComponent, ∃ f : ModeDensity, (∀ l, Measurable (f l)) ∧
    modeSourceNorm 20 1 f ≤ carrierOfferValueBudget J S η ∧
    ∀ θ x, evalMode Q f θ x = (carrierField (Z θ) j (t,x) : ℂ)

/-- The phase derivative of the old physical configuration on this
offer is uniformly bounded as the quadratic Fourier price tends to zero. -/
theorem eventually_carrierOffer_configuration_angular {J : ℝ≥0∞}
    (hJ : J < ∞) {η : ℝ} (hη : η < 1) :
    ∀ᶠ S : ℝ in atTop, ∀ {Q t : ℝ} {Z : ℝ → Development},
      CarrierDevelopedOfferConfiguration Q S η J Z t → ∀ θ x,
        ∃ D : ReducedComponent → ℝ,
          HasDerivAt (fun φ j => carrierField (Z φ) j (t,x)) D θ ∧ ‖D‖ ≤ 1 := by
  have hμ := tendsto_carrierOffer_quadratic hη
  let K := ‖(auxFourierNormalization : ℂ)‖ * J.toReal
  have hK : Tendsto (fun S : ℝ => K * (S ^ η * weakScale S ^ 2)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hμ.const_mul K
  filter_upwards [hK.eventually_le_const (show (0 : ℝ) < 1 by norm_num), eventually_gt_atTop (0 : ℝ)]
    with S hSmall hS
  intro Q t Z hConfig θ x
  have h (j : ReducedComponent) : ∃ d,
      HasDerivAt (fun φ => carrierField (Z φ) j (t,x)) d θ ∧ |d| ≤ 1 := by
    obtain ⟨f,hf,hB,hRead⟩ := hConfig j
    obtain ⟨d,hd,hPrice⟩ := hasDerivAt_evalMode_re_le (Q := Q) (θ := θ) (x := x) (s := 20)
      (by decide) hf hB (ENNReal.mul_lt_top hJ ENNReal.ofReal_lt_top)
    have hEq : (fun φ => (evalMode Q f φ x).re) = fun φ => carrierField (Z φ) j (t,x) :=
      funext fun φ => by rw [hRead,Complex.ofReal_re]
    rw [hEq] at hd
    have hN : 0 ≤ S ^ η * weakScale S ^ 2 :=
      mul_nonneg (Real.rpow_nonneg hS.le _) (sq_nonneg _)
    have hB' : (‖(auxFourierNormalization : ℂ)‖ₑ * carrierOfferValueBudget J S η).toReal =
        K * (S ^ η * weakScale S ^ 2) := by
      rw [carrierOfferValueBudget, ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_enorm,
        ENNReal.toReal_ofReal hN]
      exact (mul_assoc _ _ _).symm
    exact ⟨d,hd,hPrice.trans (hB'.trans_le hSmall)⟩
  choose d hd hBound using h
  exact ⟨d,hasDerivAt_pi.mpr hd,(pi_norm_le_iff_of_nonneg zero_le_one).mpr
    fun j => by simpa only [Real.norm_eq_abs] using hBound j⟩

end QG.Scalar.Geometry.AuxiliaryPrice
