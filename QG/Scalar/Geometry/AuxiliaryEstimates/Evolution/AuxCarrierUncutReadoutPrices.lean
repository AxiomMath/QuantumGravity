import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderGradientConvergence
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderStrongL1
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderUncutSources
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderL1Readout
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierOrderTenCompressedMean
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedConfigurationReadout

/-! Physical pointwise prices on the same uncut carrier and the same dates. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private reachedConfigurationReadout_add from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedConfigurationReadout
open private cylinderL1_readout_measurable cylinderL1_readout_modeNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderL1Readout
open private carrierRescaledNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierRescaledNorm_order_mono_density from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierOrderTenCharacteristicDefect
open private eLpNorm_weightedCylinder_mono from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderGradientConvergence

local notation "W[" s "]" => fun v : CylinderL2 => cylinderWeightedMode s (fun l k => v (l,k))

private def zeroAngularSet : Set PhaseFrequency := {p | p.1 = 0}

private theorem measurableSet_zeroAngularSet : MeasurableSet zeroAngularSet :=
  measurableSet_eq_fun measurable_fst measurable_const

private def zeroAngularL1 (a : CylinderL1) : CylinderL1 :=
  ((Lp.memLp a).indicator measurableSet_zeroAngularSet.nullMeasurableSet).toLp (zeroAngularSet.indicator (⇑a))

private theorem zeroAngularL1_ae (a : CylinderL1) :
    ⇑(zeroAngularL1 a) =ᵐ[phaseFrequencyMeasure] zeroAngularSet.indicator (⇑a) :=
  MemLp.coeFn_toLp _

private theorem continuous_zeroAngularL1 : Continuous zeroAngularL1 := by
  apply (LipschitzWith.of_dist_le_mul (K := 1) fun a b => ?_).continuous
  have he : ⇑(zeroAngularL1 a - zeroAngularL1 b) =ᵐ[phaseFrequencyMeasure]
      zeroAngularSet.indicator (⇑(a-b)) := by
    filter_upwards [Lp.coeFn_sub (zeroAngularL1 a) (zeroAngularL1 b),
      Lp.coeFn_sub a b, zeroAngularL1_ae a, zeroAngularL1_ae b] with p hab hsub ha hb
    rw [hab, Pi.sub_apply, ha, hb]
    by_cases hp : p ∈ zeroAngularSet
    · simp only [indicator_of_mem hp,hsub,Pi.sub_apply]
    · simp only [indicator_of_notMem hp,sub_self]
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  exact ENNReal.toReal_mono (Lp.memLp (a-b)).eLpNorm_ne_top (by
    rw [eLpNorm_congr_ae he]
    exact eLpNorm_indicator_le _ measurableSet_zeroAngularSet.nullMeasurableSet)

private theorem cylinderL1Readout_zeroAngular (a : CylinderL1) (x : Space3) :
    cylinderL1Readout 0 0 x (zeroAngularL1 a) = carrierMeanReadout (fun l k => a (l,k)) x := by
  rw [cylinderL1Readout_apply, ← evalMode_carrierMeanMode 0 0 _ x]
  apply evalMode_congr_ae _ _ _
  intro l
  refine (cylinder_ae_section (zeroAngularL1_ae a) l).mono fun k hk => ?_
  by_cases hl : l = 0 <;> simpa [carrierMeanMode,zeroAngularSet,hl] using hk

private theorem tendsto_physicalReadouts_of_uniform {T : Set ℝ}
    {v : ℕ → ℝ → CylinderL2} {V : ℝ → CylinderL2}
    (hv : TendstoUniformlyOn v V atTop T) {A : ℝ≥0∞} (hA : A < ∞)
    (hHigh : ∀ᶠ n in atTop, ∀ t ∈ T, eLpNorm (W[2] (v n t)) 2 phaseFrequencyMeasure ≤ A)
    (t : ℝ) (ht : t ∈ T) :
    (∀ Q θ x, Tendsto (fun n => evalMode Q (fun l k => v n t (l,k)) θ x) atTop
      (𝓝 (evalMode Q (fun l k => V t (l,k)) θ x))) ∧
    (∀ x, Tendsto (fun n => carrierMeanReadout (fun l k => v n t (l,k)) x) atTop
      (𝓝 (carrierMeanReadout (fun l k => V t (l,k)) x))) ∧
    modeSourceNorm 0 1 (fun l k => V t (l,k)) < ∞ := by
  obtain ⟨v₁,V₁,hv₁,hV₁,hLim⟩ := exists_cylinderL1_of_tendstoUniformlyOn hv hA hHigh
  have hV := hV₁ t ht
  have hLim := hLim.tendsto_at ht
  refine ⟨?_,?_,?_⟩
  · intro Q θ x
    have hh := ((cylinderL1Readout Q θ x).continuous.tendsto (V₁ t)).comp hLim
    rw [cylinderL1Readout_apply, evalMode_congr_ae Q θ x (cylinder_ae_section hV)] at hh
    apply hh.congr'
    filter_upwards [hv₁] with n hn
    rw [Function.comp_apply, cylinderL1Readout_apply, evalMode_congr_ae Q θ x (cylinder_ae_section (hn t ht))]
  · intro x
    have hh := ((cylinderL1Readout 0 0 x).continuous.tendsto (zeroAngularL1 (V₁ t))).comp
      ((continuous_zeroAngularL1.tendsto (V₁ t)).comp hLim)
    rw [cylinderL1Readout_zeroAngular,
      carrierMeanReadout_congr (g := fun l k => V t (l,k)) (cylinder_ae_section hV 0)] at hh
    apply hh.congr'
    filter_upwards [hv₁] with n hn
    rw [Function.comp_apply,Function.comp_apply,cylinderL1Readout_zeroAngular,
      carrierMeanReadout_congr (g := fun l k => v n t (l,k)) (cylinder_ae_section (hn t ht) 0)]
  · rw [← modeSourceNorm_congr_ae (cylinder_ae_section hV), cylinderL1_readout_modeNorm]
    exact enorm_lt_top

/-- The uncut physical configuration is the original entrance plus the
strong limit of the developed increment. -/
def uncutConfigurationReadout (s : ℕ) (Q θ : ℝ) (x : Space3)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent) : ℝ :=
  (evalMode Q (sourceDensity s (a j)) θ x).re + (evalMode Q (fun l k => u (.inl j) (l,k)) θ x).re

theorem norm_uncutConfigurationReadout_le_of_uniform {T : Set ℝ}
    {u : ℕ → ℝ → CylinderReducedState} {U : ℝ → CylinderReducedState}
    (hu : TendstoUniformlyOn u U atTop T) (s : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1)
    {A : ℝ≥0∞} (hA : A < ∞)
    (hHigh : ∀ᶠ n in atTop, ∀ t ∈ T, ∀ j, eLpNorm (W[2] (u n t (.inl j))) 2 phaseFrequencyMeasure ≤ A)
    (hCut : ∀ᶠ n in atTop, ∀ t ∈ T, ∀ j, cylinderCut n (u n t (.inl j)) = u n t (.inl j))
    {Zmax : ℝ} (hZmax : 0 ≤ Zmax)
    (hCap : ∀ᶠ n in atTop, ∀ t ∈ T, ∀ θ x, ‖reachedConfigurationReadout s n Q θ x a (u n t)‖ ≤ Zmax) :
    ∀ t ∈ T, ∀ θ x, ‖uncutConfigurationReadout s Q θ x a (U t)‖ ≤ Zmax := by
  intro t ht θ x
  apply (pi_norm_le_iff_of_nonneg hZmax).mpr
  intro j
  have hRead := tendsto_physicalReadouts_of_uniform
    (tendstoUniformlyOn_cylinderState_apply hu (.inl j)) hA (hHigh.mono fun _ hn τ hτ => hn τ hτ j) t ht
  have h := (Complex.continuous_re.tendsto _).comp (hRead.1 Q θ x)
  apply le_of_tendsto (h.const_add (evalMode Q (sourceDensity s (a j)) θ x).re).norm
  filter_upwards [hCut,hCap] with n hCn hp
  change ‖(evalMode Q (sourceDensity s (a j)) θ x).re +
    (evalMode Q (fun l k => u n t (.inl j) (l,k)) θ x).re‖ ≤ Zmax
  have he := reachedConfigurationReadout_add s n Q θ x a (u n t) j
  rw [cylinderCutReadout_apply,hCn t ht j] at he
  rw [← he]
  exact (norm_le_pi_norm _ j).trans (hp t ht θ x)

/-- The rescaled order-ten configuration price gives the stronger physical
bound with the exact spatial volume factor ε⁻³⁄², uniformly in the cutoff,
carrier, phase and point. -/
theorem exists_reachedConfigurationReadout_orderTen_sup_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε : ℝ}, 0 < ε → ∀ {B : ℝ}, 0 ≤ B →
      ∀ (s n : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState),
      (∀ j, carrierRescaledNorm ε 5 (sourceDensity s (configurationSources s n a u j)) ≤ ENNReal.ofReal B) →
      ∀ θ x, ‖reachedConfigurationReadout s n Q θ x a u‖ ≤ K * ε ^ (-3/2 : ℝ) * B := by
  obtain ⟨K,hK,hBound⟩ := exists_cylinderRescaled_sup_bound
  refine ⟨K.toReal, ENNReal.toReal_nonneg,?_⟩
  intro ε hε B hB s n Q a u hu θ x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  let f := sourceDensity s (configurationSources s n a u j)
  have hf := sourceDensity_measurable s (configurationSources s n a u j)
  have h := (hBound hε hf Q θ x).trans
    (mul_le_mul_right (carrierRescaledNorm_order_mono_density ε (show 2 ≤ 5 by decide) hf |>.trans (hu j)) _)
  change ‖(evalMode Q f θ x).re‖ ≤ _
  refine (Complex.abs_re_le_norm _).trans ?_
  have hReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hK.ne ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) h
  rwa [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hε.le _), ENNReal.toReal_ofReal hB] at hReal

/-- In particular the same uncut configuration carries the cutoff's
rescaled order-ten price, without replacing it by a weak-scale cap. -/
theorem exists_uncutConfigurationReadout_orderTen_sup_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T : Set ℝ}
      {u : ℕ → ℝ → CylinderReducedState} {U : ℝ → CylinderReducedState},
      TendstoUniformlyOn u U atTop T → ∀ (s : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1)
      {A : ℝ≥0∞}, A < ∞ →
      (∀ᶠ n in atTop, ∀ t ∈ T, ∀ j, eLpNorm (W[2] (u n t (.inl j))) 2 phaseFrequencyMeasure ≤ A) →
      (∀ᶠ n in atTop, ∀ t ∈ T, ∀ j, cylinderCut n (u n t (.inl j)) = u n t (.inl j)) →
      ∀ {ε : ℝ}, 0 < ε → ∀ {B : ℝ}, 0 ≤ B →
      (∀ᶠ n in atTop, ∀ t ∈ T, ∀ j,
        carrierRescaledNorm ε 5 (sourceDensity s (configurationSources s n a (u n t) j)) ≤ ENNReal.ofReal B) →
      ∀ t ∈ T, ∀ θ x, ‖uncutConfigurationReadout s Q θ x a (U t)‖ ≤ K * ε ^ (-3/2 : ℝ) * B := by
  obtain ⟨K,hK,hBound⟩ := exists_reachedConfigurationReadout_orderTen_sup_bound
  refine ⟨K,hK,?_⟩
  intro T u U hu s Q a A hA hHigh hCut ε hε B hB hConfig
  exact norm_uncutConfigurationReadout_le_of_uniform hu s Q a hA hHigh hCut (by positivity)
    (hConfig.mono fun n hn t ht => hBound hε hB s n Q a (u n t) (hn t ht))

/-- No cutoff loss is incurred when passing the attained radii for the
configuration, rates, longitudinal shifted rate derivative and phase mean
to the actual limit. The conclusions hold at every date of the comparison
set, including endpoints when that set is a closed slab. -/
theorem exists_uncutPhysicalReadout_prices_of_uniform {T : Set ℝ}
    {u : ℕ → ℝ → CylinderReducedState} {U : ℝ → CylinderReducedState}
    (hu : TendstoUniformlyOn u U atTop T) (s : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1)
    {A : ℝ≥0∞} (hA : A < ∞)
    (hHigh : ∀ᶠ n in atTop, ∀ t ∈ T, ∀ b, eLpNorm (W[5] (u n t b)) 2 phaseFrequencyMeasure ≤ A)
    (hCut : ∀ᶠ n in atTop, ∀ t ∈ T, ∀ b, cylinderCut n (u n t b) = u n t b)
    {Zmax Vmax Dmax Mmax : ℝ} (hZmax : 0 ≤ Zmax)
    (hPrices : ∀ᶠ n in atTop, ∀ t ∈ T,
      (∀ θ x, ‖reachedConfigurationReadout s n Q θ x a (u n t)‖ ≤ Zmax) ∧
      (∀ k θ x, ‖(cylinderCutReadout n 0 θ x (u n t (.inr k))).re‖ ≤ Vmax ∧
        ‖(cylinderCutReadout n 0 θ x (cylinderCutDerivative Q n 2 (u n t (.inr k)))).re‖ ≤ Dmax) ∧
      carrierReachedMeanRate n (u n t) ≤ Mmax) :
    ∃ d : ℝ → ReducedRate → CylinderL2,
      (∀ t ∈ T, ∀ k, ⇑(d t k) =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q 2 (⇑(U t (.inr k)))) ∧
      (∀ t ∈ T,
        (∀ θ x, ‖uncutConfigurationReadout s Q θ x a (U t)‖ ≤ Zmax) ∧
        (∀ k θ x, ‖(evalMode 0 (fun l ξ => U t (.inr k) (l,ξ)) θ x).re‖ ≤ Vmax ∧
          ‖(evalMode 0 (fun l ξ => d t k (l,ξ)) θ x).re‖ ≤ Dmax) ∧
        (∀ k x, |carrierPhaseMean (2*Real.pi)
          (fun θ => (evalMode 0 (fun l ξ => U t (.inr k) (l,ξ)) θ x).re)| ≤ Mmax)) := by
  classical
  have hRead (b : ReducedState) := tendsto_physicalReadouts_of_uniform
    (tendstoUniformlyOn_cylinderState_apply hu b) hA
    (hHigh.mono fun n hn t ht =>
      (eLpNorm_weightedCylinder_mono 2 5 (by decide) (u n t b)).trans (hn t ht b))
  have hGrad (k : ReducedRate) := exists_cylinderUncutGradient_weightTwo_of_uniform Q 2
    (tendstoUniformlyOn_cylinderState_apply hu (.inr k)) hA
    (hHigh.mono fun n hn t ht => hn t ht (.inr k))
    (hCut.mono fun n hn t ht => hn t ht (.inr k))
  choose d hd hdLim hdHigh _ _ using hGrad
  have hGradRead (k : ReducedRate) := tendsto_physicalReadouts_of_uniform (hdLim k)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA) (hdHigh k)
  refine ⟨fun t k => d k t,fun t ht k => hd k t ht,?_⟩
  intro t ht
  refine ⟨?_,?_,?_⟩
  · exact norm_uncutConfigurationReadout_le_of_uniform hu s Q a hA
      (hHigh.mono fun n hn τ hτ j =>
        (eLpNorm_weightedCylinder_mono 2 5 (by decide) (u n τ (.inl j))).trans (hn τ hτ (.inl j)))
      (hCut.mono fun _ hn τ hτ j => hn τ hτ (.inl j)) hZmax
      (hPrices.mono fun _ hn τ hτ => (hn τ hτ).1) t ht
  · intro k θ x
    constructor
    · have h := (Complex.continuous_re.tendsto _).comp ((hRead (.inr k) t ht).1 0 θ x)
      apply le_of_tendsto h.norm
      filter_upwards [hCut,hPrices] with n hCn hp
      simpa only [cylinderCutReadout_apply,hCn t ht (.inr k),Function.comp_apply] using ((hp t ht).2.1 k θ x).1
    · have h := (Complex.continuous_re.tendsto _).comp ((hGradRead k t ht).1 0 θ x)
      apply le_of_tendsto h.norm
      filter_upwards [hPrices] with n hp
      simpa only [cylinderCutReadout_apply,cylinderCut_cutDerivative,Function.comp_apply] using ((hp t ht).2.1 k θ x).2
  · intro k x
    have hV := hRead (.inr k) t ht
    have hm (l : ℤ) : AEStronglyMeasurable (fun ξ => U t (.inr k) (l,ξ)) volume :=
      ((Lp.stronglyMeasurable (U t (.inr k))).measurable.comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    rw [carrierPhaseMean_evalMode 0 _ x hm hV.2.2]
    have h := (Complex.continuous_re.tendsto _).comp (hV.2.1 x)
    apply le_of_tendsto h.abs
    filter_upwards [hCut,hPrices] with n hCn hp
    have hMean := (abs_carrierCutMeanReadout_le_carrierReachedMeanRate n (u n t) k x).trans (hp t ht).2.2
    simpa only [carrierCutMeanReadout_apply,hCn t ht (.inr k),Function.comp_apply] using hMean

end QG.Scalar.Geometry.AuxiliaryPrice
