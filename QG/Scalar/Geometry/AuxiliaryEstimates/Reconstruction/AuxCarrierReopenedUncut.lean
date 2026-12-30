import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutADM
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierWholeSpaceGluing

/-! The uncut comparison and the ADM margin for the reopened energy caps. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private eLpNorm_weightedCylinder_mono from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderGradientConvergence
open private reachedConfigurationReadout_add from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedConfigurationReadout

set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
/-- For one common signed comparison interval the actual cutoff orbit
converges to a reduced Einstein comparison, with a uniform ADM margin.
The prefactors in the high entrance bounds may vary with the scale.
The order-two source stays bounded by the ordinary weak scale. -/
theorem eventually_exists_reopenedUncut_of_reachedCaps {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ,
    ∀ {B : ℝ}, 0 ≤ B → ∀ (a : ReducedComponent → HarmonicLp 1)
      (v₀ : ReducedRate → CylinderL2) (u : ℕ → ℝ → CylinderReducedState),
      let ε := S^(-1/2000 : ℝ)
      let μ := weakScale S
      let D := Icc (-ρ) ρ
      (∀ j, ‖a j‖ ≤ μ) →
      (∀ j, carrierRescaledNorm ε 5 (sourceDensity 2 (a j)) ≤ ENNReal.ofReal (B*μ^2)) →
      (∀ k, carrierRescaledNorm ε 5 (fun l ξ => v₀ k (l,ξ)) ≤ ENNReal.ofReal (B*μ)) →
      (∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j))) →
      (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) →
      (∀ᶠ n : ℕ in atTop, u n 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k)) ∧
        ∀ t ∈ D, CarrierReachedCutoffAt P M S Q n B a (u n) t ∧
          (∀ j (i : Axis), u n t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
            cylinderCutDerivative Q n i (u n t (.inl j)))) →
      ∃ U : CarrierUncutEvolution c P M Q ρ a v₀, CarrierUncutComparison S B U u ∧
        ∀ θ p, p ∈ carrierSignedSlab ρ → CarrierADMPrice ((U.development θ).1 p) := by
  obtain ⟨δ,hδ,hClosed⟩ := exists_carrier_closedTaylorChart P M 2
  obtain ⟨r,hr,hNear⟩ := exists_carrierNearFlat_adm
  have hSmall := eventually_carrierConfigurationSources_projected_orderTen_fits P M (s := 2)
    (by decide) (le_rfl : (1 : ℝ) ≤ 1) hδ
  have hLim := eventually_carrierReachedCutoff_uniform_limits_of_entrance_reserve P M
    (le_rfl : (1 : ℝ) ≤ 1) hρ
  filter_upwards [hSmall,hLim,eventually_ge_atTop (1 : ℝ),
    eventually_carrierReachedConfigurationReadout_orderTen_le,weakScale_tendsto_zero.eventually_lt_const hr]
    with S hSmall hLim hS hSup hμr
  intro Q B hB a v₀ u ε μ D ha haH hvH haR haS hOrbit
  have hμ := weakScale_nonneg hS
  have ha' j : ‖a j‖ ≤ 1*μ := by simpa only [one_mul] using ha j
  obtain ⟨H,L,hH,hL,hLim⟩ := hLim Q
  obtain ⟨w,v,hw,hv,hHigh,hVelHigh⟩ := hLim hB a v₀ u ha' haH hvH haR haS
    (hOrbit.mono fun _ hn => ⟨hn.1,fun t ht => (hn.2 t ht).1⟩)
  let Z n t := configurationSources 2 n a (u n t)
  have hChart : ∀ᶠ n in atTop, ∀ t ∈ D, ‖Z n t‖ < δ ∧
      P.Fits 2 (Z n t) ∧ M.Fits 2 (Z n t) ∧ ‖cylinderMassSource M 2 (Z n t)‖ < 1/2 := by
    refine hOrbit.mono fun n hn t ht => hSmall n a (u n t) ha' ?_
    exact (le_add_of_nonneg_left (mul_nonneg hB (sq_nonneg μ))).trans (hn.2 t ht).1.configurationCap
  obtain ⟨U,_,_,hU,_,_⟩ := exists_carrierUncutComparison_of_uniform_limits P M hρ a v₀ u w v hH hL
    haR haS hClosed hOrbit hChart hw hv hHigh hVelHigh
  refine ⟨U,hU,?_⟩
  intro θ p hp
  have ht : p.1 ∈ D := Ioo_subset_Icc_self hp.1
  let z j := U.configurationField θ j p
  have hPrice : ‖z‖ ≤ μ := by
    apply (pi_norm_le_iff_of_nonneg hμ).mpr
    intro j
    have hLimit := tendstoUniformlyOn_cylinderState_apply hU.state_limit (.inl j)
    obtain ⟨f,g,hf,hg,hfg⟩ := exists_cylinderL1_of_tendstoUniformlyOn hLimit hH <|
      hHigh.mono fun n hn t ht => (eLpNorm_weightedCylinder_mono 2 5 (by decide) (u n t (.inl j))).trans
        (hn t ht (.inl j))
    have hread := ((cylinderL1Readout Q θ p.2).continuous.continuousAt.tendsto.comp (hfg.tendsto_at ht))
    have hzLim : Tendsto (fun n => reachedConfigurationReadout 2 n Q θ p.2 a (u n p.1) j)
        atTop (𝓝 (z j)) := by
      have he := hOrbit.and hf
      have hNear n (hn : (u n p.1 (.inl j)) = cylinderCut n (u n p.1 (.inl j)))
          (hf : ⇑(f n p.1) =ᵐ[phaseFrequencyMeasure] ⇑(u n p.1 (.inl j))) :
          reachedConfigurationReadout 2 n Q θ p.2 a (u n p.1) j =
            (evalMode Q (sourceDensity 2 (a j)) θ p.2 + cylinderL1Readout Q θ p.2 (f n p.1)).re := by
        rw [reachedConfigurationReadout_add, cylinderCutReadout_apply, ← hn, Complex.add_re,
          cylinderL1Readout_apply, evalMode_congr_ae Q θ p.2 (cylinder_ae_section hf.symm)]
      rw [show z j = (evalMode Q (sourceDensity 2 (a j)) θ p.2 + cylinderL1Readout Q θ p.2 (g p.1)).re by
        rw [show z j = U.configurationField θ j p from rfl, CarrierUncutEvolution.configurationField,
          U.configuration_readout ht, show cylinderL1Readout Q θ p.2 (g p.1) = _ from
            evalMode_congr_ae Q θ p.2 (cylinder_ae_section (hg p.1 ht))]]
      apply (Complex.continuous_re.continuousAt.tendsto.comp (tendsto_const_nhds.add hread)).congr'
      exact he.mono fun n hn => (hNear n ((hn.1.2 p.1 ht).1.support (.inl j)).symm (hn.2 p.1 ht)).symm
    refine le_of_tendsto hzLim.norm ?_
    refine hOrbit.mono fun n hn => ?_
    have hSrc := carrierReachedConfigurationHigh_bounds_source ε 5 2 n a (u n p.1)
      (fun j => (hn.2 p.1 ht).1.support (.inl j)) (mul_nonneg hB (sq_nonneg μ)) haH
    have h := hSup 2 n Q a (u n p.1)
      (fun j => (hSrc j).trans (ENNReal.ofReal_le_ofReal (hn.2 p.1 ht).1.configurationCap)) θ p.2
    exact (norm_le_pi_norm _ _).trans h
  obtain ⟨hPos,hN,_,hAssemble,hDet,hVel⟩ := hNear z (hPrice.trans_lt hμr)
    (fun i j => U.configuration_symmetric haS ht θ p.2 i j)
  exact ⟨hPos,(by norm_num : (0 : ℝ) < 1/2).trans hN,hAssemble,hDet,hVel⟩

end QG.Scalar.Geometry.AuxiliaryPrice
