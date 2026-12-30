import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferFortyFour
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffineCutoffComparison
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighLimit
/-! The uncut reduced evolution in the global affine chart. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private modeConjugateSymmetric_configurationSources from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealField
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace
open private cylinderMatrixRow_carrierRateBlock_inl from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierFullMatrix

open private cylinderCompressedField_cut_eq from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierCutoffReachedCriterion

open private eLpNorm_weightedCylinder_mono from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderGradientConvergence

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem eventually_exists_carrierAffine_uncut_of_reached_fortyFour {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    {B₀ γ β η ρ : ℝ} (hB₀ : 0 ≤ B₀) (hρ : 0 < ρ) (hγ : 0 ≤ γ)
    (hη : 44*γ+β ≤ η) :
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ,
    let μ := weakScale S
    let e := S^(-1/2000 : ℝ)
    let ε := S^(-γ)
    let D := Icc (-ρ) ρ
    ∀ (a : ReducedComponent → HarmonicLp 1) (v₀ : ReducedRate → CylinderL2)
      (u : ℕ → ℝ → CylinderReducedState),
    (∀ j, ‖a j‖ ≤ B₀*μ) →
    (∀ j, modeSourceNorm 8 1 (sourceDensity 2 (a j)) ≤ ENNReal.ofReal (B₀*μ^2)) →
    (∀ k, carrierRescaledNorm e 5 (fun l ξ => v₀ k (l,ξ)) ≤ ENNReal.ofReal (B₀*μ)) →
    (∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j))) →
    (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) →
    (∀ᶠ n in atTop, u n 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k)) ∧
      ∀ t ∈ D, CarrierReachedCutoffAt P M S Q n B₀ a (u n) t ∧
        (∀ j (i : Axis), u n t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
          cylinderCutDerivative Q n i (u n t (.inl j))) ∧
        Real.sqrt (carrierSymmetricEnergySq ε 22 n
          (cylinderUndividedTimeTail P M 2 (configurationSources 2 n a (u n t)))
          (fun k => u n t (.inr k))) ≤ S^β*μ ∧
        carrierReachedConfigurationHigh ε 22 n (u n t) ≤ S^β*μ^2) →
    ∃ U : CarrierUncutEvolution c P M Q ρ a v₀,
      CarrierUncutComparison S B₀ U u ∧ CarrierOrdinaryFortyFour S η D U.state := by
  classical
  obtain ⟨δ,hδ,hδChart⟩ := exists_carrier_closedTaylorChart P M 2
  have hSmall := eventually_carrierConfigurationSources_projected_orderTen_fits P M (s := 2)
    (by decide) (le_max_left (1 : ℝ) B₀) hδ
  have hLim := eventually_carrierReachedCutoff_affine_uniform_limits_with_prices P M hB₀ hρ
  filter_upwards [hLim,hSmall,eventually_ge_atTop (1 : ℝ)] with S hLim hSmall hS
  intro Q μ e ε D a v₀ u haN haFrozen hvH haR haS hPath
  obtain ⟨H,L,hH,hL,hLim⟩ := hLim Q
  have hμ : 0 ≤ μ := weakScale_nonneg hS
  have hOrbit := hPath.mono fun _ hn => And.intro hn.1 (fun t ht => And.intro (hn.2 t ht).1 (hn.2 t ht).2.1)
  let Z n t := configurationSources 2 n a (u n t)
  let v n t := cylinderCompressedField P M 2 n Q a (u n t)
  obtain ⟨w,vlim,hw,hv,hHigh,hVelHigh⟩ := hLim a v₀ u haN haFrozen hvH haR haS
    (hOrbit.mono fun _ hn => ⟨hn.1,fun t ht => (hn.2 t ht).1⟩)
  have hCut := hOrbit.mono fun _ hn t ht => (hn.2 t ht).1.support
  have hChart : ∀ᶠ n in atTop, ∀ t ∈ D, ‖Z n t‖ < δ ∧
      P.Fits 2 (Z n t) ∧ M.Fits 2 (Z n t) ∧ ‖cylinderMassSource M 2 (Z n t)‖ < 1/2 := by
    refine hOrbit.mono fun n hn t ht => hSmall n a (u n t) (fun j => (haN j).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) hμ)) ?_
    exact (le_add_of_nonneg_left (mul_nonneg hB₀ (sq_nonneg μ))).trans (hn.2 t ht).1.configurationCap
  have hSym : ∀ᶠ n in atTop, ∀ t ∈ D, ∀ b k,
      cylinderUndividedTimeTail P M 2 (Z n t) b k = cylinderUndividedTimeTail P M 2 (Z n t) k b := by
    filter_upwards [hOrbit,hChart] with n hn hc t ht
    obtain ⟨_,hP,hM,_⟩ := hc t ht
    let z θ x := reachedConfigurationReadout 2 n 0 θ x a (u n t)
    exact cylinderUndividedTimeTail_symm P M 2 hP hM z
      (fun θ x j => evalMode_eq_ofReal_re
        (modeConjugateSymmetric_configurationSources 2 n a haR (u n t) (hn.2 t ht).1.real j) θ x)
      (fun θ x k => reducedTaylor_readout_mem_eball_of_fits P 2 (Z n t) hP 0 θ x k)
      (reachedConfigurationReadout_mem_mass_eball M 2 n a (u n t) hM 0)
      (reachedConfigurationReadout_reducedInverse_symm 2 n a (u n t) haS (hn.2 t ht).1.symmetric 0)
  obtain ⟨g,r,F,hEq⟩ := exists_carrierUncutMatrix_of_uniform P M 2 Q a hw hv hH hHigh hCut hδChart
    (hChart.mono fun _ hn t ht => (hn t ht).1.le)
    ((hChart.and hSym).mono fun _ hn t ht => ⟨(hn.1 t ht).2.2.2.le,hn.2 t ht,rfl⟩)
  have hEntry : w 0 = Sum.elim (fun _ => 0) v₀ := by
    refine carrier_at_zero_of_uniform hw (show 0 ∈ D from ⟨by linarith,hρ.le⟩) ?_
    refine hOrbit.mono fun n hn b => ?_
    rw [hn.1]
    cases b <;> simp
  have hTime t (ht : t ∈ Ioo (-ρ) ρ) : HasDerivAt w (vlim t) t :=
    hasDerivAt_carrier_of_uniform hw hv (hOrbit.mono fun _ hn t ht => (hn.2 t ht).1.flow)
      (by rwa [interior_Icc])
  have hRead t (ht : t ∈ Ioo (-ρ) ρ) b θ x :
      HasDerivAt (fun τ => (evalMode Q (fun l k => w τ b (l,k)) θ x).re)
        (evalMode Q (fun l k => vlim t b (l,k)) θ x).re t := by
    obtain ⟨u₁,w₁,hU₁,hW₁,hULim⟩ := exists_cylinderL1_of_tendstoUniformlyOn
      (tendstoUniformlyOn_cylinderState_apply hw b) hH <|
        hHigh.mono fun n hn r hr => (eLpNorm_weightedCylinder_mono 2 5 (by decide) (u n r b)).trans
          (hn r hr b)
    obtain ⟨v₁,z₁,hV₁,hZ₁,hVLim⟩ := exists_cylinderL1_of_tendstoUniformlyOn
      (tendstoUniformlyOn_cylinderState_apply hv b) hL (hVelHigh.mono fun _ hn r hr => hn r hr b)
    have hVCut : ∀ᶠ n in atTop, ∀ r ∈ D, cylinderCut n (v n r b) = v n r b := by
      filter_upwards [hCut,hChart] with n hn hc r hr
      exact congrFun (cylinderCompressedField_cut_eq P M 2 n Q a (u n r)
        (funext (hn r hr)) ((hc r hr).2.2.2.trans (by norm_num))) b
    have hRep : ∀ᶠ n in atTop, ∀ r ∈ D,
        ⇑(u₁ n r) =ᵐ[phaseFrequencyMeasure] ⇑(cylinderCut n (u n r b)) ∧
        ⇑(v₁ n r) =ᵐ[phaseFrequencyMeasure] ⇑(cylinderCut n (v n r b)) := by
      filter_upwards [hU₁,hV₁,hCut,hVCut] with n hu₁ hv₁ hcu hcv r hr
      rw [hcu r hr b,hcv r hr]
      exact ⟨hu₁ r hr,hv₁ r hr⟩
    have hInterior : t ∈ interior D := by rwa [interior_Icc]
    have hRead := hasDerivAt_evalMode_of_uniform_cutoff hULim hVLim
      (hOrbit.mono fun _ hn r hr => (hasDerivAt_pi.mp (hn.2 r hr).1.flow) b) hRep Q θ x hInterior
    have hZ : cylinderL1Readout Q θ x (z₁ t) = evalMode Q (fun l k => vlim t b (l,k)) θ x :=
      evalMode_congr_ae Q θ x (cylinder_ae_section (hZ₁ t (Ioo_subset_Icc_self ht)))
    rw [hZ] at hRead
    have hNear : ∀ᶠ r in nhds t, r ∈ D := mem_interior_iff_mem_nhds.mp hInterior
    exact hRead.congr_of_eventuallyEq (hNear.mono fun r hr => congrArg Complex.re
      (evalMode_congr_ae Q θ x (cylinder_ae_section (hW₁ r hr))).symm)
  have hGrad t (ht : t ∈ D) i j :
      w t (.inr (i.succ,j)) = v₀ (i.succ,j) + F t i (.inl j) := by
    obtain ⟨g₁,hg₁,hg₁Lim⟩ := exists_cylinderUncutDerivative_of_uniform Q i
      (tendstoUniformlyOn_cylinderState_apply hw (.inl j)) 4 (by decide) hH
      (hHigh.mono fun _ hn t ht => hn t ht (.inl j))
      (hCut.mono fun _ hn t ht => hn t ht (.inl j))
    have he : g₁ t = F t i (.inl j) :=
      Lp.ext ((hg₁ t ht).trans ((hEq t ht).2.2.1 i (.inl j)).symm)
    apply tendsto_nhds_unique ((tendstoUniformlyOn_cylinderState_apply hw (.inr (i.succ,j))).tendsto_at ht)
    rw [← he]
    exact ((tendsto_cylinderCut (v₀ (i.succ,j))).add (hg₁Lim.tendsto_at ht)).congr'
      (hOrbit.mono fun _ hn => ((hn.2 t ht).2 j i).symm)
  have hPoint t (ht : t ∈ D) b : Tendsto (fun n => u n t b) atTop (𝓝 (w t b)) :=
    (tendstoUniformlyOn_cylinderState_apply hw b).tendsto_at ht
  have hReality t (ht : t ∈ D) : (w t).FourierReal := by
    intro b
    exact tendsto_nhds_unique (cylinderRealityReflection.continuous.continuousAt.tendsto.comp (hPoint t ht b))
      ((hPoint t ht b).congr' (hOrbit.mono fun _ hn => ((hn.2 t ht).1.real b).symm))
  have hMetric t (ht : t ∈ D) : (w t).MetricSymmetric := by
    constructor
    · intro i j
      exact tendsto_nhds_unique (hPoint t ht (.inl (.inl (i,j))))
        ((hPoint t ht (.inl (.inl (j,i)))).congr'
          (hOrbit.mono fun _ hn => ((hn.2 t ht).1.symmetric.1 i j).symm))
    · intro b i j
      exact tendsto_nhds_unique (hPoint t ht (.inr (b,.inl (i,j))))
        ((hPoint t ht (.inr (b,.inl (j,i)))).congr'
          (hOrbit.mono fun _ hn => ((hn.2 t ht).1.symmetric.2 b i j).symm))
  have hWHigh t (ht : t ∈ D) b := cylinderWeightedNorm_le_of_tendsto 5
    ((tendstoUniformlyOn_cylinderState_apply hw b).tendsto_at ht) (hHigh.mono fun _ hn => hn t ht b)
  have hVHigh t (ht : t ∈ D) b := cylinderWeightedNorm_le_of_tendsto 2
    ((tendstoUniformlyOn_cylinderState_apply hv b).tendsto_at ht) (hVelHigh.mono fun _ hn => hn t ht b)
  let U : CarrierUncutEvolution c P M Q ρ a v₀ :=
    ⟨w,vlim,g,r,F,hEntry,hTime,hRead,⟨H,hH,hWHigh⟩,⟨L,hL,hVHigh⟩,
      fun t ht => (hEq t ht).1, fun t ht => (hEq t ht).2.1,
      fun t ht => (hEq t ht).2.2.1,hGrad,hReality,hMetric,
      fun t ht => (hEq t ht).2.2.2⟩
  have hComparison : CarrierUncutComparison S B₀ U u :=
    ⟨hOrbit,hw,hv,⟨H,hH,hHigh⟩,⟨L,hL,hVelHigh⟩,hChart.mono fun _ hn t ht => (hn t ht).2⟩
  refine ⟨U,hComparison,?_⟩
  constructor
  · intro t ht j
    have h := carrierReachedHigherIncrement_bound_of_uniform hw ε 22
      (hPath.mono fun _ hn t ht => ⟨fun j => (hn.2 t ht).1.support (.inl j),
        (hn.2 t ht).2.2.2⟩) t ht j
    exact cylinderOrdinaryFortyFour_le_of_rescaled hS hγ hη (sq_nonneg μ) _ h
  · intro t ht k
    have h := carrierReachedHigherRate_bound_of_uniform hw ε 22
      (fun n t => cylinderUndividedTimeTail P M 2 (Z n t))
      (hPath.mono fun _ hn t ht => ⟨fun k => (hn.2 t ht).1.support (.inr k),
        (hn.2 t ht).1.timeRows,(hn.2 t ht).2.2.1⟩) t ht k
    rw [show 2*(S^β*μ) = S^β*(2*μ) by ring] at h
    simpa only [show S^η*(2*μ) = 2*S^η*μ by ring] using
      cylinderOrdinaryFortyFour_le_of_rescaled hS hγ hη
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hμ) _ h

end QG.Scalar.Geometry.AuxiliaryPrice
