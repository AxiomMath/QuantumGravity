import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierLocalizedContinuation
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedCutoffComparison
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutMatrix
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderGradientConvergence
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderStrongL1
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderUncutReadout

/-! A single uncut reduced evolution from the localized constrained
carrier entrance. -/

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

/-- The reduced uncut evolution retains the prescribed localized
Cauchy value and all compatible spatial rates. The matrix equation is
on the closed comparison interval and time differentiation holds
throughout its interior. -/
structure CarrierUncutEvolution (c : Constants) (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (Q ρ : ℝ) (a : ReducedComponent → HarmonicLp 1)
    (v₀ : ReducedRate → CylinderL2) where
  state : ℝ → CylinderReducedState
  derivative : ℝ → CylinderReducedState
  increment : ℝ → ReducedComponent → HarmonicLp 1
  rates : ℝ → ReducedRate → RateSource
  gradient : ℝ → Axis → ReducedState → CylinderL2
  entrance : state 0 = Sum.elim (fun _ => 0) v₀
  time : ∀ t ∈ Ioo (-ρ) ρ, HasDerivAt state (derivative t) t
  time_readout : ∀ t ∈ Ioo (-ρ) ρ, ∀ b θ x,
    HasDerivAt (fun τ => (evalMode Q (fun l k => state τ b (l,k)) θ x).re)
      (evalMode Q (fun l k => derivative t b (l,k)) θ x).re t
  state_high : ∃ H : ℝ≥0∞, H < ∞ ∧ ∀ t ∈ Icc (-ρ) ρ, ∀ b,
    eLpNorm (cylinderWeightedMode 5 (fun l k => state t b (l,k))) 2 phaseFrequencyMeasure ≤ H
  derivative_high : ∃ H : ℝ≥0∞, H < ∞ ∧ ∀ t ∈ Icc (-ρ) ρ, ∀ b,
    eLpNorm (cylinderWeightedMode 2 (fun l k => derivative t b (l,k))) 2 phaseFrequencyMeasure ≤ H
  increment_density : ∀ t ∈ Icc (-ρ) ρ, ∀ j l,
    sourceDensity 2 (increment t j) l =ᵐ[volume] fun k => state t (.inl j) (l,k)
  rate_density : ∀ t ∈ Icc (-ρ) ρ, ∀ j l,
    intersectionDensity 2 (rates t j) l =ᵐ[volume] fun k => state t (.inr j) (l,k)
  gradient_density : ∀ t ∈ Icc (-ρ) ρ, ∀ i b,
    ⇑(gradient t i b) =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i (⇑(state t b))
  gradient_compatibility : ∀ t ∈ Icc (-ρ) ρ, ∀ i j,
    state t (.inr (i.succ,j)) = v₀ (i.succ,j) + gradient t i (.inl j)
  real : ∀ t ∈ Icc (-ρ) ρ, (state t).FourierReal
  symmetric : ∀ t ∈ Icc (-ρ) ρ, (state t).MetricSymmetric
  equation : ∀ t ∈ Icc (-ρ) ρ,
    let Z := fun j => a j + increment t j
    let K i := carrierRateBlock (cylinderUndividedSpaceFlat i)
    let A i := carrierRateBlock (cylinderUndividedSpaceTail P M 2 Z i)
    let B := carrierRateBlock (cylinderUndividedTimeTail P M 2 Z)
    P.Fits 2 Z ∧ M.Fits 2 Z ∧ ‖cylinderMassSource M 2 Z‖ ≤ 1/2 ∧
    (∀ b k, B b k = B k b) ∧
    (∀ b, derivative t b + cylinderMatrixTimeVariable B (derivative t) b =
      cylinderMatrixRow K A (gradient t) b + cylinderCarrierForcingOfRates P M 2 Z (state t) (rates t) b)

theorem CarrierUncutEvolution.hasDerivAt_configuration {c : Constants} {P : ReducedTaylorData c}
    {M : ReducedMassTaylor} {Q ρ : ℝ} {a : ReducedComponent → HarmonicLp 1}
    {v₀ : ReducedRate → CylinderL2} (U : CarrierUncutEvolution c P M Q ρ a v₀)
    {t : ℝ} (ht : t ∈ Ioo (-ρ) ρ) (j : ReducedComponent) :
    HasDerivAt (fun τ => U.state τ (.inl j)) (U.state t (.inr (0,j))) t := by
  have h := (U.equation t (Ioo_subset_Icc_self ht)).2.2.2.2 (.inl j)
  rw [cylinderMatrixRow_carrierRateBlock_inl] at h
  have hZero : cylinderMatrixTimeVariable
      (carrierRateBlock (cylinderUndividedTimeTail P M 2 (fun k => a k + U.increment t k)))
      (U.derivative t) (.inl j) = 0 := by
    simp only [cylinderMatrixTimeVariable, show ∀ k : ReducedState,
      carrierRateBlock (cylinderUndividedTimeTail P M 2 (fun k => a k + U.increment t k))
        (.inl j) k = 0 from fun _ => rfl, map_zero, zero_apply, Finset.sum_const_zero]
  rw [hZero,add_zero,zero_add] at h
  exact ((hasDerivAt_pi.mp (U.time t ht)) (.inl j)).congr_deriv h

/-- The closed signed comparison uses the very cutoff orbit whose limit
defines the reconstructed uncut evolution. -/
structure CarrierUncutComparison {c : Constants} {P : ReducedTaylorData c}
    {M : ReducedMassTaylor} {Q ρ : ℝ} {a : ReducedComponent → HarmonicLp 1}
    {v₀ : ReducedRate → CylinderL2} (S B : ℝ) (U : CarrierUncutEvolution c P M Q ρ a v₀)
    (u : ℕ → ℝ → CylinderReducedState) : Prop where
  reached : ∀ᶠ n : ℕ in atTop,
    u n 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k)) ∧
    ∀ t ∈ Icc (-ρ) ρ, CarrierReachedCutoffAt P M S Q n B a (u n) t ∧
      (∀ j (i : Axis), u n t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
        cylinderCutDerivative Q n i (u n t (.inl j)))
  state_limit : TendstoUniformlyOn u U.state atTop (Icc (-ρ) ρ)
  derivative_limit : TendstoUniformlyOn
    (fun n t => cylinderCompressedField P M 2 n Q a (u n t)) U.derivative atTop (Icc (-ρ) ρ)
  state_high : ∃ H : ℝ≥0∞, H < ∞ ∧ ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (-ρ) ρ, ∀ b,
    eLpNorm (cylinderWeightedMode 5 (fun l k => u n t b (l,k))) 2 phaseFrequencyMeasure ≤ H
  derivative_high : ∃ H : ℝ≥0∞, H < ∞ ∧ ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (-ρ) ρ, ∀ b,
    eLpNorm (cylinderWeightedMode 2 (fun l k => cylinderCompressedField P M 2 n Q a (u n t) b (l,k)))
      2 phaseFrequencyMeasure ≤ H
  chart : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (-ρ) ρ,
    let Z := configurationSources 2 n a (u n t)
    P.Fits 2 Z ∧ M.Fits 2 Z ∧ ‖cylinderMassSource M 2 Z‖ < 1/2

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
/-- Reconstruct the reduced equation and physical readouts from the
same cutoff limits and affine gradient relation on a closed signed interval. -/
theorem exists_carrierUncutComparison_of_uniform_limits {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    {S Q ρ B₀ δ : ℝ} (hρ : 0 < ρ)
    (a : ReducedComponent → HarmonicLp 1) (v₀ : ReducedRate → CylinderL2)
    (u : ℕ → ℝ → CylinderReducedState) (w vlim : ℝ → CylinderReducedState)
    {H L : ℝ≥0∞} (hH : H < ∞) (hL : L < ∞)
    (haR : ∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j)))
    (haS : ∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i)))
    (hδChart : ∀ Z : ReducedComponent → HarmonicLp 1, ‖Z‖ ≤ δ → P.Fits 2 Z ∧ M.Fits 2 Z) :
    let D := Icc (-ρ) ρ
    let Z n t := configurationSources 2 n a (u n t)
    let v n t := cylinderCompressedField P M 2 n Q a (u n t)
    (∀ᶠ n in atTop, u n 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k)) ∧
      ∀ t ∈ D, CarrierReachedCutoffAt P M S Q n B₀ a (u n) t ∧
        (∀ j (i : Axis), u n t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
          cylinderCutDerivative Q n i (u n t (.inl j)))) →
    (∀ᶠ n in atTop, ∀ t ∈ D, ‖Z n t‖ < δ ∧ P.Fits 2 (Z n t) ∧ M.Fits 2 (Z n t) ∧
      ‖cylinderMassSource M 2 (Z n t)‖ < 1/2) →
    TendstoUniformlyOn u w atTop D →
    TendstoUniformlyOn v vlim atTop D →
    (∀ᶠ n in atTop, ∀ t ∈ D, ∀ b,
      eLpNorm (cylinderWeightedMode 5 (fun l k => u n t b (l,k))) 2 phaseFrequencyMeasure ≤ H) →
    (∀ᶠ n in atTop, ∀ t ∈ D, ∀ b,
      eLpNorm (cylinderWeightedMode 2 (fun l k => v n t b (l,k))) 2 phaseFrequencyMeasure ≤ L) →
    ∃ U : CarrierUncutEvolution c P M Q ρ a v₀,
      U.state = w ∧ U.derivative = vlim ∧ CarrierUncutComparison S B₀ U u ∧
      (∀ t ∈ D, ∀ b, eLpNorm (cylinderWeightedMode 5 (fun l k => U.state t b (l,k)))
        2 phaseFrequencyMeasure ≤ H) ∧
      (∀ t ∈ D, ∀ b, eLpNorm (cylinderWeightedMode 2 (fun l k => U.derivative t b (l,k)))
        2 phaseFrequencyMeasure ≤ L) := by
  intro D Z v hOrbit hChart hw hv hHigh hVelHigh
  have hCut := hOrbit.mono fun _ hn t ht => (hn.2 t ht).1.support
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
  refine ⟨⟨w,vlim,g,r,F,hEntry,hTime,hRead,⟨H,hH,hWHigh⟩,⟨L,hL,hVHigh⟩,
    fun t ht => (hEq t ht).1,
    fun t ht => (hEq t ht).2.1,fun t ht => (hEq t ht).2.2.1,hGrad,hReality,hMetric,
    fun t ht => (hEq t ht).2.2.2⟩,rfl,rfl,
    ⟨hOrbit,hw,hv,⟨H,hH,hHigh⟩,⟨L,hL,hVelHigh⟩,hChart.mono fun _ hn t ht => (hn t ht).2⟩,
    hWHigh,hVHigh⟩

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
/-- For every sufficiently large carrier scale in the original Q
window, the exact localized entrance admits an actual uncut reduced
evolution on any fixed closed signed comparison interval inside the
finite-cutoff continuation interval. -/
theorem eventually_exists_carrierLocalized_uncut_comparison_of_stationaryWindow (c : Constants)
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B ρ T : ℝ} (hB : 0 ≤ B) (W : CarrierStationaryWindow c B)
    (hρ : 0 < ρ) (hρT : ρ < T) {rIn rOut : ℝ} (hIn : 0 < rIn) (hOut : rIn < rOut) :
    ∃ B₀ A : ℝ, 0 ≤ B₀ ∧ 0 ≤ A ∧ ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    ∃ H L : ℝ≥0∞, H < ∞ ∧ L < ∞ ∧
    ∀ d : CarrierData, CarrierInput S Q B d →
    ∃ a₀ : ℝ → Aux, ∃ E : CarrierEntranceSlice c Q d a₀,
    auxPrice Q 45 a₀ (A * weakScale S ^ 2) ∧ CarrierEntranceGraph Q S A a₀ ∧
    selectedCarrierEntrance (S := S) (Q := Q) W d = some (a₀, E.development) ∧
    ∀ (p : Space3) (β : ContDiffBump p), β.rIn = rIn → β.rOut = rOut →
    ∃ (V : ReducedComponent → ModeDensity) (G : ReducedRate → ModeDensity)
      (a : ReducedComponent → HarmonicLp 1) (v₀ : ReducedRate → CylinderL2)
      (U : CarrierUncutEvolution c P M Q ρ a v₀),
      (∀ j l, sourceDensity 2 (a j) l =ᵐ[volume] V j l) ∧
      (∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j))) ∧
      (∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun q => G k q.1 q.2) ∧
      E.AgreesOn V G (ball p β.rIn) ∧
      ∃ (z₀ : ReducedComponent → CylinderL2) (u : ℕ → ℝ → CylinderReducedState),
        (∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun q => V j q.1 q.2) ∧
        CarrierLocalizedEntrancePrices S Q B₀ a z₀ v₀ V G ∧
        (∀ j, ‖a j‖ ≤ B₀ * weakScale S) ∧
        (∀ j, carrierRescaledNorm (S ^ (-1/2000 : ℝ)) 5 (sourceDensity 2 (a j)) ≤
          ENNReal.ofReal (B₀ * (weakScale S)^2)) ∧
        (∀ k, carrierRescaledNorm (S ^ (-1/2000 : ℝ)) 5 (fun l ξ => v₀ k (l,ξ)) ≤
          ENNReal.ofReal (B₀ * weakScale S)) ∧
        CarrierUncutComparison S B₀ U u ∧
        (∀ t ∈ Icc (-ρ) ρ, ∀ b,
          eLpNorm (cylinderWeightedMode 5 (fun l k => U.state t b (l,k))) 2 phaseFrequencyMeasure ≤ H) ∧
        (∀ t ∈ Icc (-ρ) ρ, ∀ b,
          eLpNorm (cylinderWeightedMode 2 (fun l k => U.derivative t b (l,k))) 2 phaseFrequencyMeasure ≤ L) ∧
        (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) := by
  classical
  have hT := hρ.trans hρT
  obtain ⟨B₀,A,hB₀,hA,hEntrance⟩ := eventually_exists_carrierCutoff_reached_and_priced_of_stationaryWindow c P M hB W hT hIn hOut
  obtain ⟨δ,hδ,hδChart⟩ := exists_carrier_closedTaylorChart P M 2
  have hSmall := eventually_carrierConfigurationSources_projected_orderTen_fits P M (s := 2)
    (by decide) (le_max_left (1 : ℝ) B₀) hδ
  have hLim := eventually_carrierReachedCutoff_uniform_limits_with_prices P M hB₀ hρ
  refine ⟨B₀,A,hB₀,hA,?_⟩
  filter_upwards [hEntrance,hLim,hSmall,eventually_ge_atTop (1 : ℝ)]
    with S hEntrance hLim hSmall hS
  intro Q hSQ hQmax
  obtain ⟨H,L,hH,hL,hLim⟩ := hLim Q
  refine ⟨H,L,hH,hL,?_⟩
  intro d hd
  obtain ⟨N, hN⟩ := hEntrance Q hSQ hQmax
  obtain ⟨a₀,E,hAux,hGraph,hSelected,hLocal⟩ := hN d hd
  refine ⟨a₀,E,hAux,hGraph,hSelected,?_⟩
  intro p β hβIn hβOut
  obtain ⟨V,G,a,z₀,v₀,ha,haR,haS,haN,haH,hvH,hz₀,hv₀,_,hTrace,hPrices,hCutoff⟩ :=
    hLocal p β hβIn hβOut
  have hPaths := eventually_atTop.2 ⟨N,hCutoff⟩
  let D := Icc (-ρ) ρ
  let e := S^(-1/2000 : ℝ)
  let μ := weakScale S
  let cap := S^(1/100 : ℝ)
  have hμ : 0 ≤ μ := weakScale_nonneg hS
  have hcap : 0 ≤ cap := Real.rpow_nonneg (zero_le_one.trans hS) _
  let u (n : ℕ) : ℝ → CylinderReducedState :=
    if h : ∃ u : ℝ → CylinderReducedState,
      u 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k)) ∧
      ∀ t ∈ Ioo (-T) T,
        let Z := configurationSources 2 n a (u t)
        let E := Real.sqrt (carrierSymmetricEnergySq e 5 n (cylinderUndividedTimeTail P M 2 Z)
          (fun k => u t (.inr k)))
        let H := B₀*μ^2 + carrierReachedConfigurationHigh e 5 n (u t)
        HasDerivAt u (cylinderCompressedField P M 2 n Q a (u t)) t ∧
        (u t).FourierReal ∧ (u t).MetricSymmetric ∧ P.Fits 2 Z ∧ M.Fits 2 Z ∧
        ‖cylinderMassSource M 2 Z‖ ≤ 1/2 ∧
        (∑ b, ∑ k, ‖cylinderUndividedTimeTail P M 2 Z b k‖) ≤ 1/2 ∧
        (∀ k, cylinderCut n (u t k) = u t k) ∧
        (∀ j (i : Axis), u t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
          cylinderCutDerivative Q n i (u t (.inl j))) ∧
        E ≤ cap*μ/2 ∧ H ≤ cap*μ^2/2 then h.choose else 0
  have hOpen (t : ℝ) (ht : t ∈ D) : t ∈ Ioo (-T) T :=
    ⟨(neg_lt_neg hρT).trans_le ht.1,ht.2.trans_lt hρT⟩
  have hOrbit : ∀ᶠ n : ℕ in atTop,
      u n 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k)) ∧
      ∀ t ∈ D, CarrierReachedCutoffAt P M S Q n B₀ a (u n) t ∧
        (∀ j (i : Axis), u n t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
          cylinderCutDerivative Q n i (u n t (.inl j))) := by
    filter_upwards [hPaths] with n hn
    have heq : u n = hn.choose := dite_eq_left hn
    rw [heq]
    refine ⟨hn.choose_spec.1,?_⟩
    intro t ht
    obtain ⟨hFlow,hR,hSym,_,_,_,hRows,hCut,hGrad,hE,hH⟩ := hn.choose_spec.2 t (hOpen t ht)
    exact ⟨⟨hFlow,hR,hSym,hCut,hRows,
      hE.trans (div_le_self (mul_nonneg hcap hμ) (by norm_num)),
      hH.trans (div_le_self (mul_nonneg hcap (sq_nonneg μ)) (by norm_num))⟩,hGrad⟩
  let Z n t := configurationSources 2 n a (u n t)
  let v n t := cylinderCompressedField P M 2 n Q a (u n t)
  obtain ⟨w,vlim,hw,hv,hHigh,hVelHigh⟩ := hLim a v₀ u haN haH hvH haR haS
    (hOrbit.mono fun _ hn => ⟨hn.1,fun t ht => (hn.2 t ht).1⟩)
  have hChart : ∀ᶠ n in atTop, ∀ t ∈ D, ‖Z n t‖ < δ ∧
      P.Fits 2 (Z n t) ∧ M.Fits 2 (Z n t) ∧ ‖cylinderMassSource M 2 (Z n t)‖ < 1/2 := by
    refine hOrbit.mono fun n hn t ht => hSmall n a (u n t) (fun j => (haN j).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) hμ)) ?_
    exact (le_add_of_nonneg_left (mul_nonneg hB₀ (sq_nonneg μ))).trans (hn.2 t ht).1.configurationCap
  obtain ⟨U,_,_,hComparison,hWHigh,hVHigh⟩ :=
    exists_carrierUncutComparison_of_uniform_limits P M hρ a v₀ u w vlim hH hL haR haS hδChart
      hOrbit hChart hw hv hHigh hVelHigh
  exact ⟨V,G,a,v₀,U,ha,haR,hv₀,hTrace,z₀,u,hz₀,hPrices,haN,haH,hvH,hComparison,hWHigh,hVHigh,haS⟩

theorem eventually_exists_carrierLocalized_uncut_comparison_uniform (c : Constants)
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B ρ T : ℝ} (hB : 0 ≤ B)
    (hρ : 0 < ρ) (hρT : ρ < T) {rIn rOut : ℝ} (hIn : 0 < rIn) (hOut : rIn < rOut) :
    ∃ B₀ A : ℝ, 0 ≤ B₀ ∧ 0 ≤ A ∧ ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    ∃ H L : ℝ≥0∞, H < ∞ ∧ L < ∞ ∧
    ∀ d : CarrierData, CarrierInput S Q B d →
    ∃ a₀ : ℝ → Aux, ∃ E : CarrierEntranceSlice c Q d a₀,
    auxPrice Q 45 a₀ (A * weakScale S ^ 2) ∧ CarrierEntranceGraph Q S A a₀ ∧
    ∀ (p : Space3) (β : ContDiffBump p), β.rIn = rIn → β.rOut = rOut →
    ∃ (V : ReducedComponent → ModeDensity) (G : ReducedRate → ModeDensity)
      (a : ReducedComponent → HarmonicLp 1) (v₀ : ReducedRate → CylinderL2)
      (U : CarrierUncutEvolution c P M Q ρ a v₀),
      (∀ j l, sourceDensity 2 (a j) l =ᵐ[volume] V j l) ∧
      (∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j))) ∧
      (∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun q => G k q.1 q.2) ∧
      E.AgreesOn V G (ball p β.rIn) ∧
      ∃ (z₀ : ReducedComponent → CylinderL2) (u : ℕ → ℝ → CylinderReducedState),
        (∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun q => V j q.1 q.2) ∧
        CarrierLocalizedEntrancePrices S Q B₀ a z₀ v₀ V G ∧
        (∀ j, ‖a j‖ ≤ B₀ * weakScale S) ∧
        (∀ j, carrierRescaledNorm (S ^ (-1/2000 : ℝ)) 5 (sourceDensity 2 (a j)) ≤
          ENNReal.ofReal (B₀ * (weakScale S)^2)) ∧
        (∀ k, carrierRescaledNorm (S ^ (-1/2000 : ℝ)) 5 (fun l ξ => v₀ k (l,ξ)) ≤
          ENNReal.ofReal (B₀ * weakScale S)) ∧
        CarrierUncutComparison S B₀ U u ∧
        (∀ t ∈ Icc (-ρ) ρ, ∀ b,
          eLpNorm (cylinderWeightedMode 5 (fun l k => U.state t b (l,k))) 2 phaseFrequencyMeasure ≤ H) ∧
        (∀ t ∈ Icc (-ρ) ρ, ∀ b,
          eLpNorm (cylinderWeightedMode 2 (fun l k => U.derivative t b (l,k))) 2 phaseFrequencyMeasure ≤ L) ∧
        (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) := by
  obtain ⟨B₀, A, hB₀, hA, hSelect⟩ :=
    eventually_exists_carrierLocalized_uncut_comparison_of_stationaryWindow c P M hB (carrierStationaryWindow c B hB) hρ hρT hIn hOut
  refine ⟨B₀, A, hB₀, hA, hSelect.mono ?_⟩
  intro S hS Q hSQ hQ
  obtain ⟨H, L, hH, hL, hData⟩ := hS Q hSQ hQ
  refine ⟨H, L, hH, hL, ?_⟩
  intro d hd
  obtain ⟨a₀, E, hAux, hGraph, _, hLocal⟩ := hData d hd
  exact ⟨a₀, E, hAux, hGraph, hLocal⟩

/-- Fixed-buffer form of the common-entrance uncut comparison. -/
theorem eventually_exists_carrierLocalized_uncut_comparison (c : Constants)
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B ρ T : ℝ} (hB : 0 ≤ B)
    (hρ : 0 < ρ) (hρT : ρ < T) {p : Space3} (β : ContDiffBump p) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    ∀ d : CarrierData, CarrierInput S Q B d →
    ∃ (V : ReducedComponent → ModeDensity) (G : ReducedRate → ModeDensity)
      (a : ReducedComponent → HarmonicLp 1) (v₀ : ReducedRate → CylinderL2)
      (U : CarrierUncutEvolution c P M Q ρ a v₀),
      (∀ j l, sourceDensity 2 (a j) l =ᵐ[volume] V j l) ∧
      (∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j))) ∧
      (∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun q => G k q.1 q.2) ∧
      (∃ a₀ : ℝ → Aux, ∀ t, ∃ y : Amp, ∃ Z : Development, CylinderInitialSlice c (a₀ t) y Z ∧
        (∀ i, position y i = alongCarrier Q t (d.q i) ∧ velocity y i = alongCarrier Q t (d.p i)) ∧
        (∀ j x, x ∈ ball p β.rIn → evalMode Q (V j) t x = (carrierField Z j (-1,x) : ℂ)) ∧
        (∀ (k : ReducedRate) x, x ∈ ball p β.rIn →
          evalMode Q (G k) t x = (d4 (carrierField Z k.2) k.1 (-1,x) : ℂ))) ∧
      ∃ (z₀ : ReducedComponent → CylinderL2) (u : ℕ → ℝ → CylinderReducedState),
        (∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun q => V j q.1 q.2) ∧
        CarrierLocalizedEntrancePrices S Q B₀ a z₀ v₀ V G ∧
        (∀ j, ‖a j‖ ≤ B₀ * weakScale S) ∧
        (∀ j, carrierRescaledNorm (S ^ (-1/2000 : ℝ)) 5 (sourceDensity 2 (a j)) ≤
          ENNReal.ofReal (B₀ * (weakScale S)^2)) ∧
        (∀ k, carrierRescaledNorm (S ^ (-1/2000 : ℝ)) 5 (fun l ξ => v₀ k (l,ξ)) ≤
          ENNReal.ofReal (B₀ * weakScale S)) ∧
        CarrierUncutComparison S B₀ U u ∧
        (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) := by
  obtain ⟨B₀,_,hB₀,_,h⟩ := eventually_exists_carrierLocalized_uncut_comparison_uniform c P M hB hρ hρT
    β.rIn_pos β.rIn_lt_rOut
  refine ⟨B₀,hB₀,h.mono ?_⟩
  intro S hS Q hSQ hQmax d hd
  obtain ⟨_,_,_,_,hData⟩ := hS Q hSQ hQmax
  obtain ⟨a₀,E,_,_,hLocal⟩ := hData d hd
  obtain ⟨V,G,a,v₀,U,ha,haR,hv₀,hTrace,z₀,u,hz₀,hPrices,haN,haH,hvH,hu,_,_,haS⟩ := hLocal p β rfl rfl
  exact ⟨V,G,a,v₀,U,ha,haR,hv₀,⟨a₀,E.localizedTrace hTrace⟩,z₀,u,hz₀,hPrices,haN,haH,hvH,hu,haS⟩

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
/-- For every sufficiently large carrier scale in the original Q
window, the exact localized entrance admits an actual uncut reduced
evolution on any fixed closed signed comparison interval inside the
finite-cutoff continuation interval. -/
theorem eventually_exists_carrierLocalized_uncut (c : Constants)
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B ρ T : ℝ} (hB : 0 ≤ B)
    (hρ : 0 < ρ) (hρT : ρ < T) {p : Space3} (β : ContDiffBump p) :
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    ∀ d : CarrierData, CarrierInput S Q B d →
    ∃ (V : ReducedComponent → ModeDensity) (G : ReducedRate → ModeDensity)
      (a : ReducedComponent → HarmonicLp 1) (v₀ : ReducedRate → CylinderL2)
      (_ : CarrierUncutEvolution c P M Q ρ a v₀),
      (∀ j l, sourceDensity 2 (a j) l =ᵐ[volume] V j l) ∧
      (∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j))) ∧
      (∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun q => G k q.1 q.2) ∧
      ∃ a₀ : ℝ → Aux, ∀ t, ∃ y : Amp, ∃ Z : Development, CylinderInitialSlice c (a₀ t) y Z ∧
        (∀ i, position y i = alongCarrier Q t (d.q i) ∧ velocity y i = alongCarrier Q t (d.p i)) ∧
        (∀ j x, x ∈ ball p β.rIn → evalMode Q (V j) t x = (carrierField Z j (-1,x) : ℂ)) ∧
        (∀ (k : ReducedRate) x, x ∈ ball p β.rIn →
          evalMode Q (G k) t x = (d4 (carrierField Z k.2) k.1 (-1,x) : ℂ)) := by
  obtain ⟨_,_,h⟩ := eventually_exists_carrierLocalized_uncut_comparison c P M hB hρ hρT β
  refine h.mono fun S hS Q hSQ hQmax d hd => ?_
  obtain ⟨V,G,a,v₀,U,ha,haR,hv₀,hTrace,_⟩ := hS Q hSQ hQmax d hd
  exact ⟨V,G,a,v₀,U,ha,haR,hv₀,hTrace⟩

end QG.Scalar.Geometry.AuxiliaryPrice
