import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierFullResidualPrice
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedContinuationChart

/-! Ordinary residual and derivative L¹ bounds on the reached order-ten chart. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private modeConjugateSymmetric_configurationSources from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealField
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace

set_option maxRecDepth 6500 in
set_option maxHeartbeats 12000000 in
/-- The reached order-ten caps control the ordinary order-two residual, the
compressed velocity in ordinary orders two and four, and the time and shifted
spatial rates in Fourier L¹ uniformly in cutoff, state and date. -/
theorem eventually_carrierReachedResidual_prices_of_entrance_reserve {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {s : ℕ} (hs : s ≤ 3)
    {R : ℝ} (hR : 1 ≤ R) :
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, ∃ Hres Vres Dt Dx : ℝ, 0 ≤ Hres ∧ 0 ≤ Vres ∧ 0 ≤ Dt ∧ 0 ≤ Dx ∧
      let ε := S^(-1/2000 : ℝ)
      let μ := weakScale S
      let cap := S^(1/100 : ℝ)
      ∀ {B₀ : ℝ}, 0 ≤ B₀ → ∀ (n : ℕ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState),
      let Z := configurationSources s n a u
      let B := carrierRateBlock (cylinderUndividedTimeTail P M s Z)
      let A := fun i => carrierRateBlock (cylinderUndividedSpaceTail P M s Z i)
      let K := fun i => carrierRateBlock (cylinderUndividedSpaceFlat i)
      let v := cylinderCompressedField P M s n Q a u
      let f := cylinderCarrierFullForcing P M s n a u
      let E := Real.sqrt (carrierSymmetricEnergySq ε 5 n (cylinderUndividedTimeTail P M s Z)
        (fun k => u (.inr k)))
      let H := B₀*μ^2 + carrierReachedConfigurationHigh ε 5 n u
      (∀ j, ‖a j‖ ≤ R*μ) →
      (∀ j, carrierRescaledNorm ε 5 (sourceDensity s (a j)) ≤ ENNReal.ofReal (B₀*μ^2)) →
      (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
      (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) →
      u.FourierReal → u.MetricSymmetric →
      (∀ b, cylinderCut n (u b) = u b) →
      E ≤ cap*μ → H ≤ cap*μ^2 →
      (∀ b, eLpNorm (cylinderWeightedMode 1 (fun l ξ =>
        cylinderMatrixCutoffResidual Q n K A B u v f b (l,ξ))) 2 phaseFrequencyMeasure ≤
          ENNReal.ofReal Hres) ∧
      (∀ b, eLpNorm (cylinderWeightedMode 1 (fun l ξ => v b (l,ξ))) 2 phaseFrequencyMeasure ≤
          ENNReal.ofReal Vres) ∧
      (∀ b, eLpNorm (⇑(v b)) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal Dt) ∧
      (∀ i b, eLpNorm (⇑(cylinderCutDerivative Q n i (u b))) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal Dx) ∧
      (∀ b, eLpNorm (cylinderWeightedMode 2 (fun l ξ => v b (l,ξ))) 2 phaseFrequencyMeasure ≤
          ENNReal.ofReal Vres) := by
  obtain ⟨δ,hδ,hRes⟩ := exists_eventually_carrierFullResidual_orderTwo_and_derivativeL1_and_velocityL2_le P M s
  obtain ⟨δrow,hδrow,hRows⟩ := exists_norm_cylinderUndividedRows_le_near_flat P M s
    (show (0 : ℝ) < 1/32 by norm_num)
  have hFit := eventually_carrierConfigurationSources_projected_orderTen_fits P M hs
    hR (lt_min hδ hδrow)
  filter_upwards [hRes,hFit,eventually_ge_atTop (1 : ℝ)] with S hRes hFit hS
  intro Q
  obtain ⟨Hres,Vres,Dt,Dx,hHres,hVres,hDt,hDx,hRes⟩ := hRes Q
  refine ⟨Hres,Vres,Dt,Dx,hHres,hVres,hDt,hDx,?_⟩
  intro ε μ cap B₀ hB₀ n a u Z B A K v f E H ha haHigh haReal haSymm huReal huSymm hCut hE hH
  have hμ : 0 ≤ μ := weakScale_nonneg hS
  have hcap : 0 ≤ cap := Real.rpow_nonneg (zero_le_one.trans hS) _
  have hH₀ : 0 ≤ B₀*μ^2 := mul_nonneg hB₀ (sq_nonneg _)
  have hHcut : carrierReachedConfigurationHigh ε 5 n u ≤ cap*μ^2 :=
    (le_add_of_nonneg_left hH₀).trans hH
  obtain ⟨hZ,hP,hM,hMass⟩ := hFit n a u ha hHcut
  have hTimeRows : (∑ b, ∑ k, ‖cylinderUndividedTimeTail P M s Z b k‖) ≤ 1/2 := by
    have hRow := (hRows Z (hZ.trans_le (min_le_right _ _))).2.1
    calc
      _ ≤ ∑ _ : Index, (4 : ℝ)*(1/32) := Finset.sum_le_sum fun b _ => hRow b
      _ = _ := by simp [Index,Finset.sum_const]; norm_num
  have hSymm b k : cylinderUndividedTimeTail P M s Z b k = cylinderUndividedTimeTail P M s Z k b := by
    let z θ x := reachedConfigurationReadout s n 0 θ x a u
    exact cylinderUndividedTimeTail_symm P M s hP hM z
      (fun θ x j => evalMode_eq_ofReal_re
        (modeConjugateSymmetric_configurationSources s n a haReal u huReal j) θ x)
      (fun θ x k => reducedTaylor_readout_mem_eball_of_fits P s Z hP 0 θ x k)
      (reachedConfigurationReadout_mem_mass_eball M s n a u hM 0)
      (reachedConfigurationReadout_reducedInverse_symm s n a u haSymm huSymm 0) b k
  have hZHigh (j : ReducedComponent) : carrierRescaledNorm ε 5 (sourceDensity s (Z j)) ≤
      ENNReal.ofReal (cap*μ^2) :=
    (carrierReachedConfigurationHigh_bounds_source ε 5 s n a u (fun j => hCut (.inl j))
      hH₀ haHigh j).trans (ENNReal.ofReal_le_ofReal hH)
  have huHigh (b : ReducedState) : carrierRescaledNorm ε 5 (fun l ξ => u b (l,ξ)) ≤
      ENNReal.ofReal (2*cap*μ+cap*μ^2) := by
    rcases b with j | k
    · have h := carrierReachedConfigurationHigh_bounds ε 5 n u j
      rw [hCut (.inl j)] at h
      exact h.trans (ENNReal.ofReal_le_ofReal (hHcut.trans (le_add_of_nonneg_left (by positivity))))
    · have h := enorm_carrierSymmetricEnergySq_controls_rate ε 5 n
        (cylinderUndividedTimeTail P M s Z) (fun k => u (.inr k)) hTimeRows k
      rw [hCut (.inr k)] at h
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hE (by norm_num)).trans (le_add_of_nonneg_right (by positivity))
  exact hRes n a u (hZ.trans_le (min_le_left _ _)) (hMass.trans (by norm_num)) hSymm hZHigh huHigh hCut

theorem eventually_carrierReachedResidual_and_derivativeL1_and_velocityL2_of_bootstrap {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {s : ℕ} (hs : s ≤ 3)
    {B₀ : ℝ} (hB₀ : 0 ≤ B₀) :
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, ∃ Hres Vres Dt Dx : ℝ, 0 ≤ Hres ∧ 0 ≤ Vres ∧ 0 ≤ Dt ∧ 0 ≤ Dx ∧
      let ε := S^(-1/2000 : ℝ)
      let μ := weakScale S
      let cap := S^(1/100 : ℝ)
      ∀ (n : ℕ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState),
      let Z := configurationSources s n a u
      let B := carrierRateBlock (cylinderUndividedTimeTail P M s Z)
      let A := fun i => carrierRateBlock (cylinderUndividedSpaceTail P M s Z i)
      let K := fun i => carrierRateBlock (cylinderUndividedSpaceFlat i)
      let v := cylinderCompressedField P M s n Q a u
      let f := cylinderCarrierFullForcing P M s n a u
      let E := Real.sqrt (carrierSymmetricEnergySq ε 5 n (cylinderUndividedTimeTail P M s Z)
        (fun k => u (.inr k)))
      let H := B₀*μ^2 + carrierReachedConfigurationHigh ε 5 n u
      (∀ j, ‖a j‖ ≤ B₀*μ) →
      (∀ j, carrierRescaledNorm ε 5 (sourceDensity s (a j)) ≤ ENNReal.ofReal (B₀*μ^2)) →
      (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
      (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) →
      u.FourierReal → u.MetricSymmetric →
      (∀ b, cylinderCut n (u b) = u b) →
      E ≤ cap*μ → H ≤ cap*μ^2 →
      (∀ b, eLpNorm (cylinderWeightedMode 1 (fun l ξ =>
        cylinderMatrixCutoffResidual Q n K A B u v f b (l,ξ))) 2 phaseFrequencyMeasure ≤
          ENNReal.ofReal Hres) ∧
      (∀ b, eLpNorm (cylinderWeightedMode 1 (fun l ξ => v b (l,ξ))) 2 phaseFrequencyMeasure ≤
          ENNReal.ofReal Vres) ∧
      (∀ b, eLpNorm (⇑(v b)) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal Dt) ∧
      (∀ i b, eLpNorm (⇑(cylinderCutDerivative Q n i (u b))) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal Dx) ∧
      (∀ b, eLpNorm (cylinderWeightedMode 2 (fun l ξ => v b (l,ξ))) 2 phaseFrequencyMeasure ≤
          ENNReal.ofReal Vres) := by
  filter_upwards [eventually_carrierReachedResidual_prices_of_entrance_reserve P M hs (le_max_left (1 : ℝ) B₀),
    eventually_ge_atTop (1 : ℝ)] with S h hS
  intro Q
  obtain ⟨Hres,Vres,Dt,Dx,hHres,hVres,hDt,hDx,hRes⟩ := h Q
  refine ⟨Hres,Vres,Dt,Dx,hHres,hVres,hDt,hDx,?_⟩
  intro ε μ cap n a u Z B A K v f E H ha
  exact hRes hB₀ n a u (fun j => (ha j).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (weakScale_nonneg hS)))

theorem eventually_carrierReachedResidual_and_derivativeL1_of_bootstrap {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {s : ℕ} (hs : s ≤ 3)
    {B₀ : ℝ} (hB₀ : 0 ≤ B₀) :
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, ∃ Hres Vres Dt Dx : ℝ, 0 ≤ Hres ∧ 0 ≤ Vres ∧ 0 ≤ Dt ∧ 0 ≤ Dx ∧
      let ε := S^(-1/2000 : ℝ)
      let μ := weakScale S
      let cap := S^(1/100 : ℝ)
      ∀ (n : ℕ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState),
      let Z := configurationSources s n a u
      let B := carrierRateBlock (cylinderUndividedTimeTail P M s Z)
      let A := fun i => carrierRateBlock (cylinderUndividedSpaceTail P M s Z i)
      let K := fun i => carrierRateBlock (cylinderUndividedSpaceFlat i)
      let v := cylinderCompressedField P M s n Q a u
      let f := cylinderCarrierFullForcing P M s n a u
      let E := Real.sqrt (carrierSymmetricEnergySq ε 5 n (cylinderUndividedTimeTail P M s Z)
        (fun k => u (.inr k)))
      let H := B₀*μ^2 + carrierReachedConfigurationHigh ε 5 n u
      (∀ j, ‖a j‖ ≤ B₀*μ) →
      (∀ j, carrierRescaledNorm ε 5 (sourceDensity s (a j)) ≤ ENNReal.ofReal (B₀*μ^2)) →
      (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
      (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) →
      u.FourierReal → u.MetricSymmetric →
      (∀ b, cylinderCut n (u b) = u b) →
      E ≤ cap*μ → H ≤ cap*μ^2 →
      (∀ b, eLpNorm (cylinderWeightedMode 1 (fun l ξ =>
        cylinderMatrixCutoffResidual Q n K A B u v f b (l,ξ))) 2 phaseFrequencyMeasure ≤
          ENNReal.ofReal Hres) ∧
      (∀ b, eLpNorm (cylinderWeightedMode 1 (fun l ξ => v b (l,ξ))) 2 phaseFrequencyMeasure ≤
          ENNReal.ofReal Vres) ∧
      (∀ b, eLpNorm (⇑(v b)) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal Dt) ∧
      (∀ i b, eLpNorm (⇑(cylinderCutDerivative Q n i (u b))) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal Dx) := by
  have h := eventually_carrierReachedResidual_and_derivativeL1_and_velocityL2_of_bootstrap P M hs hB₀
  filter_upwards [h] with S h
  intro Q
  obtain ⟨Hres,Vres,Dt,Dx,hHres,hVres,hDt,hDx,h⟩ := h Q
  refine ⟨Hres,Vres,Dt,Dx,hHres,hVres,hDt,hDx,?_⟩
  intro _ε _μ _cap n a u Z B A K v f E H ha haHigh haReal haSymm huReal huSymm hCut hE hH
  obtain ⟨hRes,hVel,hTime,hSpace,_⟩ := h n a u ha haHigh haReal haSymm huReal huSymm hCut hE hH
  exact ⟨hRes,hVel,hTime,hSpace⟩

theorem eventually_carrierReachedResidual_orderTwo_of_bootstrap {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {s : ℕ} (_hs : 2 ≤ s) (hs' : s ≤ 3)
    {B₀ : ℝ} (hB₀ : 0 ≤ B₀) :
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, ∃ Hres Vres : ℝ, 0 ≤ Hres ∧ 0 ≤ Vres ∧
      let ε := S^(-1/2000 : ℝ)
      let μ := weakScale S
      let cap := S^(1/100 : ℝ)
      ∀ (n : ℕ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState),
      let Z := configurationSources s n a u
      let B := carrierRateBlock (cylinderUndividedTimeTail P M s Z)
      let A := fun i => carrierRateBlock (cylinderUndividedSpaceTail P M s Z i)
      let K := fun i => carrierRateBlock (cylinderUndividedSpaceFlat i)
      let v := cylinderCompressedField P M s n Q a u
      let f := cylinderCarrierFullForcing P M s n a u
      let E := Real.sqrt (carrierSymmetricEnergySq ε 5 n (cylinderUndividedTimeTail P M s Z)
        (fun k => u (.inr k)))
      let H := B₀*μ^2 + carrierReachedConfigurationHigh ε 5 n u
      (∀ j, ‖a j‖ ≤ B₀*μ) →
      (∀ j, carrierRescaledNorm ε 5 (sourceDensity s (a j)) ≤ ENNReal.ofReal (B₀*μ^2)) →
      (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
      (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) →
      u.FourierReal → u.MetricSymmetric →
      (∀ b, cylinderCut n (u b) = u b) →
      E ≤ cap*μ → H ≤ cap*μ^2 →
      (∀ b, eLpNorm (cylinderWeightedMode 1 (fun l ξ =>
        cylinderMatrixCutoffResidual Q n K A B u v f b (l,ξ))) 2 phaseFrequencyMeasure ≤
          ENNReal.ofReal Hres) ∧
      (∀ b, eLpNorm (cylinderWeightedMode 1 (fun l ξ => v b (l,ξ))) 2 phaseFrequencyMeasure ≤
          ENNReal.ofReal Vres) := by
  have h := eventually_carrierReachedResidual_and_derivativeL1_of_bootstrap P M hs' hB₀
  filter_upwards [h] with S h
  intro Q
  obtain ⟨Hres,Vres,_,_,hHres,hVres,_,_,h⟩ := h Q
  refine ⟨Hres,Vres,hHres,hVres,?_⟩
  intro _ε _μ _cap n a u Z B A K v f E H ha haHigh haReal haSymm huReal huSymm hCut hE hH
  have hp := h n a u ha haHigh haReal haSymm huReal huSymm hCut hE hH
  exact ⟨hp.1,hp.2.1⟩

end QG.Scalar.Geometry.AuxiliaryPrice
