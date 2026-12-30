import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffineCoefficientPrice
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffineFullResidual
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedResidualOnChart

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private modeConjugateSymmetric_configurationSources from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealField
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace
open private massTaylor_readout_mem_eball_of_fits from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedContinuationChart

set_option maxRecDepth 6500 in
set_option maxHeartbeats 12000000 in
/-- The reached order-ten caps control the ordinary order-two residual, the
compressed velocity in ordinary orders two and four, and the time and shifted
spatial rates in Fourier L¹ uniformly in cutoff, state and date. -/
theorem eventually_carrierReachedResidual_and_rates_of_affine_bootstrap {c : Constants}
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
      (∀ j, modeSourceNorm 8 1 (sourceDensity s (a j)) ≤ ENNReal.ofReal (B₀*μ^2)) →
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
  obtain ⟨δ,K₀,hδ,hK₀,hCoeff⟩ := exists_cylinderUndividedCoefficient_affine_multiplier_prices P M
  have hRes := eventually_carrierFullResidual_of_affine_multiplier_prices P M s hK₀
  obtain ⟨δrow,hδrow,hRows⟩ := exists_norm_cylinderUndividedRows_le_near_flat P M s
    (show (0 : ℝ) < 1/32 by norm_num)
  let d := min δrow (min δ 1).toReal
  have hd : 0 < d := lt_min hδrow (ENNReal.toReal_pos (lt_min hδ zero_lt_one).ne'
    ((min_le_right δ 1).trans_lt ENNReal.one_lt_top).ne)
  have hdBorn : ENNReal.ofReal d ≤ δ := by
    refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ?_
    rw [ENNReal.ofReal_toReal ((min_le_right δ 1).trans_lt ENNReal.one_lt_top).ne]
    exact min_le_left _ _
  have hFit := eventually_carrierConfigurationSources_projected_orderTen_fits P M hs
    (le_max_left (1 : ℝ) B₀) hd
  have hNear := eventually_cylinderCompressed_nearFlat P M s
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hNear
  have hSmall := (weakScale_tendsto_zero.const_mul B₀)
  simp only [mul_zero] at hSmall
  have hEntryLim : Tendsto (fun S : ℝ => B₀ * weakScale S ^ 2) atTop (𝓝 0) := by
    simpa using (weakScale_tendsto_zero.pow 2).const_mul B₀
  have hEntry := (hEntryLim.eventually_lt_const hd).mono fun _ h => ENNReal.ofReal_le_ofReal h.le
  filter_upwards [hRes,hFit,eventually_ge_atTop (1 : ℝ),hSmall.eventually_lt_const hr,hEntry]
    with S hRes hFit hS haSmall hEntrySmall
  intro Q
  obtain ⟨Hres,Vres,Dt,Dx,hHres,hVres,hDt,hDx,hRes⟩ := hRes Q
  refine ⟨Hres,Vres,Dt,Dx,hHres,hVres,hDt,hDx,?_⟩
  intro ε μ cap n a u Z B A K v f E H ha haHigh haReal haSymm huReal huSymm hCut hE hH
  have hμ : 0 ≤ μ := weakScale_nonneg hS
  have hcap : 0 ≤ cap := Real.rpow_nonneg (zero_le_one.trans hS) _
  have hH₀ : 0 ≤ B₀*μ^2 := mul_nonneg hB₀ (sq_nonneg _)
  have hHcut : carrierReachedConfigurationHigh ε 5 n u ≤ cap*μ^2 :=
    (le_add_of_nonneg_left hH₀).trans hH
  obtain ⟨hZ,hP,hM,hMass⟩ := hFit n a u (fun j => (ha j).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hμ)) hHcut
  have hTimeRows : (∑ b, ∑ k, ‖cylinderUndividedTimeTail P M s Z b k‖) ≤ 1/2 := by
    have hRow := (hRows Z (hZ.trans_le (min_le_left _ _))).2.1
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
  have hPaMa : P.Fits s a ∧ M.Fits s a := by
    have haBall : a ∈ ball (0 : ReducedComponent → HarmonicLp 1) r := by
      rw [mem_ball, dist_zero_right]
      exact ((pi_norm_le_iff_of_nonneg (mul_nonneg hB₀ hμ)).mpr ha).trans_lt haSmall
    exact ⟨(hBall haBall).1,(hBall haBall).2.1⟩
  have hRealZ := modeConjugateSymmetric_configurationSources s n a haReal u huReal
  have hF (X : ReducedComponent → HarmonicLp 1) (hPX : P.Fits s X) (hMX : M.Fits s X)
      (θ : ℝ) (x : Space3) :
      let z j := (evalMode 0 (sourceDensity s (X j)) θ x).re
      (∀ k, z ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) ∧
      z ∈ eball (0 : ReducedComponent → ℝ) M.radius :=
    ⟨fun k => reducedTaylor_readout_mem_eball_of_fits P s X hPX 0 θ x k,
      massTaylor_readout_mem_eball_of_fits M s X hMX 0 θ x⟩
  have hLow (j : ReducedComponent) : modeSourceNorm 0 1 (sourceDensity s (Z j)) ≤ ENNReal.ofReal d := by
    refine (modeSourceNorm_order_mono (Nat.zero_le s) 1 _).trans ?_
    rw [modeSourceNorm_sourceDensity, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((norm_le_pi_norm Z j).trans hZ.le)
  have h₀ : ENNReal.ofReal (B₀*μ^2) ≤ ENNReal.ofReal d :=
    hEntrySmall
  have hε : 0 < ε := Real.rpow_pos_of_pos (zero_lt_one.trans_le hS) _
  have hε₁ : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS (by norm_num)
  have hCoe (q : Option ReducedCoefficient) :
      cylinderRescaledL1Price ε 2 (cylinderUndividedCoefficient P M s Z q) ≤
        ENNReal.ofReal (ε ^ (-3/2 : ℝ)) * (K₀ * ENNReal.ofReal (cap*μ^2)) := by
    refine (hCoeff hε hε₁ s n a u hdBorn h₀ hP hM hPaMa.1 hPaMa.2
      hRealZ haReal (hF Z hP hM) (hF a hPaMa.1 hPaMa.2) hLow haHigh q).trans ?_
    have hU : 0 ≤ carrierReachedConfigurationHigh ε 5 n u := norm_nonneg _
    rw [← ENNReal.ofReal_add hH₀ hU]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hH))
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
  exact hRes n a u (hMass.trans (by norm_num)) hSymm hCoe huHigh hCut

end QG.Scalar.Geometry.AuxiliaryPrice
