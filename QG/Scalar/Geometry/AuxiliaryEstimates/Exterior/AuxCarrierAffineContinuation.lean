import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenLowBootstrap
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenCoupledSigned
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenSignedMixedEntrance
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenInitialCaps
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenOrbitContinuity
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedContinuationChart

/-! Finite-cutoff continuation in the affine chart at order 44. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal InnerProductSpace Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cylinderStateCut from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierCutoffReachedCriterion
open private contDiffAt_configurationSources from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedFlow
open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private cylinder_ae_of_mode from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout
open private measurable_cylinderL2Density from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierConfigurationPrices

open private contDiffAt_cylinderUndividedCoefficient from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalCoefficientDerivatives
open private carrierEnergyColumn from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierSymmetricEnergyBudget

set_option maxHeartbeats 2300000 in
private theorem continuousOn_affineCarrierReached_energy {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s n m : ℕ) (ε : ℝ)
    (a : ReducedComponent → HarmonicLp 1) (U : Set CylinderReducedState)
    (hU : ∀ u ∈ U, P.Fits s (configurationSources s n a u) ∧ M.Fits s (configurationSources s n a u)) :
    ContinuousOn (fun u => Real.sqrt (carrierSymmetricEnergySq ε m n
      (cylinderUndividedTimeTail P M s (configurationSources s n a u)) (fun k => u (.inr k)))) U := by
  have hTime (b k : Index) : ContinuousOn (fun u => cylinderUndividedTimeTail P M s
        (configurationSources s n a u) b k) U := by
    intro u hu
    induction b using Fin.cases <;> induction k using Fin.cases
    · exact ((contDiffAt_cylinderUndividedCoefficient P M s _ (hU u hu).1 (hU u hu).2 none).continuousAt.comp
        (contDiffAt_configurationSources s n a u).continuousAt).continuousWithinAt
    · exact continuousWithinAt_const
    · exact continuousWithinAt_const
    · exact ((contDiffAt_cylinderUndividedCoefficient P M s _ (hU u hu).1 (hU u hu).2 (some (.inl (_, _)))).continuousAt.comp
        (contDiffAt_configurationSources s n a u).continuousAt).continuousWithinAt
  apply Real.continuous_sqrt.comp_continuousOn
  unfold carrierSymmetricEnergySq carrierEnergyColumn
  refine continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun I _ =>
    continuousOn_finsetSum _ fun b _ => continuousOn_finsetSum _ fun k _ => ?_
  have hJet (d : Index) : Continuous (fun u : CylinderReducedState => cylinderRescaledCutJet ε I n (u (.inr (d,j)))) :=
    (cylinderRescaledCutJet ε I n).continuous.comp (continuous_apply _)
  have hBlock : ContinuousOn (fun u => cylinderMatrixTimeBlock n (cylinderUndividedTimeTail P M s
      (configurationSources s n a u)) b k) U :=
    continuousOn_const.add ((cylinderTimePerturbation n).continuous.comp_continuousOn (hTime b k))
  exact Complex.continuous_re.comp_continuousOn
    ((hJet b).continuousOn.inner (hBlock.clm_apply (hJet k).continuousOn))

set_option maxRecDepth 6500 in
set_option maxHeartbeats 18000000 in
theorem eventually_exists_carrierAffineCutoff_reached_fortyFour
    {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    {B B₀ Binit T L₀ γ β : ℝ} {C₁ : ℝ≥0∞}
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1/2000) (hβ : 0 < β) (hβ₁ : β < 1/100)
    (hB : 0 ≤ B) (hB₀ : 0 ≤ B₀) (hBinit : 0 ≤ Binit) (hC₁ : C₁ < ⊤)
    (hT : 0 < T) (hL₀ : 0 ≤ L₀)
    {s : ℕ} (hs : 2 ≤ s) (hs₃ : s ≤ 3) :
    ∀ᶠ S : ℝ in atTop, ∀ (Q : ℝ), S ≤ Q → Q ≤ S*Real.log S^(1/20 : ℝ) →
    let ε := S ^ (-γ)
    let μ := weakScale S
    ∀ᶠ n : ℕ in atTop,
    ∀ (a : ReducedComponent → HarmonicLp 1)
      (z₀ : ReducedComponent → CylinderL2) (v₀ : ReducedRate → CylinderL2)
      (gTail : Axis → ReducedComponent → CylinderL2) (V G : ReducedComponent → ModeDensity),
    (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) →
    (∀ k, cylinderRealityReflection (v₀ k) = v₀ k) →
    (∀ b (i j : Index), v₀ (b,.inl (i,j)) = v₀ (b,.inl (j,i))) →
    (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
    (∀ j, modeSourceNorm 1 1 (sourceDensity s (a j)) < ∞) →
    P.Fits s a → M.Fits s a →
    (∀ j, modeSourceNorm 44 1 (sourceDensity s (a j)) ≤ ENNReal.ofReal (L₀*μ^2)) →
    (∀ θ x, let y j := (evalMode 0 (sourceDensity s (a j)) θ x).re
      (∀ k, y ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) ∧
      y ∈ eball (0 : ReducedComponent → ℝ) M.radius) →
    (∀ i k, modeSourceNorm 44 1 (liftedCoefficientInputs s Q i a k) ≤ ENNReal.ofReal (B*μ)) →
    (∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity s (a j)) l) →
    (∀ (i : Axis) j, eLpNorm (cylinderWeightedMode 4 (fun l ξ => v₀ (i.succ,j) (l,ξ)))
      2 phaseFrequencyMeasure ≤ ENNReal.ofReal B₀) →
    (∀ j l, Measurable (V j l)) → (∀ j l, Measurable (G j l)) →
    (∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun p => V j p.1 p.2) →
    (∀ j, ⇑(v₀ (0,j)) =ᵐ[phaseFrequencyMeasure] fun p => G j p.1 p.2) →
    (∀ j, modeSourceNorm 45 2 (V j) ≤ ENNReal.ofReal (B * μ^2)) →
    (∀ j, CarrierSlowBound Q 2 (G j) (ENNReal.ofReal (B * μ^2))) →
    (∀ j, modeSourceNorm 1 1 (G j) ≤ ENNReal.ofReal (Binit*μ)) →
    (∀ j, CarrierSlowBound Q 1 (G j) (C₁ * ENNReal.ofReal (μ^2))) →
    (∀ j (i : Axis), cylinderCut n (v₀ (i.succ,j)) =
      cylinderCutDerivative Q n i (cylinderCut n (z₀ j)) + cylinderCut n (gTail i j)) →
    (∀ i j, carrierRescaledNorm ε 22 (fun l ξ => cylinderCut n (gTail i j) (l,ξ)) ≤
      ENNReal.ofReal (B * μ^2)) →
    (∀ k, carrierRescaledNorm ε 22 (fun l ξ => v₀ k (l,ξ)) ≤ ENNReal.ofReal (B*μ)) →
    ∃ u : ℝ → CylinderReducedState,
      u 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k)) ∧
      ∀ t ∈ Ioo (-T) T,
        let Z := configurationSources s n a (u t)
        let E := Real.sqrt (carrierSymmetricEnergySq ε 22 n (cylinderUndividedTimeTail P M s Z)
          (fun k => u t (.inr k)))
        let H := B*μ^2 + carrierReachedConfigurationHigh ε 22 n (u t)
        HasDerivAt u (cylinderCompressedField P M s n Q a (u t)) t ∧
        (u t).FourierReal ∧ (u t).MetricSymmetric ∧ P.Fits s Z ∧ M.Fits s Z ∧
        ‖cylinderMassSource M s Z‖ ≤ 1/2 ∧
        (∑ b, ∑ k, ‖cylinderUndividedTimeTail P M s Z b k‖) ≤ 1/2 ∧
        (∀ k, cylinderCut n (u t k) = u t k) ∧
        (∀ j (i : Axis), u t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
          cylinderCutDerivative Q n i (u t (.inl j))) ∧
        E ≤ S^β*μ ∧ H ≤ S^β*μ^2 := by
  obtain ⟨δcrit,hδcrit,hContinue⟩ := exists_carrierCutoff_reached_of_strict_bootstrap P M s
  obtain ⟨δnear,hδnear,hNear⟩ := Metric.mem_nhds_iff.mp (eventually_cylinderCompressed_nearFlat P M s)
  obtain ⟨δrow,hδrow,hRows⟩ := exists_norm_cylinderUndividedRows_le_near_flat P M s
    (show (0 : ℝ) < 1/32 by norm_num)
  obtain ⟨G₀,CM,hG₀,hCM,hLow⟩ :=
    exists_eventually_carrierReached_bootstrap_low_prices_of_frozen_split P M hs hs₃ hT.le
      (hBinit.trans (le_max_left Binit B)) hL₀ hB₀ (half_pos hγ) hC₁
  obtain ⟨CE,CH,C,δF,hCE,hCH,hC,hδF,hSigned⟩ :=
    exists_eventually_carrierReachedHigh_signed_integral_bounds_of_newton_split
      P M hγ hγ₁ hB hB₀ hG₀ hT.le hCM hL₀ hs
  let dF := min 1 δF
  have hdF : 0 < dF := lt_min (by norm_num) hδF
  have hdFtop : dF < ∞ := (min_le_left _ _).trans_lt (by norm_num)
  let d := min δcrit (min δnear (min δrow dF.toReal))
  have hd : 0 < d := lt_min hδcrit (lt_min hδnear (lt_min hδrow
    (ENNReal.toReal_pos hdF.ne' hdFtop.ne)))
  have hFit := eventually_carrierConfigurationSources_projected_orderTen_fits P M hs₃
    (le_max_right L₀ (1 : ℝ)) (half_pos hd)
  filter_upwards [hFit,hLow,hSigned,eventually_carrierReached_initial_caps_fortyFour hB,
    eventually_carrierSignedEnergy_strict_bootstrap_frozen hC hCE hCH hT.le hβ,
    eventually_gt_atTop (1 : ℝ), weakScale_tendsto_zero.eventually_le_const zero_lt_one]
    with S hFit hLow hSigned hInit hBoot hS hμ₁
  intro Q hSQ hQmax ε μ
  let e := S ^ (-1/2000 : ℝ)
  let cap := S ^ (1/100 : ℝ)
  have he : 0 ≤ e := Real.rpow_nonneg (zero_lt_one.trans hS).le _
  have heε : e ≤ ε := Real.rpow_le_rpow_of_exponent_le hS.le (by linarith only [hγ₁])
  have hμ : 0 < μ := mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hS) _)
    (Real.rpow_pos_of_pos (Real.log_pos hS) _)
  have hQ : 0 ≤ Q := (zero_lt_one.trans hS).le.trans hSQ
  have hcap : 0 < cap := Real.rpow_pos_of_pos (zero_lt_one.trans hS) _
  have hβcap : S^β < cap := Real.rpow_lt_rpow_of_exponent_lt hS hβ₁
  filter_upwards [hLow Q hSQ hQmax,hSigned Q hSQ hQmax] with n hnLow hnSigned
  intro a z₀ v₀ gTail V G haS hvR hvS ha hMoment hPa hMa hFixed hBall hLift hMatch hEntry
    hV hG hz hv hV₀ hG₂ hGinit hGslow hgrad₀ hTail hInitialRates
  let x₀ : CylinderReducedState := Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k))
  let Z := configurationSources s n a
  let time w := cylinderUndividedTimeTail P M s (Z w)
  let E (w : CylinderReducedState) :=
    Real.sqrt (carrierSymmetricEnergySq ε 22 n (time w) (fun k => w (.inr k)))
  let Hcut := carrierReachedConfigurationHigh ε 22 n
  let H w := B*μ^2 + Hcut w
  let Ω : Set CylinderReducedState := Z ⁻¹' ball 0 d
  let Λ : Set CylinderReducedState := Z ⁻¹' closedBall 0 (d/2)
  let U := (Ω ∩ E ⁻¹' Iio (cap*μ)) ∩ H ⁻¹' Iio (cap*μ^2)
  let K := ((Λ ∩ E ⁻¹' Iic (S^β*μ)) ∩ H ⁻¹' Iic (S^β*μ^2)) ∩
    {w | cylinderStateCut n w = w}
  have hZcont : Continuous Z := continuous_iff_continuousAt.mpr
    (fun w => (contDiffAt_configurationSources s n a w).continuousAt)
  have hΛΩ : Λ ⊆ Ω := by
    intro w hw
    change Z w ∈ ball 0 d
    exact (closedBall_subset_ball (half_lt_self hd)) hw
  have hd_near : d ≤ δnear := by simp [d, min_le_iff]
  have hd_row : d ≤ δrow := by simp [d, min_le_iff]
  have hd_def : d ≤ dF.toReal := by simp [d, min_le_iff]
  have hΩ (w : CylinderReducedState) (hw : w ∈ Ω) :
      P.Fits s (Z w) ∧ M.Fits s (Z w) ∧ ‖cylinderMassSource M s (Z w)‖ < 1 := by
    have hz' : ‖Z w‖ < d := by simpa only [Ω, mem_preimage, mem_ball, dist_zero_right] using hw
    have hzNear : Z w ∈ ball 0 δnear := by
      simpa only [mem_ball, dist_zero_right] using hz'.trans_le hd_near
    obtain ⟨hp,hm,hMass⟩ := hNear hzNear
    exact ⟨hp,hm,hMass.trans (by norm_num)⟩
  have hRow (w : CylinderReducedState) (hw : w ∈ Ω) :
      ‖cylinderMassSource M s (Z w)‖ ≤ 1/2 ∧ (∑ b, ∑ k, ‖time w b k‖) ≤ 1/2 := by
    have hz' : ‖Z w‖ < d := by simpa only [Ω, mem_preimage, mem_ball, dist_zero_right] using hw
    obtain ⟨hMass,hTime,_⟩ := hRows (Z w) (hz'.trans_le hd_row)
    refine ⟨hMass.trans (by norm_num),?_⟩
    calc
      _ ≤ ∑ _ : Index, (4 : ℝ) * (1/32) := Finset.sum_le_sum fun b _ => hTime b
      _ = (1/2 : ℝ) := by simp [Index,Finset.sum_const]; norm_num
  have hFd (w : CylinderReducedState) (hw : w ∈ Ω) : ‖Z w‖ₑ < dF := by
    have hz' : ‖Z w‖ < d := by simpa only [Ω, mem_preimage, mem_ball, dist_zero_right] using hw
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal hdFtop.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hdF.ne' hdFtop.ne)).mpr
      (hz'.trans_le hd_def)
  have hEC := continuousOn_affineCarrierReached_energy P M s n 22 ε a Ω
    (fun w hw => ⟨(hΩ w hw).1,(hΩ w hw).2.1⟩)
  have hHC : Continuous H := continuous_const.add (continuous_carrierReachedConfigurationHigh ε 22 n)
  have hU : IsOpen U :=
    (hEC.isOpen_inter_preimage (isOpen_ball.preimage hZcont) isOpen_Iio).inter
      (isOpen_Iio.preimage hHC)
  have hK : IsClosed K :=
    (((hEC.mono hΛΩ).preimage_isClosed_of_isClosed (isClosed_closedBall.preimage hZcont) isClosed_Iic).inter
      (isClosed_Iic.preimage hHC)).inter (isClosed_eq (cylinderStateCut n).continuous continuous_id)
  have hKU : K ⊆ U := by
    intro w hw
    exact ⟨⟨hΛΩ hw.1.1.1, hw.1.1.2.trans_lt (mul_lt_mul_of_pos_right hβcap hμ)⟩,
      hw.1.2.trans_lt (mul_lt_mul_of_pos_right hβcap (sq_pos_of_pos hμ))⟩
  have hA (j : ReducedComponent) : ‖a j‖ ≤ max L₀ 1 * μ := by
    have hc : 0 ≤ max L₀ 1 * μ := mul_nonneg (hL₀.trans (le_max_left _ _)) hμ.le
    apply (ENNReal.ofReal_le_ofReal_iff hc).mp
    rw [ofReal_norm,← modeSourceNorm_sourceDensity s]
    refine (modeSourceNorm_order_mono (show s ≤ 44 by omega) 1 _).trans ((hFixed j).trans ?_)
    apply ENNReal.ofReal_le_ofReal
    calc
      L₀*μ^2 ≤ L₀*μ := mul_le_mul_of_nonneg_left
        (by simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right hμ₁ hμ.le) hL₀
      _ ≤ max L₀ 1 * μ := mul_le_mul_of_nonneg_right (le_max_left _ _) hμ.le
  have hLower (w : CylinderReducedState) (hw : H w ≤ cap*μ^2) :
      carrierReachedConfigurationHigh e 5 n w ≤ cap*μ^2 := by
    have hHigh := (le_add_of_nonneg_left (mul_nonneg hB (sq_nonneg μ))).trans hw
    unfold carrierReachedConfigurationHigh
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hcap.le (sq_nonneg μ))).mpr
    intro j
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hcap.le (sq_nonneg μ))).mp
    rw [ofReal_norm,enorm_cylinderCutRescaledWeight_eq_projected]
    exact (carrierRescaledNorm_scale_order_le he heε (by decide : 5 ≤ 22) _).trans
      ((carrierReachedConfigurationHigh_bounds ε 22 n w j).trans (ENNReal.ofReal_le_ofReal hHigh))
  have hFitHalf (w : CylinderReducedState) (hw : H w ≤ cap*μ^2) : w ∈ Λ := by
    have hZ := (hFit n a w hA (hLower w hw)).1
    change Z w ∈ closedBall 0 (d/2)
    simpa only [mem_closedBall,dist_zero_right] using hZ.le
  have hRate (w : CylinderReducedState) (hw : w ∈ Ω) (k : ReducedRate) :
      carrierRescaledNorm ε 22 (fun l ξ => cylinderCut n (w (.inr k)) (l,ξ)) ≤
        ENNReal.ofReal (2*E w) :=
    enorm_carrierSymmetricEnergySq_controls_rate ε 22 n (time w) (fun k => w (.inr k)) (hRow w hw).2 k
  let R := max (cap*μ^2) (2*(cap*μ))
  have hClosed (w : CylinderReducedState) (hw : w ∈ K) :
      ‖w‖ ≤ R ∧ ‖Z w‖ < δcrit ∧ ‖cylinderMassSource M s (Z w)‖ ≤ 1/2 := by
    have hwu := hKU hw
    have hCut k : cylinderCut n (w k) = w k := congrFun hw.2 k
    refine ⟨(pi_norm_le_iff_of_nonneg (by dsimp only [R]; positivity)).mpr ?_,?_,(hRow w hwu.1.1).1⟩
    · intro k
      have hNorm := norm_cylinderCut_le_carrierRescaledNorm ε 22 n (w k)
      rw [hCut k] at hNorm
      cases k with
      | inl j =>
        have h := carrierReachedConfigurationHigh_bounds ε 22 n w j
        rw [hCut (.inl j)] at h
        have hH : Hcut w ≤ R := (le_add_of_nonneg_left (mul_nonneg hB (sq_nonneg _))).trans
          (hwu.2.le.trans (le_max_left _ _))
        have hL2 : ‖w (.inl j)‖ₑ ≤ ENNReal.ofReal R :=
          (hNorm.trans h).trans (ENNReal.ofReal_le_ofReal hH)
        exact ENNReal.ofReal_le_ofReal_iff (by dsimp only [R]; positivity) |>.mp
          (by simpa only [ofReal_norm] using hL2)
      | inr j =>
        have h := hRate w hwu.1.1 j
        rw [hCut (.inr j)] at h
        have hE : 2*E w ≤ R := (mul_le_mul_of_nonneg_left hwu.1.2.le (by norm_num)).trans
          (le_max_right _ _)
        have hL2 : ‖w (.inr j)‖ₑ ≤ ENNReal.ofReal R :=
          (hNorm.trans h).trans (ENNReal.ofReal_le_ofReal hE)
        exact ENNReal.ofReal_le_ofReal_iff (by dsimp only [R]; positivity) |>.mp
          (by simpa only [ofReal_norm] using hL2)
    · exact (show ‖Z w‖ < d by simpa only [Ω, mem_preimage, mem_ball, dist_zero_right]
        using hwu.1.1).trans_le (min_le_left _ _)
  have hInitial (k : ReducedRate) : carrierRescaledNorm ε 22 (fun l ξ =>
      cylinderCut n (x₀ (.inr k)) (l,ξ)) ≤ ENNReal.ofReal (B*μ) := by
    simpa only [x₀, Sum.elim_inr, cylinderCut_idem] using
      (carrierRescaledNorm_cut_le ε 22 n (v₀ k)).trans (hInitialRates k)
  have hXH' : H x₀ < cap*μ^2 := (hInit ε n x₀ (fun _ _ => 0)
    (fun _ => rfl) (by simp) hInitial).2
  have hxΩ := hΛΩ (hFitHalf x₀ hXH'.le)
  have hXE : E x₀ < cap*μ := (hInit ε n x₀ (time x₀)
    (fun _ => rfl) (hRow x₀ hxΩ).2 hInitial).1
  have hx₀ : x₀ ∈ U := ⟨⟨hxΩ,hXE⟩,hXH'⟩
  have hStart : x₀.FourierReal ∧ x₀.MetricSymmetric := by
    refine ⟨?_,⟨fun _ _ => rfl,fun b i j => congrArg (cylinderCut n) (hvS b i j)⟩⟩
    intro k
    cases k with
    | inl j => simp [x₀]
    | inr k => exact (cylinderRealityReflection_cut n _).trans (congrArg (cylinderCut n) (hvR k))
  let rates (k : ReducedRate) : ModeDensity :=
    Fin.cases (G k.2) (fun i => phaseModeDerivative Q i (sourceDensity s (a k.2))) k.1
  have hRateRep (k : ReducedRate) :
      ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun p => rates k p.1 p.2 := by
    obtain ⟨b,j⟩ := k
    refine Fin.cases (motive := fun b =>
      ⇑(v₀ (b,j)) =ᵐ[phaseFrequencyMeasure] fun p => rates (b,j) p.1 p.2) (hv j) ?_ b
    intro i
    exact cylinder_ae_of_mode (measurable_cylinderL2Density (v₀ (i.succ,j)))
      (phaseModeDerivative_measurable Q i (sourceDensity_measurable s (a j))) (hMatch i j)
  have hRateEntrance (k : ReducedRate) :
      modeSourceNorm 1 1 (rates k) ≤ ENNReal.ofReal (max Binit B * μ) := by
    obtain ⟨b,j⟩ := k
    refine Fin.cases (motive := fun b =>
      modeSourceNorm 1 1 (rates (b,j)) ≤ ENNReal.ofReal (max Binit B * μ))
      ((hGinit j).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hμ.le))) ?_ b
    intro i
    have hLifted : modeSourceNorm 1 1 (phaseModeDerivative Q i (sourceDensity s (a j))) ≤
        ENNReal.ofReal (B*μ) :=
      (modeSourceNorm_order_mono (by decide : 1 ≤ 44) 1 _).trans (hLift i (true,j))
    exact hLifted.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hμ.le))
  have hImprove (r : ℝ) (hr : r ∈ Ioc 0 T) (u : ℝ → CylinderReducedState) (hu₀ : u 0 = x₀)
      (hu : ∀ t ∈ Ioo (-r) r, HasDerivAt u (cylinderCompressedField P M s n Q a (u t)) t ∧
        u t ∈ U ∧ (∀ k, cylinderCut n (u t k) = u t k) ∧
        (∀ j (i : Axis), u t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
          cylinderCutDerivative Q n i (u t (.inl j)))) : ∀ t ∈ Ioo (-r) r, u t ∈ K := by
    have hReal := carrierReached_real_symmetric_on_interval P M s n Q a u hr.1 U hU
      (fun w hw => hΩ w hw.1.1) ha haS (hu₀.symm ▸ hStart)
      (fun t ht => ⟨(hu t ht).1,(hu t ht).2.1,(hu t ht).2.2.1⟩)
    have hRates := hnLow hr.2 a u v₀ rates ha hPa
      (fun j => (modeSourceNorm_order_mono (by decide : 8 ≤ 44) 1 _).trans (hFixed j))
      hRateRep hGslow hRateEntrance hMatch hEntry hu₀ (fun t ht => by
        obtain ⟨hd',hUt,hCut,hComp⟩ := hu t ht
        refine ⟨hd',(hReal t ht).1,hCut,(fun i j => hComp j i),hLower (u t) hUt.2.le,?_⟩
        intro k
        refine (carrierRescaledNorm_scale_order_le he heε (by decide : 5 ≤ 22) _).trans
          ((hRate (u t) hUt.1.1 k).trans (ENNReal.ofReal_le_ofReal ?_))
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hUt.1.2.le (by norm_num))
    have hChart (t : ℝ) (ht : t ∈ Ioo (-r) r) := hΩ (u t) (hu t ht).2.1.1.1
    have hBounds := hnSigned a u z₀ v₀ gTail V G r hr.1 hr.2 ha hMoment hPa hMa
      hFixed hBall hLift hMatch hEntry hV hG hz hv hu₀ hgrad₀ hV₀ hG₂ hTail
      (fun k => hu₀.symm ▸ hInitial k) (fun t ht => (hu t ht).1)
      (fun t ht => ⟨(hReal t ht).1,(hChart t ht).1,(hChart t ht).2.1,
        reducedTaylor_readout_mem_eball_of_fits P s (Z (u t)) (hChart t ht).1 Q,
        reachedConfigurationReadout_mem_mass_eball M s n a (u t) (hChart t ht).2.1 Q,
        (hChart t ht).2.2,(hRow (u t) (hu t ht).2.1.1.1).2,
        reachedConfigurationReadout_reducedInverse_symm s n a (u t) haS (hReal t ht).2 Q⟩)
      (fun t ht => (hu t ht).2.2)
      (fun t ht => (hFd (u t) (hu t ht).2.1.1.1).trans_le (min_le_right _ _))
      (fun t ht => ⟨(hu t ht).2.1.1.2.le,(hu t ht).2.1.2.le⟩)
      (fun t ht => (hRates t ht).2) (fun t ht => (hRates t ht).1)
    have huH : ContinuousOn (H ∘ u) (Ioo (-r) r) := hHC.comp_continuousOn hBounds.1
    have hSmall := hBoot Q hQ hQmax hr.2 (E ∘ u) (H ∘ u) hBounds.2.1 huH
      (fun t ht => ⟨Real.sqrt_nonneg _,add_nonneg (mul_nonneg hB (sq_nonneg μ)) (norm_nonneg _)⟩)
      (fun t ht => (hBounds.2.2 t ht).1) (fun t ht => (hBounds.2.2 t ht).2)
    intro t ht
    exact ⟨⟨⟨hFitHalf (u t) (hu t ht).2.1.2.le,(hSmall t ht).1.le⟩,(hSmall t ht).2.le⟩,
      funext ((hu t ht).2.2.1)⟩
  obtain ⟨u,hu₀,hu⟩ := hContinue n Q a v₀ hT
    (show 0 ≤ R by dsimp only [R]; positivity) hU hK hKU (fun w hw => hΩ w hw.1.1)
    hClosed hx₀ hImprove
  have hReal := carrierReached_real_symmetric_on_interval P M s n Q a u hT U hU
    (fun w hw => hΩ w hw.1.1) ha haS (hu₀.symm ▸ hStart)
    (fun t ht => ⟨(hu t ht).1,hKU (hu t ht).2.1,(hu t ht).2.2.1⟩)
  refine ⟨u,hu₀,fun t ht => ?_⟩
  obtain ⟨hd',hKt,hCut,hComp⟩ := hu t ht
  have hΩt := (hKU hKt).1.1
  exact ⟨hd',(hReal t ht).1,(hReal t ht).2,(hΩ (u t) hΩt).1,(hΩ (u t) hΩt).2.1,
    (hRow (u t) hΩt).1,(hRow (u t) hΩt).2,hCut,hComp,hKt.1.1.2,hKt.1.2⟩

end QG.Scalar.Geometry.AuxiliaryPrice
