import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedContinuationChart
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedBootstrapLowPricesFixedChart
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedDividedBootstrap
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedStrictBootstrapFixedChart

/-! Uniform finite-cutoff continuation on the exact priced entrance. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cylinderStateCut cylinderStateCut_apply from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierCutoffReachedCriterion
open private contDiffAt_configurationSources from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedFlow
open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

set_option maxRecDepth 6500 in
set_option maxHeartbeats 25000000 in
/-- The exact compressed carrier dynamics extend over the signed slab
with the improved order-ten caps. The scale and cutoff thresholds
precede the entrance witnesses and every trial continuation interval. -/
theorem eventually_exists_carrierCutoff_reached_orderTen {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {s : ℕ} (hs : 2 ≤ s) (hs' : s ≤ 3)
    {T B B₀ : ℝ} (hT : 0 < T) (hB : 0 ≤ B) (hB₀ : 0 ≤ B₀)
    {C₀ C₁ : ℝ≥0∞} (hC₀ : C₀ < ⊤) (hC₁ : C₁ < ⊤) :
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    let ε := S ^ (-1/2000 : ℝ)
    let μ := weakScale S
    let cap := S ^ (1/100 : ℝ)
    ∀ᶠ n : ℕ in atTop,
    ∀ (a : ReducedComponent → HarmonicLp 1) (z₀ : ReducedComponent → CylinderL2)
      (v₀ : ReducedRate → CylinderL2) (V : ReducedComponent → ModeDensity)
      (G : ReducedRate → ModeDensity),
    (∀ j l, Measurable (V j l)) → (∀ k l, Measurable (G k l)) →
    (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
    (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) →
    (∀ k, cylinderRealityReflection (v₀ k) = v₀ k) →
    (∀ b (i j : Index), v₀ (b,.inl (i,j)) = v₀ (b,.inl (j,i))) →
    (∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun p => sourceDensity s (a j) p.1 p.2) →
    (∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun p => V j p.1 p.2) →
    (∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun p => G k p.1 p.2) →
    (∀ j, ‖a j‖ ≤ B * μ) →
    (∀ j, modeSourceNorm 1 1 (sourceDensity s (a j)) < ∞) →
    (∀ j, carrierRescaledNorm ε 5 (sourceDensity s (a j)) ≤ ENNReal.ofReal (B * μ^2)) →
    (∀ k, carrierRescaledNorm ε 5 (fun l ξ => v₀ k (l,ξ)) ≤ ENNReal.ofReal (B * μ)) →
    (∀ j, modeSourceNorm 45 1 (V j) ≤ C₀ * ENNReal.ofReal (μ^2)) →
    (∀ j, modeSourceNorm 45 2 (V j) ≤ ENNReal.ofReal (B * μ^2)) →
    (∀ j, CarrierSlowBound Q 1 (G (0,j)) (C₁ * ENNReal.ofReal (μ^2))) →
    (∀ j, CarrierSlowBound Q 2 (G (0,j)) (ENNReal.ofReal (B * μ^2))) →
    (∀ k, modeSourceNorm 1 1 (G k) ≤ ENNReal.ofReal (B * μ)) →
    (∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity s (a j)) l) →
    (∀ (i : Axis) j, eLpNorm (cylinderWeightedMode 4 (fun l ξ => v₀ (i.succ,j) (l,ξ)))
      2 phaseFrequencyMeasure ≤ ENNReal.ofReal B₀) →
    (∀ j (i : Axis), cylinderCut n (v₀ (i.succ,j)) = cylinderCutDerivative Q n i (cylinderCut n (z₀ j))) →
    ∃ u : ℝ → CylinderReducedState,
      u 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k)) ∧
      ∀ t ∈ Ioo (-T) T,
        let Z := configurationSources s n a (u t)
        let E := Real.sqrt (carrierSymmetricEnergySq ε 5 n (cylinderUndividedTimeTail P M s Z)
          (fun k => u t (.inr k)))
        let H := B*μ^2 + carrierReachedConfigurationHigh ε 5 n (u t)
        HasDerivAt u (cylinderCompressedField P M s n Q a (u t)) t ∧
        (u t).FourierReal ∧ (u t).MetricSymmetric ∧ P.Fits s Z ∧ M.Fits s Z ∧
        ‖cylinderMassSource M s Z‖ ≤ 1/2 ∧
        (∑ b, ∑ k, ‖cylinderUndividedTimeTail P M s Z b k‖) ≤ 1/2 ∧
        (∀ k, cylinderCut n (u t k) = u t k) ∧
        (∀ j (i : Axis), u t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
          cylinderCutDerivative Q n i (u t (.inl j))) ∧
        E ≤ cap*μ/2 ∧ H ≤ cap*μ^2/2 := by
  obtain ⟨δcrit,hδcrit,hContinue⟩ := exists_carrierCutoff_reached_of_strict_bootstrap P M s
  obtain ⟨δnear,hδnear,hNear⟩ := Metric.mem_nhds_iff.mp (eventually_cylinderCompressed_nearFlat P M s)
  obtain ⟨δrow,hδrow,hRows⟩ := exists_norm_cylinderUndividedRows_le_near_flat P M s
    (show (0 : ℝ) < 1/32 by norm_num)
  obtain ⟨G₁,CM,δL,hG₁,hCM,hδL,hLow⟩ :=
    exists_eventually_carrierReached_bootstrap_low_prices_fixed_chart P M hs hT.le hB hB₀ hC₀ hC₁
  obtain ⟨δZ,δz,A,D,hδZ,hδz,hA,hGA,_hD,hDiv⟩ :=
    exists_eventually_carrierReached_divided_prices_of_bootstrap P M hs hB hB hB₀ hG₁
  obtain ⟨δstr,δF,hδstr,hδF,hStrict⟩ :=
    exists_eventually_carrierReached_strict_of_bootstrap_fixed_chart (D := D)
      P M hB hB₀ hA hT.le hCM hs
  let dF := min 1 (min δL δF)
  have hdF : 0 < dF := lt_min (by norm_num) (lt_min hδL hδF)
  have hdFtop : dF < ∞ := (min_le_left _ _).trans_lt (by norm_num)
  let d := min δcrit (min δnear (min δrow (min δZ dF.toReal)))
  have hd : 0 < d := lt_min hδcrit (lt_min hδnear (lt_min hδrow (lt_min hδZ
    (ENNReal.toReal_pos hdF.ne' hdFtop.ne))))
  let Cinit := Real.sqrt ((3/2 : ℝ) * (Fintype.card ReducedComponent : ℝ) * Fintype.card Index)
  have hFit := eventually_carrierConfigurationSources_projected_orderTen_fits P M hs'
    (le_max_left (1 : ℝ) B) (half_pos hd)
  filter_upwards [hFit,hLow,hDiv,hStrict,eventually_carrierReachedConfigurationReadout_orderTen_le,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/100)).eventually_gt_atTop
      (max (Cinit * B) B), eventually_gt_atTop (1 : ℝ),
    weakScale_tendsto_zero.eventually_lt_const (lt_min hδz hδstr)] with
    S hFit hLow hDiv hStrict hSup hCap hS hμSmall
  intro Q hSQ hQmax ε μ cap
  have hμ : 0 < μ := mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hS) _)
    (Real.rpow_pos_of_pos (Real.log_pos hS) _)
  have hQ : 0 ≤ Q := (zero_lt_one.trans hS).le.trans hSQ
  have hcap : 0 < cap := Real.rpow_pos_of_pos (zero_lt_one.trans hS) _
  have hLow := hLow Q hSQ hQmax
  have hDiv := hDiv Q hSQ hQmax
  have hStrict := hStrict Q hSQ hQmax
  filter_upwards [hLow,hDiv,hStrict] with n hnLow hnDiv hnStrict
  intro a z₀ v₀ V G hV hG haR haS hvR hvS hzₐ hz hvg ha hMoment hHighA hHighV
    hV₁ hV₂ hG₁' hG₂ hGinit hMatch hEntry hGrad₀
  let x₀ : CylinderReducedState := Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k))
  let Z := configurationSources s n a
  let time w := cylinderUndividedTimeTail P M s (Z w)
  let E (w : CylinderReducedState) := Real.sqrt (carrierSymmetricEnergySq ε 5 n (time w) (fun k => w (.inr k)))
  let Hcut := carrierReachedConfigurationHigh ε 5 n
  let H w := B*μ^2 + Hcut w
  let Ω : Set CylinderReducedState := Z ⁻¹' ball 0 d
  let Λ : Set CylinderReducedState := Z ⁻¹' closedBall 0 (d/2)
  let U := (Ω ∩ E ⁻¹' Iio (cap*μ)) ∩ H ⁻¹' Iio (cap*μ^2)
  let K := ((Λ ∩ E ⁻¹' Iic (cap*μ/2)) ∩ H ⁻¹' Iic (cap*μ^2/2)) ∩
    {w | cylinderStateCut n w = w}
  have hZcont : Continuous Z := continuous_iff_continuousAt.mpr
    (fun w => (contDiffAt_configurationSources s n a w).continuousAt)
  have hΛΩ : Λ ⊆ Ω := by
    intro w hw
    change Z w ∈ ball 0 d
    exact (closedBall_subset_ball (half_lt_self hd)) hw
  have hd_near : d ≤ δnear := by simp [d, min_le_iff]
  have hd_row : d ≤ δrow := by simp [d, min_le_iff]
  have hd_div : d ≤ δZ := by simp [d, min_le_iff]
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
  have hEC := continuousOn_carrierReached_energy P M s n ε a Ω
    (fun w hw => ⟨(hΩ w hw).1,(hΩ w hw).2.1⟩)
  have hHC : Continuous H := continuous_const.add (continuous_carrierReachedConfigurationHigh ε 5 n)
  have hU : IsOpen U :=
    (hEC.isOpen_inter_preimage (isOpen_ball.preimage hZcont) isOpen_Iio).inter
      (isOpen_Iio.preimage hHC)
  have hK : IsClosed K :=
    (((hEC.mono hΛΩ).preimage_isClosed_of_isClosed (isClosed_closedBall.preimage hZcont) isClosed_Iic).inter
      (isClosed_Iic.preimage hHC)).inter (isClosed_eq (cylinderStateCut n).continuous continuous_id)
  have hKU : K ⊆ U := by
    intro w hw
    exact ⟨⟨hΛΩ hw.1.1.1, hw.1.1.2.trans_lt (half_lt_self (mul_pos hcap hμ))⟩,
      hw.1.2.trans_lt (half_lt_self (mul_pos hcap (sq_pos_of_pos hμ)))⟩
  have hFitHalf (w : CylinderReducedState) (hw : H w ≤ cap*μ^2) : w ∈ Λ := by
    have hW : Hcut w ≤ cap*μ^2 := (le_add_of_nonneg_left (mul_nonneg hB (sq_nonneg _))).trans hw
    have hZ := (hFit n a w (fun j => (ha j).trans (mul_le_mul_of_nonneg_right
      (le_max_right (1 : ℝ) B) hμ.le)) hW).1
    change Z w ∈ closedBall 0 (d/2)
    simpa only [mem_closedBall,dist_zero_right] using hZ.le
  have hRate (w : CylinderReducedState) (hw : w ∈ Ω) (k : ReducedRate) :
      carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (w (.inr k)) (l,ξ)) ≤
        ENNReal.ofReal (2*E w) :=
    enorm_carrierSymmetricEnergySq_controls_rate ε 5 n (time w) (fun k => w (.inr k)) (hRow w hw).2 k
  let R := max (cap*μ^2) (2*(cap*μ))
  have hClosed (w : CylinderReducedState) (hw : w ∈ K) :
      ‖w‖ ≤ R ∧ ‖Z w‖ < δcrit ∧ ‖cylinderMassSource M s (Z w)‖ ≤ 1/2 := by
    have hwu := hKU hw
    have hCut k : cylinderCut n (w k) = w k := congrFun hw.2 k
    refine ⟨(pi_norm_le_iff_of_nonneg (by dsimp only [R]; positivity)).mpr ?_,?_,(hRow w hwu.1.1).1⟩
    · intro k
      have hNorm := norm_cylinderCut_le_carrierRescaledNorm ε 5 n (w k)
      rw [hCut k] at hNorm
      cases k with
      | inl j =>
        have h := carrierReachedConfigurationHigh_bounds ε 5 n w j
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
  have hXH : Hcut x₀ = 0 := by simp [Hcut,carrierReachedConfigurationHigh,x₀]
  have hXH' : H x₀ < cap*μ^2 := by
    rw [show H x₀ = B*μ^2 by simp [H,hXH]]
    exact mul_lt_mul_of_pos_right ((le_max_right _ B).trans_lt hCap) (sq_pos_of_pos hμ)
  have hxΩ := hΛΩ (hFitHalf x₀ hXH'.le)
  have hInitial (k : ReducedRate) : carrierRescaledNorm ε 5 (fun l ξ =>
      cylinderCut n (x₀ (.inr k)) (l,ξ)) ≤ ENNReal.ofReal (B*μ) := by
    simpa only [x₀, Sum.elim_inr, cylinderCut_idem] using
      (carrierRescaledNorm_cut_le ε 5 n (v₀ k)).trans (hHighV k)
  have hXE : E x₀ < cap*μ := by
    refine (sqrt_carrierSymmetricEnergySq_le_of_rate ε 5 n (time x₀) _ (hRow x₀ hxΩ).2
      (mul_nonneg hB hμ.le) hInitial).trans_lt ?_
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right ((le_max_left _ B).trans_lt hCap) hμ
  have hx₀ : x₀ ∈ U := ⟨⟨hxΩ,hXE⟩,hXH'⟩
  have hStart : x₀.FourierReal ∧ x₀.MetricSymmetric := by
    refine ⟨?_,⟨fun _ _ => rfl,fun b i j => congrArg (cylinderCut n) (hvS b i j)⟩⟩
    intro k
    cases k with
    | inl j => simp [x₀]
    | inr k => exact (cylinderRealityReflection_cut n _).trans (congrArg (cylinderCut n) (hvR k))
  have hImprove (r : ℝ) (hr : r ∈ Ioc 0 T) (u : ℝ → CylinderReducedState) (hu₀ : u 0 = x₀)
      (hu : ∀ t ∈ Ioo (-r) r, HasDerivAt u (cylinderCompressedField P M s n Q a (u t)) t ∧
        u t ∈ U ∧ (∀ k, cylinderCut n (u t k) = u t k) ∧
        (∀ j (i : Axis), u t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
          cylinderCutDerivative Q n i (u t (.inl j)))) : ∀ t ∈ Ioo (-r) r, u t ∈ K := by
    have hReal := carrierReached_real_symmetric_on_interval P M s n Q a u hr.1 U hU
      (fun w hw => hΩ w hw.1.1) haR haS (hu₀.symm ▸ hStart)
      (fun t ht => ⟨(hu t ht).1,(hu t ht).2.1,(hu t ht).2.2.1⟩)
    have hAHigh t ht j := carrierReachedConfigurationHigh_bounds_source ε 5 s n a (u t)
      (fun j => (hu t ht).2.2.1 (.inl j)) (mul_nonneg hB (sq_nonneg _)) hHighA j
    have hAHigh' t ht j := (hAHigh t ht j).trans
      (ENNReal.ofReal_le_ofReal (hu t ht).2.1.2.le)
    have hRates := hnLow hr.2 a u z₀ v₀ V G haR hzₐ hz hvg hV₁ hG₁' hGinit hMatch hEntry hGrad₀ hu₀
      (fun t ht => by
        obtain ⟨hd',hUt,hCut,hComp⟩ := hu t ht
        obtain ⟨hp,hm,_⟩ := hΩ (u t) hUt.1.1
        refine ⟨hd',(hReal t ht).1,hp,hm,(hRow (u t) hUt.1.1).1,hCut,hComp,
          (hFd (u t) hUt.1.1).trans_le ((min_le_right _ _).trans (min_le_left _ _)),
          hAHigh' t ht,fun k => (hRate (u t) hUt.1.1 k).trans (ENNReal.ofReal_le_ofReal ?_)⟩
        linarith only [show E (u t) < cap*μ from hUt.1.2])
    have hzSup t ht := hSup s n Q a (u t) (hAHigh' t ht)
    have hzP t ht θ x k := reducedTaylor_readout_mem_eball_of_fits P s (Z (u t))
      (hΩ (u t) (hu t ht).2.1.1.1).1 Q θ x k
    have hzM t ht := reachedConfigurationReadout_mem_mass_eball M s n a (u t)
      (hΩ (u t) (hu t ht).2.1.1.1).2.1 Q
    have hDivPrice t ht := hnDiv a (u t) (fun i j => v₀ (i.succ,j))
      (Real.sqrt_nonneg _) (norm_nonneg _) (hu t ht).2.1.1.2.le (hu t ht).2.1.2.le
      (hReal t ht).1 haR (hΩ (u t) (hu t ht).2.1.1.1).1 (hΩ (u t) (hu t ht).2.1.1.1).2.1
      (hΩ (u t) (hu t ht).2.1.1.1).2.2
      ((show ‖Z (u t)‖ < d by simpa only [Ω, mem_preimage, mem_ball, dist_zero_right]
        using (hu t ht).2.1.1.1).trans_le hd_div)
      (fun θ x => ⟨hzP t ht θ x,hzM t ht θ x,
        (hzSup t ht θ x).trans_lt (hμSmall.trans_le (min_le_left _ _)),hzSup t ht θ x⟩)
      (hu t ht).2.2.1 hMatch hEntry (fun i j => hHighV (i.succ,j))
      (fun i j => (hu t ht).2.2.2 j i) (hAHigh t ht) (hRate (u t) (hu t ht).2.1.1.1)
      (fun k θ x => (hRates t ht).1 k θ x |>.1)
    have hBoot := hnStrict a u z₀ v₀ V (fun j => G (0,j)) r hr.1 hr.2 haR hMoment hHighA hMatch hEntry
      hV (fun j => hG (0,j)) hz (fun j => hvg (0,j)) hu₀ hGrad₀ hV₂ hG₂
      (fun k => hu₀.symm ▸ hInitial k) (fun t ht => (hu t ht).1)
      (fun t ht => ⟨(hReal t ht).1,(hΩ (u t) (hu t ht).2.1.1.1).1,
        (hΩ (u t) (hu t ht).2.1.1.1).2.1,hzP t ht,hzM t ht,
        (hΩ (u t) (hu t ht).2.1.1.1).2.2,(hRow (u t) (hu t ht).2.1.1.1).2,
        reachedConfigurationReadout_reducedInverse_symm s n a (u t) haS (hReal t ht).2 Q⟩)
      (fun t ht => (hu t ht).2.2)
      (fun t ht θ x => (hzSup t ht θ x).trans_lt (hμSmall.trans_le (min_le_right _ _)))
      (fun t ht => (hFd (u t) (hu t ht).2.1.1.1).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      (fun t ht => ⟨(hu t ht).2.1.1.2.le,(hu t ht).2.1.2.le⟩)
      (fun t ht => (hRates t ht).2)
      (fun t ht k θ x => ⟨((hRates t ht).1 k θ x).1.trans (mul_le_mul_of_nonneg_right hGA hμ.le),
        ((hRates t ht).1 k θ x).2.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGA hQ) hμ.le)⟩)
      (fun t ht => ⟨(hDivPrice t ht).1,(hDivPrice t ht).2.1⟩) (fun t ht => (hDivPrice t ht).2.2)
    intro t ht
    exact ⟨⟨⟨hFitHalf (u t) (hu t ht).2.1.2.le,(hBoot t ht).1.le⟩,(hBoot t ht).2.le⟩,
      funext ((hu t ht).2.2.1)⟩
  obtain ⟨u,hu₀,hu⟩ := hContinue n Q a v₀ hT
    (show 0 ≤ R by dsimp only [R]; positivity) hU hK hKU (fun w hw => hΩ w hw.1.1)
    hClosed hx₀ hImprove
  have hReal := carrierReached_real_symmetric_on_interval P M s n Q a u hT U hU
    (fun w hw => hΩ w hw.1.1) haR haS (hu₀.symm ▸ hStart)
    (fun t ht => ⟨(hu t ht).1,hKU (hu t ht).2.1,(hu t ht).2.2.1⟩)
  refine ⟨u,hu₀,fun t ht => ?_⟩
  obtain ⟨hd',hKt,hCut,hComp⟩ := hu t ht
  have hΩt := (hKU hKt).1.1
  exact ⟨hd',(hReal t ht).1,(hReal t ht).2,(hΩ (u t) hΩt).1,(hΩ (u t) hΩt).2.1,
    (hRow (u t) hΩt).1,(hRow (u t) hΩt).2,hCut,hComp,hKt.1.1.2,hKt.1.2⟩

end QG.Scalar.Geometry.AuxiliaryPrice
