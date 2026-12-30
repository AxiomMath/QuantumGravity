import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedContinuationChart
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedBootstrap
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedForcingBootstrapFixedChart
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedSignedRows
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedStrictEnergy
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedDividedBootstrap

/-! Uniform finite-cutoff continuation on the exact priced entrance. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology Interval

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cylinderStateCut cylinderStateCut_apply from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierCutoffReachedCriterion
open private contDiffAt_configurationSources from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedFlow
open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

open private evalMode_change_carrier from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicReadout
open private tendsto_weakScale_power from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass

set_option maxRecDepth 6500 in
set_option maxHeartbeats 25000000 in
/-- The exact compressed carrier dynamics extend over the signed slab
with the improved order-ten caps. The scale and cutoff thresholds
precede the entrance witnesses and every trial continuation interval. -/
theorem eventually_exists_reopenedCutoff_reached_orderTen {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {s : ℕ} (hs : 2 ≤ s) (hs' : s ≤ 3)
    {T B B₀ G₀ W₀ A₀ I β : ℝ} (hT : 0 < T)
    (hB : 0 ≤ B) (hB₀ : 0 ≤ B₀) (hG₀ : 0 ≤ G₀) (hW₀ : 0 ≤ W₀) (hA₀ : 0 ≤ A₀)
    (hI : 0 ≤ I) (hβ : 0 ≤ β) (hβ₁ : β < 1/4000) :
    ∃ G : ℝ, 0 ≤ G ∧
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    let ε := S ^ (-1/2000 : ℝ)
    let μ := weakScale S
    let cap := S ^ (1/100 : ℝ)
    ∀ᶠ n : ℕ in atTop,
    ∀ (a : ReducedComponent → HarmonicLp 1) (z₀ : ReducedComponent → CylinderL2)
      (v₀ : ReducedRate → CylinderL2),
    (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
    (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) →
    (∀ k, cylinderRealityReflection (v₀ k) = v₀ k) →
    (∀ b (i j : Index), v₀ (b,.inl (i,j)) = v₀ (b,.inl (j,i))) →
    P.Fits s a →
    (∀ j, modeSourceNorm 8 1 (sourceDensity s (a j)) ≤ ENNReal.ofReal ((B*S^β)*μ^2)) →
    (∀ j, carrierRescaledNorm ε 5 (sourceDensity s (a j)) ≤ ENNReal.ofReal ((B*S^β)*μ^2)) →
    (∀ k, carrierRescaledNorm ε 5 (fun l ξ => v₀ k (l,ξ)) ≤ ENNReal.ofReal ((I*S^β)*μ)) →
    (∀ k (p : Space3 × ℝ),
      |(cylinderCutReadout n 0 p.2 p.1 (v₀ k)).re| ≤ G₀*μ ∧
      |(cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative Q n 2 (v₀ k))).re| ≤ G₀*Q*μ) →
    (∀ k (p : Space3 × ℝ) i,
      |(cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative 0 n i (v₀ k))).re| ≤ (W₀*S^β)*μ) →
    (∀ j t, |t| < T → ∀ x : Space3,
      |carrierRealMean n (fun y => cylinderCutWaveCos Q n y (cylinderCut n (v₀ (0,j)))) t x| ≤ A₀*(S^β*μ^2) ∧
      ∀ i : Axis, |carrierCutRealMeanGradient n
        (fun y => cylinderCutWaveSine Q n y (cylinderCut n (v₀ (0,j)))) (t,x) (axis i)| ≤ A₀*(S^β*μ^2)) →
    (∀ t ∈ Ioo (-T) T, ∀ j, ‖cylinderCutRescaledWeight ε 5 n
      (cylinderCutWaveCos Q n t (cylinderCut n (z₀ j)) - cylinderCut n (z₀ j) +
        cylinderCutWaveSine Q n t (cylinderCut n (v₀ (0,j))))‖ₑ ≤
        ENNReal.ofReal ((B*S^β)*μ^2)) →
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
        let H := (B*S^β)*μ^2 + carrierReachedConfigurationHigh ε 5 n (u t)
        HasDerivAt u (cylinderCompressedField P M s n Q a (u t)) t ∧
        (u t).FourierReal ∧ (u t).MetricSymmetric ∧ P.Fits s Z ∧ M.Fits s Z ∧
        ‖cylinderMassSource M s Z‖ ≤ 1/2 ∧
        (∑ b, ∑ k, ‖cylinderUndividedTimeTail P M s Z b k‖) ≤ 1/2 ∧
        (∀ k, cylinderCut n (u t k) = u t k) ∧
        (∀ j (i : Axis), u t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
          cylinderCutDerivative Q n i (u t (.inl j))) ∧
        E ≤ cap*μ/2 ∧ H ≤ cap*μ^2/2 ∧
        ∀ k θ x, ‖(cylinderCutReadout n 0 θ x (u t (.inr k))).re‖ ≤ G*μ ∧
          ‖(cylinderCutReadout n 0 θ x (cylinderCutDerivative Q n 2 (u t (.inr k)))).re‖ ≤ G*Q*μ := by
  obtain ⟨δcrit,hδcrit,hContinue⟩ := exists_carrierCutoff_reached_of_strict_bootstrap P M s
  obtain ⟨δnear,hδnear,hNear⟩ := Metric.mem_nhds_iff.mp (eventually_cylinderCompressed_nearFlat P M s)
  obtain ⟨δrow,hδrow,hRows⟩ := exists_norm_cylinderUndividedRows_le_near_flat P M s
    (show (0 : ℝ) < 1/32 by norm_num)
  let b := (1/4000-β)/2
  have hb : 0 < b := by dsimp [b]; linarith
  have hb₁ : β+b ≤ 1/4000 := by dsimp [b]; linarith
  have hβcap : β < 1/100 := by linarith
  obtain ⟨G₁,CM,hG₁,hCM,hLow⟩ :=
    exists_eventually_carrierReached_bootstrap_low_prices_of_reopened_split P M hs hs' hT.le
      hG₀ hB hB₀ hW₀ hA₀ hb hβ hβcap.le
  obtain ⟨δZ,δz,A,D,hδZ,hδz,hA,hGA,hD,hDiv⟩ :=
    exists_eventually_carrierReached_divided_prices_of_entrance_loss P M hs hB hI hB₀ hG₁
  obtain ⟨δf,K,δF,hδf,hK,hδF,hForcing⟩ :=
    exists_eventually_carrierReachedEnergyForcing_of_bootstrap_fixed_chart P M hs hG₁ hB₀ hCM
  obtain ⟨Krow,_,hKrow,_,hRowsPrice⟩ := exists_carrierReachedDuhamel_products_le P 5 (by norm_num) hA
  let Drow := max Krow D
  have hDrow : 0 ≤ Drow := hKrow.trans (le_max_left _ _)
  obtain ⟨δs,CE,CH,C,hδs,hCE,hCH,hC,hSigned⟩ :=
    exists_carrierReopened_signed_integral_bounds P M hI hB hA hDrow (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hK) hT.le
  let dF := min 1 δF
  have hdF : 0 < dF := lt_min (by norm_num) hδF
  have hdFtop : dF < ∞ := (min_le_left _ _).trans_lt (by norm_num)
  let d := min δcrit (min δnear (min δrow (min δZ dF.toReal)))
  have hd : 0 < d := lt_min hδcrit (lt_min hδnear (lt_min hδrow (lt_min hδZ
    (ENNReal.toReal_pos hdF.ne' hdFtop.ne))))
  let Cinit := Real.sqrt ((3/2 : ℝ) * (Fintype.card ReducedComponent : ℝ) * Fintype.card Index)
  let Zmin := min δz (min δf δs)
  have hZmin : 0 < Zmin := lt_min hδz (lt_min hδf hδs)
  have hFit := eventually_carrierConfigurationSources_projected_orderTen_fits P M hs'
    (le_rfl : (1 : ℝ) ≤ 1) (half_pos hd)
  have hSmall := (tendsto_weakScale_power (b := β) (by linarith)).const_mul B
  simp only [mul_zero] at hSmall
  have hβDiff : 0 < (1/100 : ℝ)-β := sub_pos.mpr hβcap
  refine ⟨G₁,hG₁,?_⟩
  filter_upwards [hFit,hLow,hDiv,hForcing,eventually_carrierReachedConfigurationReadout_orderTen_le,
    eventually_reopened_trial_caps_strict_of_signed_integrals hC hCE hCH hT.le hβcap,
    (tendsto_rpow_atTop hβDiff).eventually_gt_atTop (max (Cinit * I) B),
    eventually_gt_atTop (1 : ℝ), hSmall.eventually_le_const zero_lt_one,
    weakScale_tendsto_zero.eventually_lt_const (lt_min hZmin zero_lt_one)] with
    S hFit hLow hDiv hForcing hSup hStrict hCap hS hSmall hμSmall
  intro Q hSQ hQmax ε μ cap
  let L₀ := S^β
  have hS₀ := zero_lt_one.trans hS
  have hμ : 0 < μ := mul_pos (Real.rpow_pos_of_pos hS₀ _) (Real.rpow_pos_of_pos (Real.log_pos hS) _)
  have hQ : 0 ≤ Q := hS₀.le.trans hSQ
  have hcap : 0 < cap := Real.rpow_pos_of_pos hS₀ _
  have hε : 0 < ε := Real.rpow_pos_of_pos hS₀ _
  have hε₁ : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS.le (by norm_num)
  have hμ₁ : μ ≤ 1 := hμSmall.le.trans (min_le_right _ _)
  have hL₀ : 1 ≤ L₀ := Real.one_le_rpow hS.le hβ
  have hL₀' : 0 ≤ L₀ := zero_le_one.trans hL₀
  have hLcap : L₀ ≤ cap := Real.rpow_le_rpow_of_exponent_le hS.le hβcap.le
  have hBₗ : 0 ≤ B*L₀ := mul_nonneg hB hL₀'
  have hIₗ : 0 ≤ I*L₀ := mul_nonneg hI hL₀'
  have hInitialCap : max (Cinit*I) B * L₀ < cap := by
    have h := mul_lt_mul_of_pos_right hCap (Real.rpow_pos_of_pos hS₀ β)
    rw [← Real.rpow_add hS₀, sub_add_cancel] at h
    exact h
  filter_upwards [hLow Q hSQ hQmax,hDiv Q hSQ hQmax,hForcing Q hSQ hQmax] with n hnLow hnDiv hnForcing
  intro a z₀ v₀ haR haS hvR hvS hPa hPriceA hHighA hHighV
    hRaw₀ hSpatial₀ hHomLow hHomHigh hMatch hEntry hGrad₀
  have hMoment j : modeSourceNorm 1 1 (sourceDensity s (a j)) < ∞ :=
    ((modeSourceNorm_order_mono (by decide : 1 ≤ 8) 1 _).trans (hPriceA j)).trans_lt ENNReal.ofReal_lt_top
  have ha (j : ReducedComponent) : ‖a j‖ ≤ μ := by
    have hh : ‖a j‖ ≤ (B*L₀)*μ^2 := by
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      rw [ofReal_norm,← modeSourceNorm_sourceDensity s (a j)]
      exact (modeSourceNorm_order_mono (by omega : s ≤ 8) 1 _).trans (hPriceA j)
    refine hh.trans ?_
    rw [show (B*L₀)*μ^2 = (B*(L₀*μ))*μ by ring]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hSmall hμ.le
  let x₀ : CylinderReducedState := Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k))
  let Z := configurationSources s n a
  let time w := cylinderUndividedTimeTail P M s (Z w)
  let E (w : CylinderReducedState) := Real.sqrt (carrierSymmetricEnergySq ε 5 n (time w) (fun k => w (.inr k)))
  let Hcut := carrierReachedConfigurationHigh ε 5 n
  let H w := (B*S^β)*μ^2 + Hcut w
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
  have hKClosed : IsClosed K :=
    (((hEC.mono hΛΩ).preimage_isClosed_of_isClosed (isClosed_closedBall.preimage hZcont) isClosed_Iic).inter
      (isClosed_Iic.preimage hHC)).inter (isClosed_eq (cylinderStateCut n).continuous continuous_id)
  have hKU : K ⊆ U := by
    intro w hw
    exact ⟨⟨hΛΩ hw.1.1.1, hw.1.1.2.trans_lt (half_lt_self (mul_pos hcap hμ))⟩,
      hw.1.2.trans_lt (half_lt_self (mul_pos hcap (sq_pos_of_pos hμ)))⟩
  have hFitHalf (w : CylinderReducedState) (hw : H w ≤ cap*μ^2) : w ∈ Λ := by
    have hW : Hcut w ≤ cap*μ^2 := (le_add_of_nonneg_left (mul_nonneg hBₗ (sq_nonneg _))).trans hw
    have hZ := (hFit n a w (fun j => by simpa only [one_mul] using ha j) hW).1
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
        have hH : Hcut w ≤ R := (le_add_of_nonneg_left (mul_nonneg hBₗ (sq_nonneg _))).trans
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
    rw [show H x₀ = (B*S^β)*μ^2 by simp [H,hXH] ]
    exact mul_lt_mul_of_pos_right ((mul_le_mul_of_nonneg_right (le_max_right _ B) hL₀').trans_lt
      hInitialCap) (sq_pos_of_pos hμ)
  have hxΩ := hΛΩ (hFitHalf x₀ hXH'.le)
  have hInitial (k : ReducedRate) : carrierRescaledNorm ε 5 (fun l ξ =>
      cylinderCut n (x₀ (.inr k)) (l,ξ)) ≤ ENNReal.ofReal ((I*L₀)*μ) := by
    simpa only [x₀, Sum.elim_inr, cylinderCut_idem] using
      (carrierRescaledNorm_cut_le ε 5 n (v₀ k)).trans (hHighV k)
  have hXE : E x₀ < cap*μ := by
    refine (sqrt_carrierSymmetricEnergySq_le_of_rate ε 5 n (time x₀) _ (hRow x₀ hxΩ).2
      (mul_nonneg hIₗ hμ.le) hInitial).trans_lt ?_
    rw [show Cinit*((I*L₀)*μ) = ((Cinit*I)*L₀)*μ by ring]
    exact mul_lt_mul_of_pos_right ((mul_le_mul_of_nonneg_right (le_max_left _ B) hL₀').trans_lt
      hInitialCap) hμ
  have hx₀ : x₀ ∈ U := ⟨⟨hxΩ,hXE⟩,hXH'⟩
  have hStart : x₀.FourierReal ∧ x₀.MetricSymmetric := by
    refine ⟨?_,⟨fun _ _ => rfl,fun b i j => congrArg (cylinderCut n) (hvS b i j)⟩⟩
    intro k
    cases k with
    | inl j => simp [x₀]
    | inr k => exact (cylinderRealityReflection_cut n _).trans (congrArg (cylinderCut n) (hvR k))
  have hPrices (r : ℝ) (hr : r ∈ Ioc 0 T) (u : ℝ → CylinderReducedState) (hu₀ : u 0 = x₀)
      (hu : ∀ t ∈ Ioo (-r) r, HasDerivAt u (cylinderCompressedField P M s n Q a (u t)) t ∧
        u t ∈ U ∧ (∀ k, cylinderCut n (u t k) = u t k) ∧
        (∀ j (i : Axis), u t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
          cylinderCutDerivative Q n i (u t (.inl j)))) :
      ∀ t ∈ Ioo (-r) r, (∀ k θ x,
        ‖(cylinderCutReadout n 0 θ x (u t (.inr k))).re‖ ≤ G₁*μ ∧
        ‖(cylinderCutReadout n 0 θ x (cylinderCutDerivative Q n 2 (u t (.inr k)))).re‖ ≤ G₁*Q*μ) ∧
        carrierReachedMeanRate n (u t) ≤ CM*(S^(β+b)*μ^2) := by
    have hReal := carrierReached_real_symmetric_on_interval P M s n Q a u hr.1 U hU
      (fun w hw => hΩ w hw.1.1) haR haS (hu₀.symm ▸ hStart)
      (fun t ht => ⟨(hu t ht).1,(hu t ht).2.1,(hu t ht).2.2.1⟩)
    have hRates := hnLow hr.2 a u v₀ haR hPa hPriceA hRaw₀ hSpatial₀
      (fun j t ht => hHomLow j t (ht.trans_le hr.2)) hMatch hEntry hu₀ (by
        intro t ht
        obtain ⟨hd',hUt,hCut,hComp⟩ := hu t ht
        refine ⟨hd',(hReal t ht).1,hCut,fun i j => hComp j i,?_,fun k => ?_⟩
        · exact (le_add_of_nonneg_left (mul_nonneg hBₗ (sq_nonneg μ))).trans hUt.2.le
        · refine (hRate (u t) hUt.1.1 k).trans (ENNReal.ofReal_le_ofReal ?_)
          have hEcap : E (u t) < cap*μ := hUt.1.2
          linarith only [hEcap.le])
    exact hRates
  have hImprove (r : ℝ) (hr : r ∈ Ioc 0 T) (u : ℝ → CylinderReducedState) (hu₀ : u 0 = x₀)
      (hu : ∀ t ∈ Ioo (-r) r, HasDerivAt u (cylinderCompressedField P M s n Q a (u t)) t ∧
        u t ∈ U ∧ (∀ k, cylinderCut n (u t k) = u t k) ∧
        (∀ j (i : Axis), u t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
          cylinderCutDerivative Q n i (u t (.inl j)))) : ∀ t ∈ Ioo (-r) r, u t ∈ K := by
    have hReal := carrierReached_real_symmetric_on_interval P M s n Q a u hr.1 U hU
      (fun w hw => hΩ w hw.1.1) haR haS (hu₀.symm ▸ hStart)
      (fun t ht => ⟨(hu t ht).1,(hu t ht).2.1,(hu t ht).2.2.1⟩)
    have hAHigh t ht j := carrierReachedConfigurationHigh_bounds_source ε 5 s n a (u t)
      (fun j => (hu t ht).2.2.1 (.inl j)) (mul_nonneg hBₗ (sq_nonneg _)) hHighA j
    have hAHigh' t ht j := (hAHigh t ht j).trans
      (ENNReal.ofReal_le_ofReal (hu t ht).2.1.2.le)
    have hRates := hPrices r hr u hu₀ hu
    have hzSup t ht := hSup s n Q a (u t) (hAHigh' t ht)
    have hzP t ht θ x k := reducedTaylor_readout_mem_eball_of_fits P s (Z (u t))
      (hΩ (u t) (hu t ht).2.1.1.1).1 Q θ x k
    have hzM t ht := reachedConfigurationReadout_mem_mass_eball M s n a (u t)
      (hΩ (u t) (hu t ht).2.1.1.1).2.1 Q
    let g (i : Axis) (j : ReducedComponent) := v₀ (i.succ,j)
    have hShift (t θ : ℝ) (x : Space3) :
        reachedConfigurationReadout s n 0 θ x a (u t) =
          reachedConfigurationReadout s n Q (θ - Q*x 2) x a (u t) := by
      ext j
      change (evalMode 0 (sourceDensity s (Z (u t) j)) θ x).re =
        (evalMode Q (sourceDensity s (Z (u t) j)) (θ - Q*x 2) x).re
      rw [← evalMode_change_carrier Q 0 θ x (sourceDensity s (Z (u t) j)),zero_mul,add_zero]
    have hNear (t : ℝ) (ht : t ∈ Ioo (-r) r) (θ : ℝ) (x : Space3) :
        ‖reachedConfigurationReadout s n Q θ x a (u t)‖ < Zmin :=
      (hzSup t ht θ x).trans_lt (hμSmall.trans_le (min_le_left _ _))
    have hSymm t ht := reachedConfigurationReadout_reducedInverse_symm s n a (u t) haS (hReal t ht).2 Q
    have hDivPrice t ht := hnDiv hL₀ hLcap a (u t) g
      (Real.sqrt_nonneg _) (norm_nonneg _) (hu t ht).2.1.1.2.le (hu t ht).2.1.2.le
      (hReal t ht).1 haR (hΩ (u t) (hu t ht).2.1.1.1).1 (hΩ (u t) (hu t ht).2.1.1.1).2.1
      (hΩ (u t) (hu t ht).2.1.1.1).2.2
      ((show ‖Z (u t)‖ < d by simpa only [Ω, mem_preimage, mem_ball, dist_zero_right]
        using (hu t ht).2.1.1.1).trans_le hd_div)
      (fun θ x => ⟨hzP t ht θ x,hzM t ht θ x,(hNear t ht θ x).trans_le (min_le_left _ _),hzSup t ht θ x⟩)
      (hu t ht).2.2.1 hMatch hEntry (fun i j => hHighV (i.succ,j))
      (fun i j => (hu t ht).2.2.2 j i) (hAHigh t ht) (hRate (u t) (hu t ht).2.1.1.1)
      (fun k θ x => (hRates t ht).1 k θ x |>.1)
    have hMean (t : ℝ) (ht : t ∈ Ioo (-r) r) :
        carrierReachedMeanRate n (u t) ≤ CM*(S^(1/4000 : ℝ)*μ^2) := by
      refine (hRates t ht).2.trans (mul_le_mul_of_nonneg_left ?_ hCM)
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hS.le hb₁) (sq_nonneg μ)
    have hForcingPrice t ht := hnForcing a (u t) g (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (Real.sqrt_nonneg _))
      (add_nonneg (mul_nonneg hBₗ (sq_nonneg μ)) (norm_nonneg _)) (hReal t ht).1 haR
      (hΩ (u t) (hu t ht).2.1.1.1).1 (hΩ (u t) (hu t ht).2.1.1.1).2.1
      ((hFd (u t) (hu t ht).2.1.1.1).trans_le (min_le_right _ _))
      (fun θ x => by
        simp only [hShift]
        exact ⟨(hNear t ht _ x).trans_le ((min_le_right _ _).trans (min_le_left _ _)),
          (hzSup t ht _ x).trans hμ₁⟩)
      (fun θ x k => by simp only [hShift]; exact hzP t ht _ x k)
      (fun θ x => by simp only [hShift]; exact hzM t ht _ x)
      (fun θ x => by simp only [hShift]; exact hSymm t ht _ x)
      (hu t ht).2.1.2.le
      (by exact (mul_le_mul_of_nonneg_left (hu t ht).2.1.1.2.le (by norm_num)).trans_eq (by ring))
      (hAHigh t ht) (hRate (u t) (hu t ht).2.1.1.1) (hRates t ht).1 hMatch hEntry
      (fun i j => (hu t ht).2.2.2 j i) (hMean t ht)
    have hLowPhys (t : ℝ) (ht : t ∈ Ioo (-r) r) (k : ReducedRate) (θ : ℝ) (x : Space3) :
        ‖(evalMode 0 (fun l ξ => cylinderCut n (u t (.inr k)) (l,ξ)) θ x).re‖ ≤ A*μ := by
      rw [← cylinderCutReadout_apply]
      exact ((hRates t ht).1 k θ x).1.trans (mul_le_mul_of_nonneg_right hGA hμ.le)
    have hTail (i : Axis) (j : ReducedComponent) (θ : ℝ) (x : Space3) :
        ‖(evalMode Q (phaseModeDerivative Q i (sourceDensity s (a j))) θ x).re -
          (cylinderCutReadout n Q θ x (v₀ (i.succ,j))).re‖ ≤ A*μ := by
      rw [cylinderCutReadout_apply, ← evalMode_change_carrier 0 Q, ← evalMode_change_carrier 0 Q]
      have h := (hForcingPrice 0 ⟨neg_lt_zero.mpr hr.1,hr.1⟩).1 i j (θ+Q*x 2-0*x 2) x
      rw [cylinderCutReadout_apply] at h
      refine h.trans ?_
      exact (by simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right hμ₁ hμ.le :
        μ^2 ≤ μ).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hA hμ.le)
    have hs₀ : 0 < s := by omega
    have hH' (t : ℝ) : 0 ≤ Hcut (u t) + (L₀-1)*μ :=
      add_nonneg (norm_nonneg _) (mul_nonneg (sub_nonneg.mpr hL₀) hμ.le)
    have hDuhamel t ht := hRowsPrice hs₀ n hε hε₁ Q a (u t) hμ.le hμ₁
      (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (Real.sqrt_nonneg _)) (hH' t)
      (fun k => ⟨carrierCutJetDensity_reality n _
        ((cylinderRealityReflection_eq_iff _).mp ((hReal t ht).1 (.inr k))),hLowPhys t ht k,
          hRate (u t) (hu t ht).2.1.1.1 k⟩)
      (by
        rw [show μ+2*E (u t)+(Hcut (u t)+(L₀-1)*μ) = L₀*μ+2*E (u t)+Hcut (u t) by ring]
        exact (hDivPrice t ht).1)
      (by
        rw [show μ+2*E (u t)+(Hcut (u t)+(L₀-1)*μ) = L₀*μ+2*E (u t)+Hcut (u t) by ring]
        exact (hDivPrice t ht).2.1)
    have hSignedNow := hSigned hs₀ n hε hε₁ Q hQ a u z₀ v₀ μ r L₀ hμ.le hμ₁ hr.1 hr.2 hL₀
      haR hMoment hu₀ hGrad₀
      (fun t ht => hHomHigh t (⟨(neg_le_neg hr.2).trans_lt ht.1,ht.2.trans_le hr.2⟩))
      (fun k => hu₀.symm ▸ hInitial k) (fun t ht => (hu t ht).1)
      (fun t ht => ⟨(hReal t ht).1,(hΩ (u t) (hu t ht).2.1.1.1).1,
        (hΩ (u t) (hu t ht).2.1.1.1).2.1,hzP t ht,hzM t ht,
        (hΩ (u t) (hu t ht).2.1.1.1).2.2,(hRow (u t) (hu t ht).2.1.1.1).2,hSymm t ht⟩)
      (fun t ht => (hu t ht).2.2)
      (fun t ht θ x => (hNear t ht θ x).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      hTail hLowPhys
      (by
        intro t ht j
        obtain ⟨hFlux,hGrad,hQuad,_⟩ := hDuhamel t ht j
        let p := L₀*μ^2+μ*(2*E (u t)+Hcut (u t))
        have hp : 0 ≤ p :=
          add_nonneg (mul_nonneg hL₀' (sq_nonneg μ))
            (mul_nonneg hμ.le (add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (norm_nonneg _)))
        have hKle := ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left Krow D) hp)
        have hDle := ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_right Krow D) hp)
        have hEq : μ*(μ+2*E (u t)+(Hcut (u t)+(L₀-1)*μ)) = p := by dsimp only [p]; ring
        rw [hEq] at hFlux hGrad hQuad
        exact ⟨fun i b => (hFlux i b).trans hKle,fun i b => (hGrad i b).trans hKle,
          fun k l => (hQuad k l).trans hKle,((hDivPrice t ht).2.2 j).trans hDle⟩)
      (by
        intro t ht j I b
        have hCompare : 2*E (u t) + Q*μ*H (u t) ≤
            2*((1+Q*μ^2)*E (u t)+Q*μ*H (u t)) := by
          have he : 0 ≤ (Q*μ^2)*E (u t) :=
            mul_nonneg (mul_nonneg hQ (sq_nonneg μ)) (Real.sqrt_nonneg _)
          have hh : 0 ≤ Q*μ*H (u t) := mul_nonneg (mul_nonneg hQ hμ.le)
            (add_nonneg (mul_nonneg hBₗ (sq_nonneg μ)) (norm_nonneg _))
          nlinarith only [he,hh]
        exact ((hForcingPrice t ht).2 j I b).trans
          ((mul_le_mul_of_nonneg_left hCompare hK).trans_eq (by ring)))
    obtain ⟨hUcont,hEcont,hBounds⟩ := hSignedNow
    have hHcont : ContinuousOn (fun t => H (u t)) (Ioo (-r) r) := hHC.comp_continuousOn hUcont
    have hNonneg (t : ℝ) (_ : t ∈ Ioo (-r) r) : 0 ≤ E (u t) ∧ 0 ≤ H (u t) :=
      ⟨Real.sqrt_nonneg _,add_nonneg (mul_nonneg hBₗ (sq_nonneg _)) (norm_nonneg _)⟩
    have hBoot := hStrict Q hQ hQmax hr.2 (fun t => E (u t)) (fun t => H (u t))
      hEcont hHcont hNonneg (fun t ht => (hBounds t ht).1) (fun t ht => (hBounds t ht).2)
    intro t ht
    exact ⟨⟨⟨hFitHalf (u t) (hu t ht).2.1.2.le,(hBoot t ht).1.le⟩,(hBoot t ht).2.le⟩,
      funext ((hu t ht).2.2.1)⟩
  obtain ⟨u,hu₀,hu⟩ := hContinue n Q a v₀ hT
    (show 0 ≤ R by dsimp only [R]; positivity) hU hKClosed hKU (fun w hw => hΩ w hw.1.1)
    hClosed hx₀ hImprove
  have hReal := carrierReached_real_symmetric_on_interval P M s n Q a u hT U hU
    (fun w hw => hΩ w hw.1.1) haR haS (hu₀.symm ▸ hStart)
    (fun t ht => ⟨(hu t ht).1,hKU (hu t ht).2.1,(hu t ht).2.2.1⟩)
  have hFinal := hPrices T ⟨hT,le_rfl⟩ u hu₀
    (fun t ht => ⟨(hu t ht).1,hKU (hu t ht).2.1,(hu t ht).2.2⟩)
  refine ⟨u,hu₀,fun t ht => ?_⟩
  obtain ⟨hd',hKt,hCut,hComp⟩ := hu t ht
  have hΩt := (hKU hKt).1.1
  exact ⟨hd',(hReal t ht).1,(hReal t ht).2,(hΩ (u t) hΩt).1,(hΩ (u t) hΩt).2.1,
    (hRow (u t) hΩt).1,(hRow (u t) hΩt).2,hCut,hComp,hKt.1.1.2,hKt.1.2,(hFinal t ht).1⟩

end QG.Scalar.Geometry.AuxiliaryPrice
