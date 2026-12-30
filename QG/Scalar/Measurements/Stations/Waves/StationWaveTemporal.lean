import QG.Scalar.Measurements.Stations.Waves.StationWaveSmooth

/-! Absorb the radial cutoff into the smooth radial test. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Fields QG.Scalar.Geometry

set_option autoImplicit false

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

theorem StationWaveBoundsOn.temporal {c : Constants} {b l : ℝ}
    {W : Label → ModeIndex → QuotientPoint → ℝ} {ψ ζ : ℝ → ℝ}
    {A : FrameOp} {n : ℕ} {K M δ : ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (hs : tsupport ζ ⊆ Ioo (-b) b) (hb : ∀ r, |ζ r| ≤ 1) (hM : 0 ≤ M)
    (h : StationWaveBoundsOn c b l b W (fun z => ψ z.1) A n K M δ) :
    StationWaveSmoothBounds c b l W (fun z => ψ z.1 * ζ z.2) A n K M δ := by
  obtain ⟨q, hq, hFactors, tests⟩ := h
  refine ⟨q, hq, hFactors, ?_⟩
  intro i hi f hf hfSupp
  let g (r : ℝ) : ℂ := ζ r • f r
  have hg : ContDiff ℝ ∞ g := hζ.smul hf
  have hgSupp : tsupport g ⊆ Ioo 0 b := by
    intro r hr
    exact ⟨(hfSupp (tsupport_smul_subset_right ζ f hr)).1,
      (hs (tsupport_smul_subset_left ζ f hr)).2⟩
  have hfCompact : HasCompactSupport f :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport f) (hfSupp.trans Ioo_subset_Icc_self)
  have hgCompact : HasCompactSupport g := hfCompact.mono (Function.support_smul_subset_right ζ f)
  have hfLp : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hfCompact
  have hgLp : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hgCompact
  have hNorm : Real.sqrt (∫ r : ℝ, ‖g r‖^2) ≤ Real.sqrt (∫ r : ℝ, ‖f r‖^2) := by
    apply Real.sqrt_le_sqrt
    refine integral_mono_ae (hgLp.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
      (hfLp.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)) (ae_of_all _ fun r => ?_)
    have hPoint : ‖g r‖ ≤ ‖f r‖ := by
      change ‖ζ r • f r‖ ≤ ‖f r‖
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb r)
    exact pow_le_pow_left₀ (norm_nonneg _) hPoint 2
  have hSignal : (fun w => stationWaveSignal l (fun z => ψ z.1 * ζ z.2) (W w i.1) i.2 f) =
      fun w => stationWaveSignal l (fun z => ψ z.1) (W w i.1) i.2 g := by
    funext w
    unfold stationWaveSignal
    apply intervalIntegral.integral_congr
    intro s _
    apply integral_congr_ae
    refine ae_of_all _ fun r => ?_
    by_cases hr : 0 < r
    · simp [stationWaveLoad, hr, g, Complex.real_smul, smul_eq_mul]
      ring
    · simp [stationWaveLoad, hr]
  let price (y : ℝ → ℂ) (H : ℝ) :=
    M * Real.sqrt (∫ r : ℝ, ‖y r‖^2) / (1+H+(i.1.degree:ℝ)+|(i.2:ℝ)|)^13
  have hPrice {H : ℝ} (hH : 1 ≤ H) : price g H ≤ price f H := by
    have hH₀ : 0 ≤ H := zero_le_one.trans hH
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNorm hM) (by positivity)
  have hTransfer {H : ℝ} (hH : 1 ≤ H) {z : Amp} (hz : Amplitude z)
      (hApprox : StationWaveApprox c A q
        (fun w => stationWaveSignal l (fun p => ψ p.1) (W w i.1) i.2 g) hz (price g H)) :
      StationWaveApprox c A q
        (fun w => stationWaveSignal l (fun p => ψ p.1 * ζ p.2) (W w i.1) i.2 f) hz (price f H) := by
    rw [hSignal]
    intro ε hε
    obtain ⟨w, u, hw, hu, hBound⟩ := hApprox ε hε
    refine ⟨w, u, hw, hu, hBound.trans ?_⟩
    have hzNorm : 0 ≤ normAmp z := Real.sqrt_nonneg _
    exact add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hPrice hH) hzNorm) (show (0 : ℝ) ≤ 2 by norm_num)) le_rfl
  obtain ⟨sign, shell⟩ := tests i hi g hg hgSupp
  constructor
  · intro hSign z hz hUnit
    exact hTransfer le_rfl hz.1 (sign hSign z hz hUnit)
  · intro H hH hGap z hz hUnit hShell
    exact hTransfer hH hz.1 (shell H hH hGap z hz hUnit hShell)

end QG.Scalar.Measurements.Stations
