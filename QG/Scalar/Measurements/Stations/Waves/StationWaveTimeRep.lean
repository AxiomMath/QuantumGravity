import QG.Scalar.Measurements.Stations.Waves.StationWaveTimeColumn
import QG.Scalar.Measurements.Stations.Waves.StationWaveSignal
import QG.Scalar.Measurements.Stations.Waves.StationWaveConj
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! The conjugated radial Fourier coefficient has the time column as a local representative. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel.Null
open scoped ComplexConjugate ContDiff InnerProductSpace Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWaveTimeRep {b l : ℝ} (hl : 0 < l) (hb : l < b)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) {W : ℝ × ℝ → ℝ}
    (hW : ContinuousOn W (Icc (0:ℝ) l ×ˢ Icc (0:ℝ) b))
    {χ : ℝ × ℝ → ℝ}
    (hχ : ∀ s ∈ Icc (0:ℝ) l, ∀ r ∈ Ioc (0:ℝ) b, χ (s,r) = ψ s)
    (path : ModeIndex → ℝ → Lp ℝ 2 (volume : Measure ℝ)) (i : ModeIndex × ℤ)
    (hc : Continuous (path i.1))
    (hpath : ∀ s, ⇑(path i.1 s) =ᵐ[volume] fun r => stationWaveLoad χ W (s,r)) :
    ∀ᵐ r : ℝ ∂volume, r ∈ Ioc (0:ℝ) b →
      conj (stationWaveCoeff hl path i r) = stationWaveTimeColumn l ψ W i.2 r := by
  let q := stationWaveCoeff hl path i
  let G := stationWaveConj q
  let C := stationWaveTimeColumn l ψ W i.2
  have hG : LocallyIntegrable (⇑G) volume := (Lp.memLp G).locallyIntegrable (by norm_num)
  have hC : ContinuousOn C (Icc 0 b) :=
    (stationWaveTimeColumn_pair hl hb hψ hW i.2 (f := 0) continuous_const (by simp)).1
  have hDiff : LocallyIntegrableOn (fun r => G r - C r) (Ioo 0 b) volume :=
    (hG.locallyIntegrableOn _).sub
      ((hC.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
  have hZero : ∀ᵐ r : ℝ ∂volume, r ∈ Ioo 0 b → G r - C r = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hDiff
    intro g hg hgc hs
    let f (r : ℝ) : ℂ := g r
    have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hg
    have hfc : HasCompactSupport f := hgc.comp_left Complex.ofReal_zero
    have hfs : tsupport f ⊆ Ioo 0 b :=
      (closure_mono (fun r hr hg₀ => hr (by simp [f, hg₀])) : tsupport f ⊆ tsupport g).trans hs
    have hOff (r : ℝ) (hr : r ∉ Ioc 0 b) : g r = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hr' => hr (Ioo_subset_Ioc_self (hs hr')))
    have hLp : MemLp f 2 (volume : Measure ℝ) := hf.continuous.memLp_of_hasCompactSupport hfc
    let y := hLp.toLp f
    have hPair : ⟪q,y⟫_ℂ = stationWaveSignal l χ W i.2 f :=
      stationWaveCoeff_signal hl χ W path i hc hpath hLp.coeFn_toLp
    have hCutoff : stationWaveSignal l χ W i.2 f =
        stationWaveSignal l (fun z => ψ z.1) W i.2 f := by
      unfold stationWaveSignal
      apply intervalIntegral.integral_congr
      intro s hs'
      rw [uIcc_of_le hl.le] at hs'
      apply integral_congr_ae
      filter_upwards with r
      by_cases hr : r ∈ Ioc (0:ℝ) b
      · simp only [stationWaveLoad, hχ s hs' r hr]
      · simp [f, hOff r hr]
    have hLeft : ⟪q,y⟫_ℂ = ∫ r, g r • G r := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hLp.coeFn_toLp, stationWaveConj_apply q] with r hy hGr
      change ⟪q r,y r⟫_ℂ = g r • G r
      rw [RCLike.inner_apply', hy, hGr, Complex.real_smul]
      exact mul_comm _ _
    have hRight : (∫ r in Ioc (0:ℝ) b, C r * f r) = ∫ r, g r • C r := by
      simp only [f, Complex.real_smul, mul_comm (C _)]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr => by simp [hOff r hr])
    have hInt : Integrable (fun r => g r • C r) := by
      apply ((hg.continuous.continuousOn.smul hC).integrableOn_compact
        isCompact_Icc).integrable_of_forall_notMem_eq_zero
      intro r hr
      change g r • C r = 0
      rw [hOff r (fun hr' => hr (Ioc_subset_Icc_self hr')), zero_smul]
    simp_rw [smul_sub]
    rw [integral_sub (hG.integrable_smul_left_of_hasCompactSupport hg.continuous hgc) hInt,
      sub_eq_zero, ← hLeft, hPair, hCutoff,
      (stationWaveTimeColumn_pair hl hb hψ hW i.2 hf.continuous hfs).2, hRight]
  filter_upwards [hZero, (volume : Measure ℝ).ae_ne b, stationWaveConj_apply q]
    with r hr hne hGr
  intro h
  exact hGr.symm.trans (sub_eq_zero.mp (hr ⟨h.1,lt_of_le_of_ne h.2 hne⟩))

end QG.Scalar.Measurements.Stations
