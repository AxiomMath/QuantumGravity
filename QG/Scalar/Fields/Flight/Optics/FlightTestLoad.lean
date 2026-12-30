import QG.Scalar.Measurements.Stations.Waves.StationWaveWindow
import QG.Scalar.Measurements.Stations.Waves.StationWaveRadialPair

/-! A smooth representative and real forcing costs for one normalized time mode. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem flight_test_load {l d : ℝ} (hl : 0 < l) (hd : l < d)
    {χ : ℝ × ℝ → ℝ} (hχ : StationWaveWindow 0 l d χ)
    (n : ℤ) {y : Lp ℂ 2 (volume : Measure ℝ)} (hy : StationWaveAnnular y) :
    let F := stationWavePolynomial l {n} (fun _ => y)
    Continuous F ∧
    ∃ w : ℝ × ℝ → ℂ, ContDiff ℝ ∞ w ∧ (∀ s, (s,(0:ℝ)) ∉ tsupport w) ∧
      (∀ s, ⇑(F s) =ᵐ[volume] fun r => w (s,r)) ∧
      (∫ t in (0:ℝ)..d, ∫ r in (0:ℝ)..d, (stationWaveLoad χ (Complex.re ∘ w) (t,r))^2) ≤ ‖y‖^2 ∧
      (∫ t in (0:ℝ)..d, ∫ r in (0:ℝ)..d, (stationWaveLoad χ (Complex.im ∘ w) (t,r))^2) ≤ ‖y‖^2 := by
  intro F
  have hF : Continuous F := by
    unfold F stationWavePolynomial
    simp only [Finset.sum_singleton]
    exact continuous_const.smul
      (((map_continuous (fourier n)).comp (AddCircle.continuous_mk' l)).smul continuous_const)
  have hNorm : (∫ s in (0:ℝ)..l, ‖F s‖^2) = ‖y‖^2 := by
    simpa only [F, sub_zero, Finset.sum_singleton] using
      stationWavePolynomial_norm hl {n} (fun _ => y)
  obtain ⟨w, hw, hAxis, hRep⟩ :=
    stationWavePolynomialRep hl {n} (fun _ => y) (fun _ => hy)
  have hd₀ := hl.trans hd
  have hPair (t : ℝ) (ht : t ∈ Icc 0 l) :
      (∫ r in (0:ℝ)..d, (stationWaveLoad χ (Complex.re ∘ w) (t,r))^2) ≤ ‖F t‖^2 ∧
      (∫ r in (0:ℝ)..d, (stationWaveLoad χ (Complex.im ∘ w) (t,r))^2) ≤ ‖F t‖^2 := by
    have hOff (r : ℝ) (hr : d ≤ r) : χ (t,r) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hs =>
        (hχ.support (t,r) hs).2.2.not_ge (by dsimp; linarith only [ht.1, hr])
    have hZero : ⇑(0 : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] fun r : ℝ =>
        if 0 < r then χ (t,r) • (((0:ℝ):ℂ) + Complex.I * ((0:ℝ):ℂ)) else 0 := by
      filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure ℝ))] with r hr
      simpa only [Complex.ofReal_zero, mul_zero, add_zero, smul_zero, ite_self, Pi.zero_apply]
        using hr
    exact (stationWaveRadialPair hd₀ (fun _ => 0) (fun _ => 0) (fun r => χ (t,r))
      (fun r => hχ.bound (t,r)) hOff (fun r => w (t,r))
      (hχ.smooth.continuous.comp (continuous_const.prodMk continuous_id))
      (hw.continuous.comp (continuous_const.prodMk continuous_id)) hZero (hRep t)).2
  have hCost (g : ℝ × ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
      (hOff : ∀ p ∈ tsupport g, p.1 < l)
      (hBound : ∀ t ∈ Icc 0 l, (∫ r in (0:ℝ)..d, (g (t,r))^2) ≤ ‖F t‖^2) :
      (∫ t in (0:ℝ)..d, ∫ r in (0:ℝ)..d, (g (t,r))^2) ≤ ‖y‖^2 := by
    let J (t : ℝ) := ∫ r in (0:ℝ)..d, (g (t,r))^2
    have hJ : Continuous J := by
      simp only [J, intervalIntegral.integral_of_le hd₀.le, ← integral_Icc_eq_integral_Ioc]
      refine continuous_parametric_integral_of_continuous (μ := volume)
        (f := fun t r => (g (t,r))^2) ?_ isCompact_Icc
      change Continuous (fun p : ℝ × ℝ => (g p)^2)
      exact hg.continuous.pow 2
    have hTail : (∫ t in l..d, J t) = 0 := by
      rw [← intervalIntegral.integral_zero (a := l) (b := d)]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hd.le] at ht
      have hZero (r : ℝ) : g (t,r) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hs => not_lt_of_ge ht.1 (hOff (t,r) hs)
      simp only [J, hZero, zero_pow (by decide : (2 : ℕ) ≠ 0), intervalIntegral.integral_zero]
    change (∫ t in (0:ℝ)..d, J t) ≤ _
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hJ.intervalIntegrable 0 l) (hJ.intervalIntegrable l d), hTail, add_zero, ← hNorm]
    exact intervalIntegral.integral_mono_on hl.le (hJ.intervalIntegrable _ _)
      ((hF.norm.pow 2).intervalIntegrable _ _) hBound
  obtain ⟨hRe, _, hReSupp⟩ := hχ.load (Complex.reCLM.contDiff.comp hw)
    (fun s hs => hAxis s (tsupport_comp_subset Complex.zero_re _ hs))
  obtain ⟨hIm, _, hImSupp⟩ := hχ.load (Complex.imCLM.contDiff.comp hw)
    (fun s hs => hAxis s (tsupport_comp_subset Complex.zero_im _ hs))
  exact ⟨hF, w, hw, hAxis, hRep,
    hCost _ hRe (fun p hp => (hReSupp p hp).2.1) (fun t ht => (hPair t ht).1),
    hCost _ hIm (fun p hp => (hImSupp p hp).2.1) (fun t ht => (hPair t ht).2)⟩

end QG.Scalar.Fields
