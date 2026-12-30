import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesIntegrated
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The strong time derivative of physical grazing waves with moving centres. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel Filter Set MeasureTheory
open scoped Classical Topology ENNReal

open private grazingIntegrated_measurable_deriv
  from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesIntegrated

set_option autoImplicit false
set_option maxHeartbeats 1200000


private theorem grazingWaveLp_dominated {L : Filter ℝ} [L.IsCountablyGenerated]
    {U : ℝ → Lp ℂ 2 (volume : Measure Space3)} {V : Lp ℂ 2 (volume : Measure Space3)}
    {F : ℝ → Space3 → ℂ} {G : Space3 → ℂ} {M : Space3 → ℝ}
    (hM : Integrable (fun z => (2*M z)^2) volume)
    (hU : ∀ᶠ s in L, ⇑(U s) =ᵐ[volume] F s) (hV : ⇑V =ᵐ[volume] G)
    (hF : ∀ᶠ s in L, ∀ z, ‖F s z‖ ≤ M z) (hG : ∀ z, ‖G z‖ ≤ M z)
    (hLim : ∀ᵐ z ∂volume, Tendsto (fun s => F s z) L (𝓝 (G z))) :
    Tendsto U L (𝓝 V) := by
  let W (s : ℝ) (z : Space3) := ‖F s z - G z‖^2
  have hRep : ∀ᶠ s in L, (fun z => ‖(U s - V) z‖^2) =ᵐ[volume] W s := by
    filter_upwards [hU] with s hs
    filter_upwards [Lp.coeFn_sub (U s) V, hs, hV] with z hz hu hv
    simp only [W, hz, Pi.sub_apply, hu, hv]
  have hMeas : ∀ᶠ s in L, AEStronglyMeasurable (W s) volume :=
    hRep.mono fun s hs => ((Lp.aestronglyMeasurable (U s - V)).norm.pow 2).congr hs
  have hBound : ∀ᶠ s in L, ∀ᵐ z ∂volume, ‖W s z‖ ≤ (2*M z)^2 := by
    filter_upwards [hF] with s hs
    refine ae_of_all _ fun z => ?_
    dsimp only [W]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _) _ _
    exact (norm_sub_le _ _).trans ((add_le_add (hs z) (hG z)).trans_eq (two_mul _).symm)
  have hLim' : ∀ᵐ z ∂volume, Tendsto (fun s => W s z) L (𝓝 0) := by
    filter_upwards [hLim] with z hz
    have hgz : Tendsto (fun _ : ℝ => G z) L (𝓝 (G z)) := tendsto_const_nhds
    simpa only [W, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using (hz.sub hgz).norm.pow 2
  have hIntegral : Tendsto (fun s => ∫ z, W s z) L (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence (f := fun _ => 0)
        (fun z => (2*M z)^2) hMeas hBound hM hLim'
  have hNorm : (fun s => ∫ z, W s z) =ᶠ[L] fun s => ‖U s - V‖^2 := by
    filter_upwards [hRep] with s hs
    let u := U s - V
    change (∫ z, W s z) = ‖u‖^2
    calc
      _ = ∫ z, ‖u z‖^2 := integral_congr_ae hs.symm
      _ = _ := by
        symm
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
          ← integral_re (L2.integrable_inner (𝕜 := ℂ) u u)]
        exact integral_congr_ae (ae_of_all _ fun z => (norm_sq_eq_re_inner (𝕜 := ℂ) (u z)).symm)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using (hIntegral.congr' hNorm).sqrt

theorem pilotGrazingWave_L2_derivative {I : Set ℝ} (hI : IsOpen I) (hc : Convex ℝ I)
    {l B R : ℝ} (hl : 1 ≤ l) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (y : ℝ → Space3) (hy : ∀ t ∈ I, ‖y t‖ ≤ R) (f : ℝ → Space3 → ℂ)
    (hf : ∀ t, Continuous (f t))
    (hd : ∀ t ∈ I, ∀ z, DifferentiableAt ℝ (fun s => f s z) t ∧
      (1+‖l • (z-y t)‖)^3 * (‖f t z‖ + ‖deriv (fun s => f s z) t‖) ≤ B) :
    ∃ u v : ℝ → Lp ℂ 2 (volume : Measure Space3), ∀ t ∈ I,
      ⇑(u t) =ᵐ[volume] f t ∧ ⇑(v t) =ᵐ[volume] (fun z => deriv (fun s => f s z) t) ∧
        HasDerivAt u (v t) t := by
  let D (t : ℝ) (z : Space3) := deriv (fun s => f s z) t
  let C := B * (1+R)^3
  let M (z : Space3) := C / (1+‖z‖)^3
  have hl₀ : 0 ≤ l := zero_le_one.trans hl
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hM₀ (z : Space3) : 0 ≤ M z := by dsimp only [M]; positivity
  have hDecay (t : ℝ) (ht : t ∈ I) (z : Space3) :
      ‖f t z‖ ≤ M z ∧ ‖D t z‖ ≤ M z := by
    have hDist : ‖z‖ ≤ ‖z-y t‖ + R := by
      calc
        ‖z‖ = ‖z-y t + y t‖ := by rw [sub_add_cancel]
        _ ≤ ‖z-y t‖ + ‖y t‖ := norm_add_le _ _
        _ ≤ _ := add_le_add (le_refl _) (hy t ht)
    have hScale : ‖z-y t‖ ≤ ‖l • (z-y t)‖ := by
      rw [norm_smul, Real.norm_of_nonneg hl₀]
      exact le_mul_of_one_le_left (norm_nonneg _) hl
    have hWeight : (1+‖z‖)^3 ≤ (1+R)^3 * (1+‖l • (z-y t)‖)^3 := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity) _ _
      calc
        _ ≤ 1 + ‖l • (z-y t)‖ + R := by linarith only [hDist, hScale]
        _ ≤ _ := by nlinarith only [mul_nonneg hR (norm_nonneg (l • (z-y t)))]
    have hBoth : ‖f t z‖ + ‖D t z‖ ≤ M z := by
      apply (le_div_iff₀ (by positivity : 0 < (1+‖z‖)^3)).mpr
      calc
        _ = (1+‖z‖)^3 * (‖f t z‖ + ‖D t z‖) := mul_comm _ _
        _ ≤ ((1+R)^3 * (1+‖l • (z-y t)‖)^3) * (‖f t z‖ + ‖D t z‖) :=
          mul_le_mul_of_nonneg_right hWeight (by positivity)
        _ ≤ C := by
          dsimp only [C]
          rw [mul_assoc, mul_comm B]
          exact mul_le_mul_of_nonneg_left (hd t ht z).2 (by positivity)
    exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hBoth,
      (le_add_of_nonneg_left (norm_nonneg _)).trans hBoth⟩
  obtain ⟨_, _, l2⟩ := pilotGrazingSeries_L2
  have hMem (g : Space3 → ℂ) (hg : AEStronglyMeasurable g volume) (hb : ∀ z, ‖g z‖ ≤ M z) :
      MemLp g 2 volume := by
    obtain ⟨h, _⟩ := l2 (l := 1) (B := C) zero_lt_one hC 0 g hg (fun z => by
      simp only [sub_zero, one_smul, Real.sqrt_one, one_mul]
      simpa only [mul_comm] using (le_div_iff₀ (by positivity : 0 < (1+‖z‖)^3)).mp (hb z))
    exact h
  have hMcont : Continuous M := by
    unfold M
    exact continuous_const.div ((continuous_const.add continuous_norm).pow 3) (fun z => by positivity)
  have hMnorm (z : Space3) : ‖(M z : ℂ)‖ = M z := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hM₀ z)]
  have hMLp := hMem (fun z => (M z : ℂ))
    (Complex.continuous_ofReal.comp hMcont).aestronglyMeasurable (fun z => (hMnorm z).le)
  have hMajorant : Integrable (fun z => (2*M z)^2) volume := by
    simpa only [hMnorm, mul_pow] using
      (hMLp.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul ((2 : ℝ)^2)
  have hfLp (t : ℝ) (ht : t ∈ I) : MemLp (f t) 2 volume :=
    hMem (f t) (hf t).aestronglyMeasurable (fun z => (hDecay t ht z).1)
  have hdLp (t : ℝ) (ht : t ∈ I) : MemLp (D t) 2 volume :=
    hMem (D t) (grazingIntegrated_measurable_deriv hf t (fun z => (hd t ht z).1)).aestronglyMeasurable
      (fun z => (hDecay t ht z).2)
  let u (t : ℝ) : Lp ℂ 2 (volume : Measure Space3) := if ht : t ∈ I then (hfLp t ht).toLp (f t) else 0
  let v (t : ℝ) : Lp ℂ 2 (volume : Measure Space3) := if ht : t ∈ I then (hdLp t ht).toLp (D t) else 0
  have hu (t : ℝ) (ht : t ∈ I) : ⇑(u t) =ᵐ[volume] f t := by
    simpa only [u, dite_eq_left ht] using (hfLp t ht).coeFn_toLp
  have hv (t : ℝ) (ht : t ∈ I) : ⇑(v t) =ᵐ[volume] D t := by
    simpa only [v, dite_eq_left ht] using (hdLp t ht).coeFn_toLp
  refine ⟨u, v, fun t ht => ⟨hu t ht, hv t ht, hasDerivAt_iff_tendsto_slope.mpr ?_⟩⟩
  have hNear : ∀ᶠ s in 𝓝[≠] t, s ∈ I := nhdsWithin_le_nhds (hI.eventually_mem ht)
  have hAway : ∀ᶠ s in 𝓝[≠] t, s ≠ t := self_mem_nhdsWithin
  refine grazingWaveLp_dominated (F := fun s z => slope (fun r => f r z) t s) hMajorant
    ?_ (hv t ht) ?_ (fun z => (hDecay t ht z).2) ?_
  · filter_upwards [hNear] with s hs
    rw [slope_def_module]
    filter_upwards [Lp.coeFn_smul (s-t)⁻¹ (u s - u t), Lp.coeFn_sub (u s) (u t),
      hu s hs, hu t ht] with z hsmul hsub hfs hft
    simp only [hsmul, Pi.smul_apply, hsub, Pi.sub_apply, hfs, hft, slope_def_module]
  · filter_upwards [hNear, hAway] with s hs hst
    intro z
    have hLip := hc.norm_image_sub_le_of_norm_deriv_le
      (fun r hr => (hd r hr z).1) (fun r hr => (hDecay r hr z).2) ht hs
    rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv]
    calc
      _ ≤ |s-t|⁻¹ * (M z * ‖s-t‖) :=
        mul_le_mul_of_nonneg_left hLip (inv_nonneg.mpr (abs_nonneg _))
      _ = _ := by
        rw [Real.norm_eq_abs, mul_comm (M z), ← mul_assoc,
          inv_mul_cancel₀ (abs_ne_zero.mpr (sub_ne_zero.mpr hst)), one_mul]
  · exact ae_of_all _ fun z => (hd t ht z).1.hasDerivAt.tendsto_slope

end QG.Scalar.Measurements.Stations
