import QG.Geometry.Constraints.Weights
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! A Schwartz decomposition for the flat Laplacian with a rescaled low-frequency remainder. -/

noncomputable section

open Filter Function MeasureTheory Metric Set SchwartzMap FourierTransform LineDeriv Laplacian
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap Topology
namespace QG.Geometry
open ScalarModel

private abbrev ComplexTest := 𝓢(Space3, ℂ)

private def cutoff : ContDiffBump (0 : Space3) :=
  ⟨2, 3, by norm_num, by norm_num⟩

private def innerCutoff : ContDiffBump (0 : Space3) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private def denominator (ξ : Space3) : ℝ := ‖ξ‖ ^ 2 + innerCutoff ξ

private theorem one_le_denominator (ξ : Space3) : 1 ≤ denominator ξ := by
  by_cases hξ : ‖ξ‖ ≤ 1
  · unfold denominator
    rw [innerCutoff.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hξ)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · exact (show 1 ≤ ‖ξ‖ ^ 2 by nlinarith [norm_nonneg ξ]).trans
      (le_add_of_nonneg_right (innerCutoff.nonneg' ξ))

private theorem hasTemperateGrowth_inv_of_one_le {g : Space3 → ℝ}
    (hg : HasTemperateGrowth g) (hg₁ : ∀ x, 1 ≤ g x) :
    HasTemperateGrowth (fun x => (g x)⁻¹) := by
  let U : Set ℝ := Ioi (1 / 2)
  have hU : IsOpen U := isOpen_Ioi
  have hrange : range g ⊆ U := by
    rintro _ ⟨x, rfl⟩
    exact lt_of_lt_of_le (by norm_num) (hg₁ x)
  have hsmooth : ContDiffOn ℝ ∞ (fun x : ℝ => 1 / x) U := by
    apply contDiffOn_const.div contDiffOn_id
    intro x hx
    exact (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hx).ne'
  suffices HasTemperateGrowth ((fun x : ℝ => 1 / x) ∘ g) by simpa [one_div, Function.comp_def] using this
  apply HasTemperateGrowth.comp' hrange hU.uniqueDiffOn hsmooth _ hg
  intro N
  let C (n : ℕ) := (n.factorial : ℝ) * 2 ^ (n + 1)
  refine ⟨0, ∑ n ∈ Finset.range (N + 1), C n, by positivity, ?_⟩
  intro n hn x hx
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    iteratedDerivWithin_one_div n hU hx, pow_zero, mul_one]
  have hx₀ : 0 < x := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hx
  have hxInv : x⁻¹ ≤ 2 := by
    change (1 / 2 : ℝ) < x at hx
    exact (inv_le_comm₀ hx₀ (by norm_num)).2 (by simpa [one_div] using hx.le)
  have hz : (-1 : ℤ) - ↑n = -(↑(n + 1 : ℕ) : ℤ) := by omega
  simp only [hz]
  change ‖(-1 : ℝ) ^ n * (n.factorial : ℝ) * x ^ (-(↑(n + 1 : ℕ) : ℤ))‖ ≤ _
  rw [zpow_neg, zpow_natCast, ← inv_pow, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, Real.norm_natCast, norm_pow, Real.norm_of_nonneg (inv_nonneg.mpr hx₀.le)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hx₀.le) hxInv _) (by positivity)).trans
    (Finset.single_le_sum (f := C) (fun _ _ => by positivity) (Finset.mem_range_succ_iff.mpr hn))

private def quotient (ξ : Space3) : ℝ := (1 - cutoff ξ) * (denominator ξ)⁻¹

private theorem quotient_growth : HasTemperateGrowth quotient := by
  have hc := cutoff.hasCompactSupport.hasTemperateGrowth cutoff.contDiff
  have hi := innerCutoff.hasCompactSupport.hasTemperateGrowth innerCutoff.contDiff
  have hd : HasTemperateGrowth denominator := (hasTemperateGrowth_norm_sq Space3).add hi
  exact ((HasTemperateGrowth.const 1).sub hc).mul
    (hasTemperateGrowth_inv_of_one_le hd one_le_denominator)

private theorem norm_sq_mul_quotient (ξ : Space3) :
    ‖ξ‖ ^ 2 * quotient ξ = 1 - cutoff ξ := by
  by_cases hξ : ‖ξ‖ ≤ 2
  · have hc := cutoff.one_of_mem_closedBall
      (by rw [mem_closedBall, dist_zero_right]; exact hξ)
    simp [quotient, hc]
  · have hi := innerCutoff.zero_of_le_dist
      (by rw [dist_zero_right]; exact (lt_of_not_ge hξ).le)
    have hξ₀ : 0 < ‖ξ‖ := lt_trans (by norm_num) (lt_of_not_ge hξ)
    rw [quotient, denominator, hi, add_zero]
    field_simp [hξ₀.ne']

private def scaledCutoff (s : ℝ) (ξ : Space3) : ℝ := cutoff (s⁻¹ • ξ)

private theorem scaledCutoff_growth (s : ℝ) : HasTemperateGrowth (scaledCutoff s) := by
  have hc := cutoff.hasCompactSupport.hasTemperateGrowth cutoff.contDiff
  exact hc.comp (by fun_prop)

private def highMultiplier (s : ℝ) (ξ : Space3) : ℝ :=
  (-(2 * Real.pi) ^ 2 * s ^ 2)⁻¹ * quotient (s⁻¹ • ξ)

private theorem highMultiplier_growth (s : ℝ) : HasTemperateGrowth (highMultiplier s) :=
  (HasTemperateGrowth.const _).mul (quotient_growth.comp (by fun_prop))

private theorem highMultiplier_identity {s : ℝ} (hs : 0 < s) (ξ : Space3) :
    -(2 * Real.pi) ^ 2 * (‖ξ‖ ^ 2 * highMultiplier s ξ) = 1 - scaledCutoff s ξ := by
  have hscale : -(2 * Real.pi) ^ 2 * (‖ξ‖ ^ 2 * (-(2 * Real.pi) ^ 2 * s ^ 2)⁻¹) =
      ‖s⁻¹ • ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    field_simp [hs.ne', Real.pi_pos.ne']
  unfold highMultiplier scaledCutoff
  rw [← mul_assoc (‖ξ‖ ^ 2), ← mul_assoc (-(2 * Real.pi) ^ 2), hscale, norm_sq_mul_quotient]

private def lowSpectrumFun (F : ComplexTest) (s : ℝ) (ξ : Space3) : ℂ :=
  cutoff ξ • F (s • ξ)

private theorem lowSpectrum_support (F : ComplexTest) (s : ℝ) :
    tsupport (lowSpectrumFun F s) ⊆ closedBall 0 3 := by
  apply closure_minimal _ isClosed_closedBall
  intro ξ hξ
  by_contra hnot
  have hc : cutoff ξ = 0 := cutoff.zero_of_le_dist
    (show cutoff.rOut ≤ dist ξ 0 from (not_le.mp hnot).le)
  exact hξ (by simp [lowSpectrumFun, hc])

private def lowSpectrum (F : ComplexTest) (s : ℝ) : ComplexTest :=
  HasCompactSupport.toSchwartzMap
    ((isCompact_closedBall (0 : Space3) 3).of_isClosed_subset isClosed_closure (lowSpectrum_support F s))
    (cutoff.contDiff.smul (F.smooth'.comp (by fun_prop)))

private theorem lowSpectrum_smooth (F : ComplexTest) :
    ContDiff ℝ ∞ (fun z : ℝ × Space3 => lowSpectrumFun F z.1 z.2) := by
  exact (cutoff.contDiff.comp contDiff_snd).smul (F.smooth'.comp (by fun_prop))

private theorem continuous_lowSpectrum_derivative (F : ComplexTest) (n : ℕ) :
    Continuous (fun z : ℝ × Space3 => iteratedFDeriv ℝ n (lowSpectrumFun F z.1) z.2) := by
  let J : ℝ × Space3 → ℂ := fun z => lowSpectrumFun F z.1 z.2
  let i : Space3 →L[ℝ] ℝ × Space3 := ContinuousLinearMap.inr ℝ ℝ Space3
  let P := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ) (fun _ : Fin n => i)
  have he (z : ℝ × Space3) : iteratedFDeriv ℝ n (lowSpectrumFun F z.1) z.2 =
      P (iteratedFDeriv ℝ n J z) := by
    let G := fun w : ℝ × Space3 => J ((z.1, 0) + w)
    have hG : ContDiff ℝ ∞ G := (lowSpectrum_smooth F).comp (by fun_prop)
    have hc : lowSpectrumFun F z.1 = G ∘ i := by
      funext x
      simp [G, J, i]
    rw [hc, i.iteratedFDeriv_comp_right hG _ (by simp)]
    change _ = (iteratedFDeriv ℝ n J z).compContinuousLinearMap (fun _ => i)
    rw [iteratedFDeriv_comp_add_left]
    simp [i]
  simp_rw [he]
  exact P.continuous.comp ((lowSpectrum_smooth F).continuous_iteratedFDeriv (by simp))

private theorem lowSpectrum_sub_support (F : ComplexTest) (s : ℝ) :
    tsupport (lowSpectrumFun F s - lowSpectrumFun F 0) ⊆ closedBall 0 3 := by
  apply closure_minimal _ isClosed_closedBall
  intro x h
  by_contra hx
  have hs : lowSpectrumFun F s x = 0 := notMem_support.mp
    (fun h' => hx (lowSpectrum_support F s (subset_closure h')))
  have h₀ : lowSpectrumFun F 0 x = 0 := notMem_support.mp
    (fun h' => hx (lowSpectrum_support F 0 (subset_closure h')))
  exact h (by simp [hs, h₀])

private theorem continuousAt_lowSpectrum (F : ComplexTest) :
    ContinuousAt (lowSpectrum F) 0 := by
  apply ((schwartz_withSeminorms ℝ Space3 ℂ).tendsto_nhds (lowSpectrum F) (lowSpectrum F 0)).2
  rintro ⟨k, n⟩ ε hε
  let K := closedBall (0 : Space3) 3
  let D (z : ℝ × Space3) := iteratedFDeriv ℝ n (lowSpectrumFun F z.1) z.2
  have hU := ((isCompact_Icc (α := ℝ) (a := -1) (b := 1)).prod
    (isCompact_closedBall (0 : Space3) 3)).uniformContinuousOn_of_continuous
    (continuous_lowSpectrum_derivative F n).continuousOn
  let δ₀ : ℝ := ε / (2 * (3 : ℝ) ^ k)
  have hδ₀ : 0 < δ₀ := by positivity
  obtain ⟨δ, hδ, hnear⟩ := Metric.uniformContinuousOn_iff.mp hU δ₀ hδ₀
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one hδ)] with s hs
  have hs' : |s| < min 1 δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
  have hsIcc : s ∈ Icc (-1 : ℝ) 1 := by
    have h := (abs_lt.mp (hs'.trans_le (min_le_left _ _)))
    exact ⟨h.1.le, h.2.le⟩
  have hbound : SchwartzMap.seminorm ℝ k n (lowSpectrum F s - lowSpectrum F 0) ≤ ε / 2 := by
    refine seminorm_le_bound ℝ k n _ (by positivity) fun x => ?_
    change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (lowSpectrumFun F s - lowSpectrumFun F 0) x‖ ≤ ε / 2
    by_cases hx : x ∈ K
    · have hp : dist (s, x) (0, x) < δ := by
        simpa [Prod.dist_eq, Real.dist_eq] using (hs'.trans_le (min_le_right _ _))
      have hb := hnear (s, x) ⟨hsIcc, hx⟩ (0, x) ⟨by norm_num, hx⟩ hp
      change dist (D (s, x)) (D (0, x)) < δ₀ at hb
      rw [dist_eq_norm] at hb
      have hDiff (t : ℝ) : ContDiff ℝ n (lowSpectrumFun F t) :=
        (lowSpectrum F t).smooth' |>.of_le (by simp)
      rw [iteratedFDeriv_sub (hDiff s) (hDiff 0)]
      have hx₃ : ‖x‖ ≤ 3 := by simpa [K, mem_closedBall, dist_zero_right] using hx
      calc
        _ ≤ (3 : ℝ) ^ k * δ₀ :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx₃ _) hb.le (norm_nonneg _) (by positivity)
        _ = ε / 2 := by dsimp [δ₀]; field_simp
    · have hzero : iteratedFDeriv ℝ n (lowSpectrumFun F s - lowSpectrumFun F 0) x = 0 := by
        apply notMem_support.mp
        exact fun h => hx (lowSpectrum_sub_support F s (support_iteratedFDeriv_subset n h))
      rw [hzero, norm_zero, mul_zero]
      positivity
  exact hbound.trans_lt (by linarith)

private def lowResidual (F : ComplexTest) (s : ℝ) : ComplexTest :=
  smulLeftCLM ℂ (scaledCutoff s) (𝓕 F)

private theorem lowResidual_inv_scale (F : ComplexTest) {s : ℝ} (hs : 0 < s) (x : Space3) :
    𝓕⁻ (lowResidual F s) x = s ^ 3 • (𝓕⁻ (lowSpectrum (𝓕 F) s)) (s • x) := by
  simp only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  have he := (volume : Measure Space3).integral_comp_inv_smul_of_nonneg
    (fun η => Real.fourierChar ⟪η, s • x⟫_ℝ • lowSpectrum (𝓕 F) s η) hs.le
  rw [finrank_euclideanSpace, Fintype.card_fin] at he
  rw [← he]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have hi : ⟪s⁻¹ • ξ, s • x⟫_ℝ = ⟪ξ, x⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_smul_right]
    field_simp [hs.ne']
  dsimp only
  rw [hi, lowResidual, smulLeftCLM_apply_apply (scaledCutoff_growth s)]
  change Real.fourierChar ⟪ξ, x⟫_ℝ • (cutoff (s⁻¹ • ξ) • (𝓕 F) ξ) =
    Real.fourierChar ⟪ξ, x⟫_ℝ • (cutoff (s⁻¹ • ξ) • (𝓕 F) (s • (s⁻¹ • ξ)))
  rw [smul_inv_smul₀ hs.ne']

private def highPotential (F : ComplexTest) (s : ℝ) : ComplexTest :=
  fourierMultiplierCLM ℂ (highMultiplier s) F

private theorem complex_decomposition (F : ComplexTest) {s : ℝ} (hs : 0 < s) :
    Δ (highPotential F s) + 𝓕⁻ (lowResidual F s) = F := by
  apply (fourierEquiv ℂ ComplexTest).injective
  change 𝓕 (Δ (highPotential F s) + 𝓕⁻ (lowResidual F s)) = 𝓕 F
  rw [FourierTransform.fourier_add, FourierTransform.fourier_fourierInv_eq,
    laplacian_eq_fourierMultiplierCLM, FourierTransform.fourier_smul,
    fourierMultiplierCLM_apply, fourier_fourierInv_eq, highPotential,
    fourierMultiplierCLM_apply, fourier_fourierInv_eq]
  ext ξ
  simp only [_root_.add_apply, _root_.smul_apply, lowResidual,
    smulLeftCLM_apply_apply (scaledCutoff_growth s),
    smulLeftCLM_apply_apply (highMultiplier_growth s),
    smulLeftCLM_apply_apply (hasTemperateGrowth_norm_sq Space3), smul_smul]
  rw [highMultiplier_identity hs ξ, ← add_smul, sub_add_cancel, one_smul]

private def realPart : ComplexTest →L[ℝ] Test :=
  SchwartzMap.postcompCLM Complex.reCLM

private theorem realPart_lineDeriv (v : Space3) (u : ComplexTest) :
    realPart (lineDerivOp v u) = lineDerivOp v (realPart u) := by
  ext x
  simp only [realPart, postcompCLM_apply, lineDerivOp_apply_eq_fderiv]
  change Complex.reCLM (fderiv ℝ (⇑u) x v) = fderiv ℝ (Complex.reCLM ∘ u) x v
  rw [fderiv_comp x Complex.reCLM.differentiableAt (u.differentiable x), ContinuousLinearMap.fderiv]
  rfl

private theorem realPart_laplacian (u : ComplexTest) :
    realPart (Δ u) = Δ (realPart u) := by
  simp only [laplacian_eq_sum (EuclideanSpace.basisFun Axis ℝ), map_sum, realPart_lineDeriv]

private theorem laplacian_grad2 (u : Test) (x : Space3) : Δ u x = grad2 u x := by
  rw [laplacian_eq_sum (EuclideanSpace.basisFun Axis ℝ), _root_.sum_apply, grad2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.basisFun_apply]
  change lineDerivOp (axis i) (lineDerivOp (axis i) u) x = partialD (partialD u i) i x
  rw [lineDerivOp_apply_eq_fderiv]
  have h : (⇑(lineDerivOp (axis i) u) : Space3 → ℝ) = partialD u i := by
    funext y
    rw [lineDerivOp_apply_eq_fderiv, partialD]
  rw [h]
  rfl

/-- A real Schwartz function is a flat Laplacian up to a dilated remainder whose
Schwartz profile converges at zero frequency scale. -/
theorem schwartz_lowFrequency_decomposition (f : Test) :
    ∃ H : ℝ → Test, ContinuousAt H 0 ∧
      ∀ s : ℝ, 0 < s → ∃ u : Test, ∀ x : Space3, f x = grad2 u x + s ^ 3 * H s (s • x) := by
  let F : ComplexTest := SchwartzMap.postcompCLM Complex.ofRealCLM f
  let H : ℝ → Test := fun s => realPart (𝓕⁻ (lowSpectrum (𝓕 F) s))
  have hH : ContinuousAt H 0 :=
    realPart.continuous.continuousAt.comp
      (continuous_fourierInv.continuousAt.comp (continuousAt_lowSpectrum (𝓕 F)))
  refine ⟨H, hH, fun s hs => ⟨realPart (highPotential F s), fun x => ?_⟩⟩
  have he := congrArg (fun u : ComplexTest => realPart u x) (complex_decomposition F hs)
  rw [map_add, _root_.add_apply, realPart_laplacian, laplacian_grad2] at he
  have hF : realPart F x = f x := by simp [realPart, F]
  rw [hF] at he
  have hlow : realPart (𝓕⁻ (lowResidual F s)) x = s ^ 3 * H s (s • x) := by
    change (𝓕⁻ (lowResidual F s) x).re = s ^ 3 * (𝓕⁻ (lowSpectrum (𝓕 F) s) (s • x)).re
    rw [lowResidual_inv_scale F hs x, ← Complex.reCLM_apply, map_smul, smul_eq_mul,
      Complex.reCLM_apply]
  rw [hlow] at he
  exact he.symm

end QG.Geometry
