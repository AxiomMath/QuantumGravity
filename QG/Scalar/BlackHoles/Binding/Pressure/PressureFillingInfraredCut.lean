import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalShellAmplitude

/-! A scalar infrared estimate for spatially cut off, Fourier-gapped tests. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped SchwartzMap
open QG.ScalarModel (Space3 Test)
open QG.Boson.Labels

namespace QG.Scalar.Binding.PressureFillingInfraredCut

private theorem ball_volume_real {R : ℝ} (hR : 0 ≤ R) :
    volume.real (ball (0 : Space3) R) = (4 * Real.pi / 3) * R ^ 3 := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_pow, ENNReal.toReal_ofReal hR]
  ring

private theorem inverseNorm_integrableOn {R : ℝ} :
    IntegrableOn (fun k : Space3 => ‖k‖⁻¹) (ball 0 R) := by
  exact integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1) (by simp [Space3])
    (by norm_num [Space3]) (Eventually.of_forall fun k => by simp [Real.rpow_neg_one])
    (by fun_prop)

private theorem inverseNorm_integral {R : ℝ} (hR : 0 ≤ R) :
    (∫ k : Space3 in ball 0 R, ‖k‖⁻¹) = 2 * Real.pi * R ^ 2 := by
  let f : ℝ → ℝ := (Iio R).indicator Inv.inv
  have hball : (fun k : Space3 => f ‖k‖) =
      (ball (0 : Space3) R).indicator (fun k => ‖k‖⁻¹) := by
    funext k
    by_cases hk : ‖k‖ < R <;> simp [f, mem_ball, dist_zero_right, hk]
  have hdim : Module.finrank ℝ Space3 = 3 := by simp [Space3]
  have hrad (r : ℝ) : r ^ (Module.finrank ℝ Space3 - 1) • f r =
      (Iio R).indicator id r := by
    by_cases hr : r < R
    · by_cases hz : r = 0
      · subst r
        norm_num [f, hdim, indicator_of_mem (mem_Iio.mpr hr)]
      · simp only [f, hdim, Nat.reduceSubDiff, indicator_of_mem (mem_Iio.mpr hr),
          smul_eq_mul, id_eq]
        rw [pow_two, mul_assoc, mul_inv_cancel₀ hz, mul_one]
    · simp [f, show r ∉ Iio R from hr]
  have hvolume : (Module.finrank ℝ Space3 : ℝ) * volume.real (ball (0 : Space3) 1) =
      4 * Real.pi := by
    rw [hdim, ball_volume_real zero_le_one]
    push_cast
    ring
  have hinter : Ioi (0 : ℝ) ∩ Iio R = Ioo 0 R := rfl
  rw [← integral_indicator measurableSet_ball, ← hball, integral_fun_norm_addHaar volume]
  simp_rw [hrad]
  rw [setIntegral_indicator measurableSet_Iio, hinter, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
    hvolume, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR]
  change 4 * Real.pi * (∫ r in (0 : ℝ)..R, r) = _
  rw [integral_id]
  ring

private theorem schwartz_sq_integrable {𝕜 : Type*} [RCLike 𝕜] (f : 𝓢(Space3, 𝕜)) :
    Integrable (fun x => ‖f x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).mp (f.memLp 2)

private theorem spatialCut_fourier_sq_le (p χ : Test) {L : ℝ}
    (hχ : ∀ x, ‖χ x‖ ≤ 1) (hsupp : Function.support (⇑χ) ⊆ ball (0 : Space3) L)
    (k : Space3) :
    ‖transformSchwartz (SchwartzMap.smulLeftCLM ℝ (⇑χ) p) k‖ ^ 2 ≤
      ((2 * Real.pi) ^ (-3 / 2 : ℝ)) ^ 2 * volume.real (ball (0 : Space3) L) *
        (∫ x, ‖p x‖ ^ 2) := by
  let q := SchwartzMap.smulLeftCLM ℝ (⇑χ) p
  let s := ball (0 : Space3) L
  let μ := (volume : Measure Space3).restrict s
  let : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hpoint (x : Space3) : ‖q x‖ ≤ ‖p x‖ := by
    rw [SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ x)
  have hcut : (∫ x, ‖q x‖) ≤ ∫ x in s, ‖p x‖ := by
    calc
      _ = ∫ x in s, ‖q x‖ := by
        rw [← integral_indicator measurableSet_ball]
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          by_cases hx : x ∈ s
          · rw [indicator_of_mem hx]
          · have hxχ : χ x = 0 := by
              by_contra h
              exact hx (hsupp h)
            rw [indicator_of_notMem hx]
            change ‖(SchwartzMap.smulLeftCLM ℝ (⇑χ) p) x‖ = 0
            rw [SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth,
              hxχ, zero_smul, norm_zero]
      _ ≤ ∫ x in s, ‖p x‖ := integral_mono q.integrable.norm.integrableOn
        p.integrable.norm.integrableOn hpoint
  have hLp : MemLp (⇑p) 2 μ := (p.memLp 2).restrict s
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := fun _ => 1) (g := fun x => ‖p x‖)
    (.of_forall fun _ => zero_le_one) (.of_forall fun _ => norm_nonneg _)
    (by simpa using (memLp_const (1 : ℝ) : MemLp _ 2 μ)) (by simpa using hLp.norm)
  simp only [one_mul, Real.rpow_two, one_pow, integral_const, smul_eq_mul, mul_one,
    ← Real.sqrt_eq_rpow] at hCS
  rw [show μ.real univ = volume.real s from measureReal_restrict_apply_univ s] at hCS
  have hglobal : (∫ x in s, ‖p x‖ ^ 2) ≤ ∫ x, ‖p x‖ ^ 2 :=
    setIntegral_le_integral (schwartz_sq_integrable p) (ae_of_all _ fun _ => sq_nonneg _)
  have hnorm : ‖transformSchwartz q k‖ ≤ (2 * Real.pi) ^ (-3 / 2 : ℝ) *
      (Real.sqrt (volume.real s) * Real.sqrt (∫ x, ‖p x‖ ^ 2)) := by
    refine (QG.Scalar.Evaporation.TerminalShellAmplitude.transformSchwartz_norm_le_l1 q k).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact hcut.trans (hCS.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hglobal)
      (Real.sqrt_nonneg _)))
  calc
    ‖transformSchwartz q k‖ ^ 2 ≤ _ := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = _ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt measureReal_nonneg,
        Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
      ring

private theorem fourierFactor_sq :
    ((2 * Real.pi) ^ (-3 / 2 : ℝ)) ^ 2 = ((2 * Real.pi) ^ (3 : ℕ))⁻¹ := by
  have hpos : 0 ≤ 2 * Real.pi := by positivity
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos]
  rw [show (-3 / 2 : ℝ) * (2 : ℕ) = -(3 : ℝ) by norm_num,
    Real.rpow_neg hpos, Real.rpow_ofNat]

/-- For a scalar test with a Fourier hole of radius `ε`, a spatial cutoff
bounded by one and supported in the radius-`L` ball introduces at most
`ε² * L³ / (3π)` times the spatial squared norm in the low momentum weight.
Outside the hole the weight is bounded by `ε⁻¹`. All integrals use Lebesgue
measure in the physical Fourier normalization. -/
theorem momentum_cutoff_bound (p χ : Test) {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    (hhole : ∀ k : Space3, ‖k‖ < ε → transformSchwartz p k = 0)
    (hχ : ∀ x, ‖χ x‖ ≤ 1) (hsupp : Function.support (⇑χ) ⊆ ball (0 : Space3) L) :
    let F := transformSchwartz (p - SchwartzMap.smulLeftCLM ℝ (⇑χ) p)
    Integrable (fun k => ‖k‖⁻¹ * ‖F k‖ ^ 2) ∧
      (∫ k, ‖k‖⁻¹ * ‖F k‖ ^ 2) ≤
        (1 / (3 * Real.pi)) * ε ^ 2 * L ^ 3 * (∫ x, ‖p x‖ ^ 2) +
          ε⁻¹ * (∫ k, ‖F k‖ ^ 2) := by
  let q := SchwartzMap.smulLeftCLM ℝ (⇑χ) p
  let F := transformSchwartz (p - q)
  let B := ball (0 : Space3) ε
  let w : Space3 → ℝ := fun k => ‖k‖⁻¹ * ‖F k‖ ^ 2
  let A := ((2 * Real.pi) ^ (-3 / 2 : ℝ)) ^ 2 * volume.real (ball (0 : Space3) L) *
    (∫ x, ‖p x‖ ^ 2)
  change Integrable w ∧ _
  have hB : MeasurableSet B := measurableSet_ball
  have hw : Measurable w := by
    dsimp [w]
    exact (continuous_norm.measurable.inv).mul (F.continuous.norm.measurable.pow_const _)
  have hwn (k : Space3) : 0 ≤ w k := mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (sq_nonneg _)
  have hlow (k : Space3) (hk : k ∈ B) : w k ≤ ‖k‖⁻¹ * A := by
    have hFk : F k = -transformSchwartz q k := by
      have hk' : ‖k‖ < ε := by simpa [B, mem_ball, dist_zero_right] using hk
      simp [F, map_sub, hhole k hk']
    dsimp [w]
    rw [hFk, norm_neg]
    exact mul_le_mul_of_nonneg_left (spatialCut_fourier_sq_le p χ hχ hsupp k)
      (inv_nonneg.mpr (norm_nonneg k))
  have hhigh (k : Space3) (hk : k ∈ Bᶜ) : w k ≤ ε⁻¹ * ‖F k‖ ^ 2 := by
    have hk' : ε ≤ ‖k‖ := by simpa [B, mem_ball, dist_zero_right] using hk
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hε hk') (sq_nonneg _)
  have hA : IntegrableOn (fun k : Space3 => ‖k‖⁻¹ * A) B :=
    inverseNorm_integrableOn.mul_const A
  have hF : Integrable (fun k => ε⁻¹ * ‖F k‖ ^ 2) :=
    (schwartz_sq_integrable F).const_mul _
  have hI₁ : IntegrableOn w B := hA.mono' hw.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem hB] with k hk
        simpa only [Real.norm_of_nonneg (hwn k)] using hlow k hk)
  have hI₂ : IntegrableOn w Bᶜ := hF.integrableOn.mono' hw.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem hB.compl] with k hk
        simpa only [Real.norm_of_nonneg (hwn k)] using hhigh k hk)
  have hI : Integrable w := by
    simpa using (integrableOn_union.mpr ⟨hI₁, hI₂⟩ : IntegrableOn w (B ∪ Bᶜ))
  refine ⟨hI, ?_⟩
  change (∫ k, w k) ≤ _
  rw [← integral_add_compl hB hI]
  apply add_le_add
  · calc
      (∫ k in B, w k) ≤ ∫ k in B, ‖k‖⁻¹ * A :=
        setIntegral_mono_on hI₁ hA hB hlow
      _ = (1 / (3 * Real.pi)) * ε ^ 2 * L ^ 3 * (∫ x, ‖p x‖ ^ 2) := by
        rw [integral_mul_const, inverseNorm_integral hε.le]
        dsimp [A]
        rw [ball_volume_real hL, fourierFactor_sq]
        field_simp [Real.pi_ne_zero]
        ring
  · calc
      (∫ k in Bᶜ, w k) ≤ ∫ k in Bᶜ, ε⁻¹ * ‖F k‖ ^ 2 :=
        setIntegral_mono_on hI₂ hF.integrableOn hB.compl hhigh
      _ ≤ ∫ k, ε⁻¹ * ‖F k‖ ^ 2 :=
        setIntegral_le_integral hF (ae_of_all _ fun _ => by positivity)
      _ = _ := integral_const_mul _ _

end QG.Scalar.Binding.PressureFillingInfraredCut
