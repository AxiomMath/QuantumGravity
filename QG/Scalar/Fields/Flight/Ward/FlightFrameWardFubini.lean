import QG.Scalar.Measurements.Area.Focusing.AngularGreen

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace QG.Scalar.Fields
open ScalarModel ScalarModel.Null

set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem flight_frame_ward_fubini {T : ℝ} (hT : 0 < T)
    {v u : ℝ × Angle → ℝ}
    (hv : ContinuousOn v (Icc 0 T ×ˢ univ))
    (hu : ContinuousOn u (Icc 0 T ×ˢ univ))
    {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 T))
    {Y : Angle → ℝ} (hY : Continuous Y) {d : ℕ}
    (hY₂ : (∫ n : Angle, (Y n)^2 ∂solid) ≤ 9*(1+(d:ℝ))^4)
    {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ n : Angle, ‖∫ t in (0:ℝ)..T, g t *
      ((v (t,n) : ℂ) + Complex.I * (u (t,n) : ℂ))‖ ≤ M) :
    ‖∫ t in (0:ℝ)..T, g t *
      (((∫ n : Angle, v (t,n) * Y n ∂solid) : ℝ) +
        Complex.I * ((∫ n : Angle, u (t,n) * Y n ∂solid) : ℝ))‖ ≤
      (solid.real univ + 9) * (1+(d:ℝ))^4 * M := by
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
  let F (t : ℝ) (n : Angle) : ℂ := g t * ((v (t,n) : ℂ) + Complex.I * (u (t,n) : ℂ))
  let P (t : ℝ) (n : Angle) : ℂ := F t n * (Y n : ℂ)
  have hF : ContinuousOn (fun p : ℝ × Angle => F p.1 p.2) (Icc 0 T ×ˢ univ) :=
    (hg.comp continuous_fst.continuousOn (fun _ hp => hp.1)).mul
      ((Complex.continuous_ofReal.comp_continuousOn hv).add
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hu)))
  have hP : ContinuousOn (Function.uncurry P) (Icc 0 T ×ˢ univ) :=
    hF.mul ((Complex.continuous_ofReal.comp hY).comp continuous_snd).continuousOn
  have hProd : Integrable (Function.uncurry P) ((volume.restrict (uIoc (0:ℝ) T)).prod solid) := by
    rw [uIoc_of_le hT.le, ← Measure.restrict_univ (μ := solid), Measure.prod_restrict]
    exact (hP.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
      (prod_mono Ioc_subset_Icc_self Subset.rfl)
  have hSliceInt (U : ℝ × Angle → ℝ) (hU : ContinuousOn U (Icc 0 T ×ˢ univ)) (t : ℝ)
      (ht : t ∈ Icc 0 T) : Integrable (fun n => ((U (t,n) * Y n : ℝ) : ℂ)) solid := by
    have hU' : Continuous (fun n => U (t,n)) :=
      continuousOn_univ.mp (hU.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun n _ => ⟨ht, mem_univ n⟩))
    exact (Complex.continuous_ofReal.comp (hU'.mul hY)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hSlice (t : ℝ) (ht : t ∈ Icc 0 T) :
      g t * (((∫ n : Angle, v (t,n) * Y n ∂solid) : ℝ) +
        Complex.I * ((∫ n : Angle, u (t,n) * Y n ∂solid) : ℝ)) =
      ∫ n : Angle, P t n ∂solid := by
    have hExpand (n : Angle) :
        P t n = g t * (((v (t,n) * Y n : ℝ) : ℂ) +
          Complex.I * ((u (t,n) * Y n : ℝ) : ℂ)) := by
      simp only [P, F, Complex.ofReal_mul]
      ring
    simp_rw [hExpand]
    rw [integral_const_mul, integral_add (hSliceInt v hv t ht)
      ((hSliceInt u hu t ht).const_mul Complex.I), integral_const_mul,
      integral_complex_ofReal, integral_complex_ofReal]
  let J (n : Angle) : ℂ := (∫ t in (0:ℝ)..T, F t n) * (Y n : ℂ)
  have hSquare : Integrable (fun n : Angle => (Y n)^2) solid :=
    (hY.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let A : ℝ := 1 + (d : ℝ)
  have hA : 1 ≤ A := le_add_of_nonneg_right (Nat.cast_nonneg d)
  have hMeasure : solid.real univ + 9*A^4 ≤ (solid.real univ + 9)*A^4 := by
    calc
      _ ≤ solid.real univ * A^4 + 9*A^4 := add_le_add
        (le_mul_of_one_le_right measureReal_nonneg (one_le_pow₀ hA)) le_rfl
      _ = _ := by ring
  calc
    _ = ‖∫ t in (0:ℝ)..T, ∫ n : Angle, P t n ∂solid‖ := by
      congr 1
      apply intervalIntegral.integral_congr
      intro t ht
      exact hSlice t (by simpa only [uIcc_of_le hT.le] using ht)
    _ = ‖∫ n : Angle, (∫ t in (0:ℝ)..T, P t n) ∂solid‖ := by
      rw [intervalIntegral_integral_swap hProd]
    _ = ‖∫ n : Angle, J n ∂solid‖ := by
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun n => by
        dsimp only [P, J]
        rw [intervalIntegral.integral_mul_const]
    _ ≤ ∫ n : Angle, M * (1+(Y n)^2) ∂solid := by
      refine norm_integral_le_of_norm_le (((integrable_const (1:ℝ)).add hSquare).const_mul M) ?_
      refine ae_of_all _ fun n => ?_
      dsimp only [J]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hYBound : |Y n| ≤ 1 + (Y n)^2 := by
        nlinarith only [sq_nonneg (|Y n| - 1), sq_abs (Y n), abs_nonneg (Y n)]
      exact (mul_le_mul_of_nonneg_right (h n) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hYBound hM)
    _ = M * (solid.real univ + ∫ n : Angle, (Y n)^2 ∂solid) := by
      rw [integral_const_mul, integral_add (integrable_const _) hSquare, integral_const,
        smul_eq_mul, mul_one]
    _ ≤ M * ((solid.real univ + 9)*A^4) :=
      mul_le_mul_of_nonneg_left ((add_le_add (le_refl (solid.real univ)) hY₂).trans hMeasure) hM
    _ = _ := by change _ = (solid.real univ + 9)*A^4*M; ring

end QG.Scalar.Fields
