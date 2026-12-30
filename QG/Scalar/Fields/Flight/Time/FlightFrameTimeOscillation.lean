import QG.Scalar.Fields.Flight.Time.FlightFrameTimeIntegrate

/-! The cutoff phase estimate with the phase scale factored out. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Fields

set_option autoImplicit false

theorem flight_frame_time_oscillation {b l D M : ℝ} (hb : 0 < b)
    (hl : 0 ≤ l) (hD : 0 ≤ D) {u v a f : ℝ → ℂ} {H : ℝ → ℝ}
    (hu : ∀ s ∈ Icc 0 b, ∃ e : ℂ, ‖e‖ ≤ M ∧
      HasDerivAt u (Complex.I * ((D * H s : ℝ) : ℂ) * u s + (l:ℂ) * v s + e) s)
    (hH : ContinuousOn H (Icc 0 b)) (hv : ContinuousOn v (Icc 0 b))
    (ha : ∀ s ∈ Icc 0 b, DifferentiableAt ℝ a s)
    (ha' : ContinuousOn (deriv a) (Icc 0 b))
    (h0 : a 0 = 0) (hb' : a b = 0) {B : ℝ} (hB : ∀ s ∈ Icc 0 b, ‖a s‖ ≤ B)
    (he : ∀ s ∈ Icc 0 b, a s * (Complex.I * (H s : ℂ)) = f s) :
    D * ‖∫ s in (0:ℝ)..b, f s * u s‖ ≤ B*M*b +
      ‖∫ s in (0:ℝ)..b, deriv a s * u s‖ + l * ‖∫ s in (0:ℝ)..b, a s * v s‖ := by
  have huCont : ContinuousOn u (Icc 0 b) := by
    intro s hs
    obtain ⟨_, _, hd⟩ := hu s hs
    exact hd.continuousAt.continuousWithinAt
  have haCont : ContinuousOn a (Icc 0 b) :=
    fun s hs => (ha s hs).continuousAt.continuousWithinAt
  have hHComplex : ContinuousOn (fun s => (H s : ℂ)) (Icc 0 b) :=
    Complex.continuous_ofReal.comp_continuousOn hH
  have hfCont : ContinuousOn f (Icc 0 b) :=
    (haCont.mul (continuousOn_const.mul hHComplex)).congr (fun s hs => (he s hs).symm)
  have hMain : IntervalIntegrable (fun s => (D : ℂ) * (f s * u s)) volume 0 b :=
    (continuousOn_const.mul (hfCont.mul huCont)).intervalIntegrable_of_Icc hb.le
  have hCorrection : IntervalIntegrable (fun s => deriv a s * u s) volume 0 b :=
    (ha'.mul huCont).intervalIntegrable_of_Icc hb.le
  have hForcing : IntervalIntegrable (fun s => (l : ℂ) * (a s * v s)) volume 0 b :=
    (continuousOn_const.mul (haCont.mul hv)).intervalIntegrable_of_Icc hb.le
  let main := (D : ℂ) * (∫ s in (0 : ℝ)..b, f s * u s)
  let correction := ∫ s in (0 : ℝ)..b, deriv a s * u s
  let forcing := (l : ℂ) * (∫ s in (0 : ℝ)..b, a s * v s)
  have hSplit :
      (∫ s in (0 : ℝ)..b, (a s * (Complex.I * ((D * H s : ℝ) : ℂ)) + deriv a s) * u s +
        a s * ((l : ℂ) * v s)) = main + correction + forcing := by
    calc
      _ = ∫ s in (0 : ℝ)..b, (D : ℂ) * (f s * u s) + deriv a s * u s +
          (l : ℂ) * (a s * v s) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hb.le] at hs
        simp only [← he s hs, Complex.ofReal_mul]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (hMain.add hCorrection) hForcing,
          intervalIntegral.integral_add hMain hCorrection,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hBound : ‖main + correction + forcing‖ ≤ B * M * b := by
    rw [← hSplit]
    exact flight_frame_time_integrate hb hu (continuousOn_const.mul hH)
      (continuousOn_const.mul hv) ha ha' h0 hb' hB
  have hResult : ‖main‖ ≤ B * M * b + ‖correction‖ + ‖forcing‖ := calc
    ‖main‖ = ‖(main + correction + forcing) - (correction + forcing)‖ := by
      rw [add_assoc, add_sub_cancel_right]
    _ ≤ ‖main + correction + forcing‖ + ‖correction + forcing‖ := norm_sub_le _ _
    _ ≤ B * M * b + ‖correction‖ + ‖forcing‖ := by
      simpa only [add_assoc] using add_le_add hBound (norm_add_le correction forcing)
  simpa only [main, forcing, norm_mul, Complex.norm_real, Real.norm_of_nonneg hD,
    Real.norm_of_nonneg hl] using hResult

end QG.Scalar.Fields
