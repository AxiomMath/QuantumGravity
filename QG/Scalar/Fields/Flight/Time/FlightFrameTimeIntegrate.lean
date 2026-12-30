import QG.ScalarModel.Oscillators
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The cutoff phase identity with a uniformly bounded derivative error. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Fields

set_option autoImplicit false

theorem flight_frame_time_integrate {l M : ℝ} (hl : 0 < l)
    {u a v : ℝ → ℂ} {D : ℝ → ℝ}
    (hu : ∀ s ∈ Icc 0 l, ∃ e : ℂ, ‖e‖ ≤ M ∧
      HasDerivAt u (Complex.I * (D s : ℂ) * u s + v s + e) s)
    (hD : ContinuousOn D (Icc 0 l)) (hv : ContinuousOn v (Icc 0 l))
    (ha : ∀ s ∈ Icc 0 l, DifferentiableAt ℝ a s)
    (ha' : ContinuousOn (deriv a) (Icc 0 l))
    (h0 : a 0 = 0) (hl' : a l = 0)
    {B : ℝ} (hB : ∀ s ∈ Icc 0 l, ‖a s‖ ≤ B) :
    ‖∫ s in (0:ℝ)..l, (a s * (Complex.I * (D s : ℂ)) + deriv a s) * u s +
      a s * v s‖ ≤ B * M * l := by
  let f (s : ℝ) : ℂ :=
    (a s * (Complex.I * (D s : ℂ)) + deriv a s) * u s + a s * v s
  let err (s : ℝ) : ℂ := deriv u s - (Complex.I * (D s : ℂ) * u s + v s)
  let R (s : ℝ) : ℂ := a s * u s - (∫ r in (0 : ℝ)..s, f r)
  have huDiff (s : ℝ) (hs : s ∈ Icc 0 l) : DifferentiableAt ℝ u s := by
    obtain ⟨_, _, h⟩ := hu s hs
    exact h.differentiableAt
  have hErr (s : ℝ) (hs : s ∈ Icc 0 l) : ‖err s‖ ≤ M := by
    obtain ⟨e, he, h⟩ := hu s hs
    simpa only [err, h.deriv, add_sub_cancel_left] using he
  have haCont : ContinuousOn a (Icc 0 l) :=
    fun s hs => (ha s hs).continuousAt.continuousWithinAt
  have huCont : ContinuousOn u (Icc 0 l) :=
    fun s hs => (huDiff s hs).continuousAt.continuousWithinAt
  have hDCont : ContinuousOn (fun s => (D s : ℂ)) (Icc 0 l) :=
    Complex.continuous_ofReal.comp_continuousOn hD
  have hf : ContinuousOn f (Icc 0 l) :=
    (((haCont.mul (continuousOn_const.mul hDCont)).add ha').mul huCont).add (haCont.mul hv)
  have hR (s : ℝ) (hs : s ∈ Icc 0 l) : HasDerivWithinAt R (a s * err s) (Icc 0 l) s := by
    let _ : Fact (s ∈ Icc 0 l) := ⟨hs⟩
    have hInt : HasDerivWithinAt (fun t => ∫ r in (0 : ℝ)..t, f r) (f s) (Icc 0 l) s :=
      intervalIntegral.integral_hasDerivWithinAt_right
        ((hf.mono (uIcc_subset_Icc (left_mem_Icc.mpr hl.le) hs)).intervalIntegrable)
        (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (hf s hs)
    have hProd := (ha s hs).hasDerivAt.fun_mul (huDiff s hs).hasDerivAt
    convert hProd.hasDerivWithinAt.sub hInt using 1
    dsimp only [f, err]
    ring
  have hBound (s : ℝ) (hs : s ∈ Icc 0 l) : ‖a s * err s‖ ≤ B * M := by
    rw [norm_mul]
    exact mul_le_mul (hB s hs) (hErr s hs) (norm_nonneg _) ((norm_nonneg _).trans (hB s hs))
  have hEnd := norm_image_sub_le_of_norm_deriv_le_segment' hR
    (fun s hs => hBound s (Ico_subset_Icc_self hs)) l (right_mem_Icc.mpr hl.le)
  simpa only [R, h0, hl', zero_mul, intervalIntegral.integral_same, sub_zero, zero_sub, norm_neg]
    using hEnd

end QG.Scalar.Fields
