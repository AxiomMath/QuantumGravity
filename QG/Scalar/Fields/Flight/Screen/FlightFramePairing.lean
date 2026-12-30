import QG.Scalar.Fields.Flight.Time.FlightFrameInterpolate

/-! Recover the amplitude accuracy from energy accuracy of the exact
homogeneous orbit. There is no assumption on the infrared part of
the error, or on its time derivative. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem flight_frame_triangle {f g u : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hu : Amplitude u) :
    normAmp (f-u) ≤ normAmp (f-g) + normAmp (g-u) := by
  rw [← ampLp_norm (amplitude_sub hf hu),← ampLp_norm (amplitude_sub hf hg),
    ← ampLp_norm (amplitude_sub hg hu),ampLp_sub hf hu,ampLp_sub hf hg,ampLp_sub hg hu]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- Only the hypothesis comparing energies uses the uncut moving
inverse. Its cutoff error and the inverse graph of the cut packet are
the two estimates used at the infrared end. -/
theorem flight_frame_pairing {c : Constants} (F : EinsteinFlow c) {A B M H : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M) (hH : 0 ≤ H)
    {z f w u : Amp} {T t l : ℝ}
    (forward : F.TangentInterval A z T) (reverse : F.TangentInterval A (F.flow z t) T)
    (ht : 2 * |t| ≤ T) (hl : 1 ≤ l) (hf : AmpCore c f) (hw : AmpCore c w)
    (hf' : Amplitude (toAmp c (toAmp c f))) (hw' : Amplitude (toAmp c (toAmp c w)))
    (hInv : normAmp (toAmp c (toAmp c f)) ≤ B*l) (hCut : normAmp (toAmp c (toAmp c w)) ≤ H)
    (hu : Amplitude u) (hu' : normAmp (w-u) ≤ H*(l⁻¹)^14)
    (hError : normAmp (F.tangent z f t - u) ≤ M*(l⁻¹)^8) :
    normAmp (toAmp c (F.tangent z f t) - toAmp c w) ≤
      Real.sqrt ((A*B+H)*(M+H)) * (Real.sqrt l)⁻¹ := by
  let v := F.tangent z f t
  have hl₀ := zero_lt_one.trans_le hl
  have hi := inv_nonneg.mpr hl₀.le
  have hi₁ := inv_le_one_of_one_le₀ hl
  have ht' : |t| ≤ T := by linarith only [ht,abs_nonneg t]
  have hv := ((forward.physical hf).1 t ht').1
  have hw₀ := (amplitude_norm_of_X (hw.1 2)).1
  have hv₀ := (amplitude_norm_of_X (hv.1 2)).1
  have hRev : normAmp (u-w) = normAmp (w-u) := by
    rw [← ampLp_norm (amplitude_sub hu hw₀),ampLp_sub hu hw₀,
      ← ampLp_norm (amplitude_sub hw₀ hu),ampLp_sub hw₀ hu,norm_sub_rev]
  have hVW : normAmp (v-w) ≤ (M+H)*(l⁻¹)^2 := by
    rw [add_mul]
    refine (flight_frame_triangle hv₀ hu hw₀).trans (add_le_add
      (hError.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hi hi₁ (by decide : 2 ≤ 8)) hM)) ?_)
    rw [hRev]
    exact hu'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hi hi₁ (by decide)) hH)
  have hInv' : A * normAmp (toAmp c (toAmp c f)) + normAmp (toAmp c (toAmp c w)) ≤
      (A*B+H)*l := by
    rw [add_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hInv hA) (hCut.trans (le_mul_of_one_le_right hH hl))
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),inv_pow,Real.sq_sqrt hl₀.le]
  refine (flight_frame_interpolate F forward reverse ht hf hw hf' hw').trans
    ((mul_le_mul hInv' hVW (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_)
  field_simp

end QG.Scalar.Fields
