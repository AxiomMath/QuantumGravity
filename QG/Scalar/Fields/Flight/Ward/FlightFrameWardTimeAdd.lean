import QG.Scalar.Measurements.Stations.Waves.StationWaveWindow

noncomputable section
open MeasureTheory Set
open scoped Interval ContDiff
namespace QG.Scalar.Fields
open ScalarModel ScalarModel.Null QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem flight_frame_ward_time_add {T h : ℝ} (hT : 0 < T)
    {ψ : QuotientPoint → ℝ} (cut : StationWaveWindow 0 T h ψ)
    {F G U V : QuotientPoint → ℝ} (r : ℝ) (k : ℤ)
    (hf : ContinuousOn (fun t => F (t,r)) (Icc 0 T))
    (hg : ContinuousOn (fun t => G (t,r)) (Icc 0 T))
    (hu : ContinuousOn (fun t => U (t,r)) (Icc 0 T))
    (hv : ContinuousOn (fun t => V (t,r)) (Icc 0 T))
    {a b : ℕ} {A B X q : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hX : 0 ≤ X) (hq : 1 ≤ q) :
    let I := fun (Z Y : QuotientPoint → ℝ) =>
      ∫ t in (0:ℝ)..T, (ψ (t,r) : ℂ) * (fourier k (t : AddCircle T) : ℂ) *
        ((Z (t,r) : ℂ) + Complex.I * (Y (t,r) : ℂ))
    ‖I F G‖ ≤ q^a * (A * X) → ‖I U V‖ ≤ q^b * (B * X) →
    ‖I (fun p => F p + U p) (fun p => G p + V p)‖ ≤ q^(max a b) * ((A+B)*X) := by
  intro I hFG hUV
  let S (Z Y : QuotientPoint → ℝ) (t : ℝ) : ℂ :=
    (ψ (t,r) : ℂ) * (fourier k (t : AddCircle T) : ℂ) *
      ((Z (t,r) : ℂ) + Complex.I * (Y (t,r) : ℂ))
  have hCut : Continuous (fun t : ℝ => (ψ (t,r) : ℂ)) :=
    Complex.continuous_ofReal.comp (cut.smooth.continuous.comp
      (continuous_id.prodMk continuous_const))
  have hFourier : Continuous (fun t : ℝ => (fourier k (t : AddCircle T) : ℂ)) :=
    (map_continuous (fourier k)).comp (AddCircle.continuous_mk' T)
  have hIntegrable {Z Y : QuotientPoint → ℝ}
      (hZ : ContinuousOn (fun t => Z (t,r)) (Icc 0 T))
      (hY : ContinuousOn (fun t => Y (t,r)) (Icc 0 T)) :
      IntervalIntegrable (S Z Y) volume 0 T := by
    have hCont : ContinuousOn (S Z Y) (Icc 0 T) :=
      (hCut.mul hFourier).continuousOn.mul
        ((Complex.continuous_ofReal.comp_continuousOn hZ).add
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hY)))
    exact hCont.intervalIntegrable_of_Icc hT.le
  have hAdd : I (fun p => F p + U p) (fun p => G p + V p) = I F G + I U V := by
    change (∫ t in (0:ℝ)..T, S (fun p => F p + U p) (fun p => G p + V p) t) =
      (∫ t in (0:ℝ)..T, S F G t) + (∫ t in (0:ℝ)..T, S U V t)
    rw [← intervalIntegral.integral_add (hIntegrable hf hg) (hIntegrable hu hv)]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [S, Complex.ofReal_add]
    ring
  rw [hAdd]
  calc
    ‖I F G + I U V‖ ≤ ‖I F G‖ + ‖I U V‖ := norm_add_le _ _
    _ ≤ q^a * (A * X) + q^b * (B * X) := add_le_add hFG hUV
    _ ≤ q^(max a b) * (A * X) + q^(max a b) * (B * X) :=
      add_le_add
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (le_max_left a b)) (mul_nonneg hA hX))
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (le_max_right a b)) (mul_nonneg hB hX))
    _ = _ := by ring

end QG.Scalar.Fields
