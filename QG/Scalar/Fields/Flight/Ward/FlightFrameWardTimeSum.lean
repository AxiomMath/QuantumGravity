import QG.Scalar.Fields.Flight.Ward.FlightFrameWardHarmonic
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardFubini
import QG.Scalar.Measurements.Stations.Waves.StationWaveWindow

noncomputable section
open MeasureTheory Set
open scoped Interval ContDiff
namespace QG.Scalar.Fields
open ScalarModel ScalarModel.Null QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem flight_frame_ward_time_sum {T h : ℝ} (hT : 0 < T)
    {ψ : QuotientPoint → ℝ} (cut : StationWaveWindow 0 T h ψ)
    {v u A : ℝ × Angle → ℝ}
    (hv : ContinuousOn v (Icc 0 T ×ˢ univ))
    (hu : ContinuousOn u (Icc 0 T ×ˢ univ))
    (hA : ContinuousOn A (Icc 0 T ×ˢ univ))
    (j : ModeIndex) (d : Option (Axis × Option Axis))
    (r : ℝ) (k : ℤ) {a C : ℝ} {m : ℕ}
    (ha : |a| ≤ C * (1+(j.degree:ℝ))^m) (hC : 0 ≤ C)
    {M : ℝ} (hM : 0 ≤ M)
    (hTest : ∀ n : Angle, ‖∫ t in (0:ℝ)..T,
      (ψ (t,r) : ℂ) * (A (t,n) : ℂ) * (fourier k (t : AddCircle T) : ℂ) *
      ((v (t,n) : ℂ) + Complex.I * (u (t,n) : ℂ))‖ ≤ (1+|(k:ℝ)|) * M) :
    let F := fun (w : ℝ × Angle → ℝ) (t : ℝ) =>
      a * ∫ n : Angle, A (t,n) * w (t,n) * flightFrameWardHarmonic j d n.val ∂solid
    ‖∫ t in (0:ℝ)..T, (ψ (t,r) : ℂ) * (fourier k (t : AddCircle T) : ℂ) *
        ((F v t : ℂ) + Complex.I * (F u t : ℂ))‖ ≤
      (1+1+(j.degree:ℝ)+|(k:ℝ)|)^(m+5) * ((C * (solid.real univ + 9)) * M) := by
  intro F
  let Y (n : Angle) := flightFrameWardHarmonic j d n.val
  let g (t : ℝ) := (ψ (t,r) : ℂ) * (fourier k (t : AddCircle T) : ℂ)
  let P (w : ℝ × Angle → ℝ) (t : ℝ) := ∫ n : Angle, A (t,n) * w (t,n) * Y n ∂solid
  let L : ℝ := 1 + (j.degree:ℝ)
  let K : ℝ := 1 + |(k:ℝ)|
  let B : ℝ := 1+1+(j.degree:ℝ)+|(k:ℝ)|
  let S : ℝ := solid.real univ + 9
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hS : 0 ≤ S := add_nonneg measureReal_nonneg (by norm_num)
  have hLB : L ≤ B := by dsimp only [L,B]; linarith only [abs_nonneg (k:ℝ)]
  have hKB : K ≤ B := by dsimp only [K,B]; linarith only [Nat.cast_nonneg (α := ℝ) j.degree]
  have hg : ContinuousOn g (Icc 0 T) :=
    ((Complex.continuous_ofReal.comp (cut.smooth.continuous.comp
      (continuous_id.prodMk continuous_const))).mul
      ((map_continuous (fourier k)).comp (AddCircle.continuous_mk' T))).continuousOn
  obtain ⟨hY,hY₂,_⟩ := flight_frame_ward_harmonic j d
  have hInput (n : Angle) :
      ‖∫ t in (0:ℝ)..T, g t *
        (((A (t,n) * v (t,n) : ℝ) : ℂ) + Complex.I * ((A (t,n) * u (t,n) : ℝ) : ℂ))‖ ≤ K*M := by
    refine le_trans (le_of_eq ?_) (hTest n)
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    simp only [g, Complex.ofReal_mul]
    ring
  have hFubini :
      ‖∫ t in (0:ℝ)..T, g t * ((P v t : ℂ) + Complex.I * (P u t : ℂ))‖ ≤
        S * L^4 * (K*M) :=
    flight_frame_ward_fubini hT (hA.mul hv) (hA.mul hu) hg
      (hY.continuous.comp continuous_subtype_val) hY₂ (mul_nonneg hK hM) hInput
  have hFactor (t : ℝ) :
      g t * ((F v t : ℂ) + Complex.I * (F u t : ℂ)) =
        (a:ℂ) * (g t * ((P v t : ℂ) + Complex.I * (P u t : ℂ))) := by
    simp only [F, P, Y, Complex.ofReal_mul]
    ring
  change ‖∫ t in (0:ℝ)..T, g t * ((F v t : ℂ) + Complex.I * (F u t : ℂ))‖ ≤
    B^(m+5) * ((C*S)*M)
  simp_rw [hFactor, intervalIntegral.integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ |a| * (S * L^4 * (K*M)) := mul_le_mul_of_nonneg_left hFubini (abs_nonneg _)
    _ ≤ (C*L^m) * (S * L^4 * (K*M)) :=
      mul_le_mul_of_nonneg_right ha (mul_nonneg (mul_nonneg hS (pow_nonneg hL _)) (mul_nonneg hK hM))
    _ = (L^(m+4)*K) * ((C*S)*M) := by rw [pow_add]; ring
    _ ≤ B^(m+5) * ((C*S)*M) := by
      have hPow := mul_le_mul (pow_le_pow_left₀ hL hLB (m+4)) hKB hK
        (pow_nonneg (hL.trans hLB) (m+4))
      rw [← pow_succ B (m+4)] at hPow
      exact mul_le_mul_of_nonneg_right hPow (mul_nonneg (mul_nonneg hC hS) hM)

end QG.Scalar.Fields
