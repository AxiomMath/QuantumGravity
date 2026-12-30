import QG.Scalar.Fields.Flight.Time.FlightFrameTimeBeam
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeEnvelope

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations QG.Scalar.Geometry
open scoped Matrix SchwartzMap ComplexConjugate InnerProductSpace

open private timeBeam_conj_phase from QG.Scalar.Fields.Flight.Time.FlightFrameTimeBeam

set_option autoImplicit false
set_option maxHeartbeats 800000

local notation "coeff " h:arg p:arg => AddMonoidAlgebra.coeff p h

private theorem timeLaunch_scaled_norm (ξ : Space3) :
    let l := flightFrameTimeWidth ξ
    let p := (l ^ 2)⁻¹ • ξ
    ‖p‖ ≤ 1 ∧ (2 ≤ l → 3 / 4 ≤ ‖p‖) := by
  intro l p
  have hl : 0 < l := zero_lt_one.trans_le (flightFrameTimeWidth.one ξ)
  have hSq : l ^ 2 = Real.sqrt (1 + ‖ξ‖ ^ 2) := by
    change (Real.sqrt (Real.sqrt (1 + ‖ξ‖ ^ 2))) ^ 2 = _
    exact Real.sq_sqrt (Real.sqrt_nonneg _)
  have hFourth : l ^ 4 = 1 + ‖ξ‖ ^ 2 := by
    calc
      l ^ 4 = (l ^ 2) ^ 2 := by rw [← pow_mul]
      _ = _ := by rw [hSq, Real.sq_sqrt (by positivity)]
  have hpNorm : ‖p‖ = ‖ξ‖ / l ^ 2 := by
    change ‖(l ^ 2)⁻¹ • ξ‖ = _
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_eq_mul_inv, mul_comm]
  rw [hpNorm]
  refine ⟨(div_le_one (pow_pos hl 2)).mpr ?_, ?_⟩
  · rw [hSq]
    exact Real.le_sqrt_of_sq_le (by linarith)
  · intro hl₂
    have hSixteen : 16 ≤ l ^ 4 := by
      calc
        (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ l ^ 4 := pow_le_pow_left₀ (by norm_num) hl₂ 4
    apply (le_div_iff₀ (pow_pos hl 2)).mpr
    apply (sq_le_sq₀ (by positivity) (norm_nonneg ξ)).mp
    rw [mul_pow, ← pow_mul]
    norm_num
    linarith only [hFourth, hSixteen]

theorem flight_frame_time_launch (m : ℕ) :
    ∃ N : ℕ, ∃ K ≥ (1:ℝ), ∀ n : ℕ, ∃ C ≥ (1:ℝ),
    ∀ (v : Fin m → Axis) (ξ : Space3),
      let l := flightFrameTimeWidth ξ
      let p := (l^2)⁻¹ • ξ
      ‖p‖ ≤ 1 ∧ (2 ≤ l → 3/4 ≤ ‖p‖) ∧
      ∃ P : MvPolynomial Axis ℂ, P.totalDegree ≤ N ∧ (∀ h, ‖coeff h P‖ ≤ K) ∧
        ∃ g : FourierLp, FlightFrameMoment l p n g C ∧
        ∀ y : Space3, ∃ f : 𝓢(Space3, ℂ),
          (∀ z, f z = pilotGrazingWave l y (l^2 • p)
            (pilotGrazingEval (Complex.I • (1 : Matrix Axis Axis ℂ)) P) z) ∧
          (∀ k : Space3,
          ((flightFrameTimeMass k 1 ξ * (∏ i, k (v i)) : ℝ) : ℂ) * grazingCarrierPhase k y =
            ((l^(2*m)/(l*Real.sqrt l) : ℝ) : ℂ) * conj (faceFlatComplexFourier f k)) ∧
          faceFlatComplexFourier f =ᵐ[volume] fun k => grazingCarrierPhase (-k) y * g k := by
  obtain ⟨N, K, hK, hBeam⟩ := flight_frame_time_beam m
  refine ⟨N, K, hK, ?_⟩
  intro n
  obtain ⟨C, hC, hEnvelope⟩ := flight_frame_time_envelope n N hK
  refine ⟨C, hC, ?_⟩
  intro v ξ l p
  have hl : 1 ≤ l := flightFrameTimeWidth.one ξ
  have hlPos : 0 < l := zero_lt_one.trans_le hl
  have hCarrier : l ^ 2 • p = ξ :=
    smul_inv_smul₀ (pow_ne_zero _ hlPos.ne') ξ
  obtain ⟨hp, hpLower⟩ := timeLaunch_scaled_norm ξ
  obtain ⟨P, hDegree, hCoeff, hWave⟩ := hBeam v ξ
  obtain ⟨f₀, hf₀, hFourier₀⟩ := hWave 0
  obtain ⟨g, hg, hMoment⟩ := hEnvelope hl 0 p P hDegree hCoeff f₀ (by rwa [hCarrier])
  refine ⟨hp, hpLower, P, hDegree, hCoeff, g, hMoment, ?_⟩
  intro y
  obtain ⟨f, hf, hFourier⟩ := hWave y
  refine ⟨f, by rwa [hCarrier], hFourier, ?_⟩
  let A : ℂ := (l ^ (2 * m) / (l * Real.sqrt l) : ℝ)
  have hA : A ≠ 0 := Complex.ofReal_ne_zero.mpr
    (div_ne_zero (pow_ne_zero _ hlPos.ne')
      (mul_pos hlPos (Real.sqrt_pos.mpr hlPos)).ne')
  have hPhase (k : Space3) : faceFlatComplexFourier f k =
      grazingCarrierPhase (-k) y * faceFlatComplexFourier f₀ k := by
    let mass : ℂ := (flightFrameTimeMass k 1 ξ * ∏ i, k (v i) : ℝ)
    have hCenter : mass = A * conj (faceFlatComplexFourier f₀ k) := by
      simp only [grazingCarrierPhase, inner_zero_right, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one] at hFourier₀
      exact hFourier₀ k
    have hEq : A * conj (faceFlatComplexFourier f k) = mass * grazingCarrierPhase k y :=
      (hFourier k).symm
    have hConj : conj (faceFlatComplexFourier f k) =
        grazingCarrierPhase k y * conj (faceFlatComplexFourier f₀ k) := by
      apply mul_left_cancel₀ hA
      rw [hEq, hCenter]
      ring
    simpa only [map_mul, Complex.conj_conj, timeBeam_conj_phase] using
      congrArg (starRingEnd ℂ) hConj
  filter_upwards [hg] with k hk
  rw [hPhase k, ← hk]

end QG.Scalar.Fields
