import QG.Scalar.Fields.Flight.Time.FlightFrameTimePolynomial
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeUniform
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingWave

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open scoped Matrix SchwartzMap ComplexConjugate InnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 800000

local notation "coeff " h:arg p:arg => AddMonoidAlgebra.coeff p h

private theorem timeBeam_conj_phase (k y : Space3) :
    conj (grazingCarrierPhase k y) = grazingCarrierPhase (-k) y := by
  simp only [grazingCarrierPhase, inner_neg_left, Complex.ofReal_neg, ← Complex.exp_conj,
    map_mul, Complex.conj_I, Complex.conj_ofReal, mul_neg, neg_mul]

theorem flight_frame_time_beam (m : ℕ) :
    ∃ N : ℕ, ∃ K ≥ (1:ℝ), ∀ (v : Fin m → Axis) (ξ : Space3),
      let l := flightFrameTimeWidth ξ
      ∃ p : MvPolynomial Axis ℂ, p.totalDegree ≤ N ∧ (∀ h, ‖coeff h p‖ ≤ K) ∧
        ∀ y : Space3, ∃ f : 𝓢(Space3, ℂ),
          (∀ z, f z = pilotGrazingWave l y ξ
            (pilotGrazingEval (Complex.I • (1 : Matrix Axis Axis ℂ)) p) z) ∧
          ∀ k : Space3,
          ((flightFrameTimeMass k 1 ξ * (∏ i, k (v i)) : ℝ) : ℂ) * grazingCarrierPhase k y =
            ((l^(2*m)/(l*Real.sqrt l) : ℝ) : ℂ) * conj (faceFlatComplexFourier f k) := by
  obtain ⟨R, hR, hPolynomial⟩ := flight_frame_time_polynomial m
  obtain ⟨N, K, hK, hUniform⟩ := flight_frame_time_uniform (m + 1) hR
  refine ⟨N, K, hK, ?_⟩
  intro v ξ
  let l := flightFrameTimeWidth ξ
  let B := l * Real.sqrt l
  have hl : 0 < l := zero_lt_one.trans_le (flightFrameTimeWidth.one ξ)
  have hSq : B ^ 2 = l ^ 3 := by
    dsimp only [B]
    rw [mul_pow, Real.sq_sqrt hl.le]
    ring
  have hFactor :
      ((l ^ (2 * m) / B : ℝ) : ℂ) * ((B⁻¹ : ℝ) : ℂ) = ((l ^ (2 * m) / l ^ 3 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    simp only [div_eq_mul_inv]
    rw [mul_assoc, ← pow_two, inv_pow, hSq]
  obtain ⟨q, hqDegree, hqCoeff, hq⟩ := hPolynomial v ξ
  obtain ⟨p, g, hpDegree, hpCoeff, hg, hFourier⟩ := hUniform q hqDegree hqCoeff
  refine ⟨p, hpDegree, hpCoeff, ?_⟩
  intro y
  obtain ⟨f, hf, hWave⟩ := pilotGrazingWave_fourier hl y ξ _ g hg
  refine ⟨f, hf, ?_⟩
  intro k
  let w := l⁻¹ • (k - ξ)
  have hProfile : ((flightFrameTimeMass k 1 ξ * (∏ i, k (v i)) : ℝ) : ℂ) =
      ((l ^ (2 * m) / l ^ 3 : ℝ) : ℂ) * faceFlatComplexFourier g w := by
    rw [hFourier, ← mul_assoc]
    exact hq k
  have hAdj := congrArg (starRingEnd ℂ) hProfile
  simp only [map_mul, Complex.conj_ofReal] at hAdj
  change ((flightFrameTimeMass k 1 ξ * (∏ i, k (v i)) : ℝ) : ℂ) * grazingCarrierPhase k y =
    ((l ^ (2 * m) / B : ℝ) : ℂ) * conj (faceFlatComplexFourier f k)
  rw [hWave k]
  simp only [map_mul, Complex.conj_ofReal, timeBeam_conj_phase, neg_neg]
  symm
  calc
    _ = (((l ^ (2 * m) / B : ℝ) : ℂ) * ((B⁻¹ : ℝ) : ℂ)) *
        conj (faceFlatComplexFourier g w) * grazingCarrierPhase k y := by
      change ((l ^ (2 * m) / B : ℝ) : ℂ) *
        (((B⁻¹ : ℝ) : ℂ) * grazingCarrierPhase k y * conj (faceFlatComplexFourier g w)) = _
      ring
    _ = _ := by rw [hFactor, ← hAdj]

end QG.Scalar.Fields
