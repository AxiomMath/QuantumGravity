import QG.Scalar.Fields.Flight.Time.FlightFrameTimeOutside
import QG.Scalar.Fields.Flight.Time.FlightFrameTimePrimitive
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeLaunch
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeCarrier
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeAxis

/-! A Gaussian time packet is recovered from gradient pairings on the sharp band. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Poly" => MvPolynomial Axis ℂ
local notation "coeff " h:arg p:arg => AddMonoidAlgebra.coeff p h

theorem flight_frame_time_band_observe (a : Option Axis) (m : ℕ) :
    ∃ N : ℕ, ∃ K ≥ (1:ℝ), ∀ ξ : Space3,
    let l := flightFrameTimeWidth ξ
    let p := (l^2)⁻¹ • ξ
    2 ≤ l → 3/4 ≤ ‖p‖ ∧ ‖p‖ ≤ 1 ∧
    ∃ P : Poly, P.totalDegree ≤ N ∧ (∀ h, ‖coeff h P‖ ≤ K) ∧
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ ∀ y : Space3, ∀ {d : Space3 → ℂ} {g : Axis → FourierLp},
      Measurable d → Integrable (fun k => (1+‖k‖)^11 * ‖d k‖) →
      (∀ j, derivWeight j d =ᵐ[volume] ⇑(g j)) →
      ‖flightFrameTimePacket (fun k => flightFrameTimeMultiplier a y k * d k) ξ -
        z * ∑ j, ⟪flightFrameTimePrimitiveOp j l (flightFrameTimeCarrier l y p P),g j⟫_ℂ‖ ≤
        K * (l⁻¹)^m * (∫ k, (1+‖k‖)^11 * ‖d k‖) := by
  obtain ⟨n, v, c, hn, hc, hMultiplier⟩ :
      ∃ (n : ℕ) (v : Fin n → Axis) (c : ℂ), n ≤ 1 ∧ ‖c‖ ≤ 1 ∧
        ∀ y k : Space3, flightFrameTimeMultiplier a y k =
          grazingCarrierPhase k y * ((∏ i, k (v i) : ℝ) : ℂ) * c := by
    cases a with
    | none =>
      refine ⟨0, Fin.elim0, 1, by decide, by simp, fun y k => ?_⟩
      simp [flightFrameTimeMultiplier]
    | some b =>
      refine ⟨1, fun _ => b, Complex.I, le_rfl, by simp, fun y k => ?_⟩
      simp [flightFrameTimeMultiplier, mul_assoc]
  obtain ⟨N, K, hK, hLaunch⟩ := flight_frame_time_launch n
  obtain ⟨_, _, hLaunch⟩ := hLaunch 0
  obtain ⟨C, hC, hOutside⟩ := flight_frame_time_outside m
  refine ⟨N, max K C, hK.trans (le_max_left _ _), ?_⟩
  intro ξ l p hl
  obtain ⟨hp, hpLower, P, hDegree, hCoeff, _, _, hWave⟩ := hLaunch v ξ
  have hlOne : 1 ≤ l := (by norm_num : (1 : ℝ) ≤ 2).trans hl
  have hlPos : 0 < l := zero_lt_one.trans_le hlOne
  let B : ℝ := l^(2*n)/(l*Real.sqrt l)
  let z : ℂ := c * (B : ℂ) * ((l : ℂ)^2)⁻¹
  have hB₀ : 0 ≤ B := by dsimp only [B]; positivity
  have hB : B ≤ l^2 := by
    have hDen : 1 ≤ l * Real.sqrt l :=
      one_le_mul_of_one_le_of_one_le hlOne (Real.one_le_sqrt.mpr hlOne)
    exact (div_le_self (by positivity) hDen).trans
      (pow_le_pow_right₀ hlOne (by omega))
  have hz : ‖z‖ ≤ 1 := by
    dsimp only [z]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hB₀, norm_inv, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hlPos.le]
    calc
      ‖c‖ * B * (l^2)⁻¹ ≤ (1 * l^2) * (l^2)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hc hB hB₀ zero_le_one) (by positivity)
      _ = 1 := by rw [one_mul, mul_inv_cancel₀ (pow_ne_zero _ hlPos.ne')]
  refine ⟨hpLower hl, hp, P, hDegree, fun h => (hCoeff h).trans (le_max_left _ _), z, hz, ?_⟩
  intro y d g hd hi hg
  obtain ⟨f, hf, hTransform, _⟩ := hWave y
  let u := flightFrameTimeCarrier l y p P
  let A : Set Space3 := {k | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}
  let F (k : Space3) := flightFrameTimeMultiplier a y k * d k
  have hu : ⇑u =ᵐ[volume] faceFlatComplexFourier f := by
    rw [show u = (faceFlatComplexFourier f).toLp 2 volume from flight_frame_time_carrier hlPos hf]
    exact (faceFlatComplexFourier f).coeFn_toLp 2 volume
  have hRead := flight_frame_time_primitive_read hl u hg
  have hBand :
      (∫ k, A.indicator (fun k => (flightFrameTimeMass k 1 ξ : ℂ) * F k) k) =
        z * ∑ j, ⟪flightFrameTimePrimitiveOp j l u,g j⟫_ℂ := by
    calc
      _ = ∫ k, (c * (B : ℂ)) * A.indicator (fun k => conj (u k) * d k) k := by
        apply integral_congr_ae
        filter_upwards [hu] with k hk
        by_cases hmem : k ∈ A
        · rw [indicator_of_mem hmem, indicator_of_mem hmem, hk]
          dsimp only [F]
          rw [hMultiplier y k]
          calc
            _ = c * (((flightFrameTimeMass k 1 ξ * ∏ i, k (v i) : ℝ) : ℂ) *
                grazingCarrierPhase k y) * d k := by
              rw [Complex.ofReal_mul]
              ring
            _ = _ := by rw [hTransform k]; dsimp only [B]; ring
        · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, mul_zero]
      _ = _ := by rw [integral_const_mul, hRead]; dsimp only [z]; ring
  have hCont : Continuous (fun k : Space3 => flightFrameTimeMultiplier a y k) :=
    (flight_frame_time_multiplier a).1.comp (continuous_const.prodMk continuous_id)
  have hMeas : AEStronglyMeasurable F volume := (hCont.measurable.mul hd).aestronglyMeasurable
  have hDom (k : Space3) : (1+‖k‖)^10 * ‖F k‖ ≤ (1+‖k‖)^11 * ‖d k‖ := by
    change (1+‖k‖)^10 * ‖flightFrameTimeMultiplier a y k * d k‖ ≤ (1+‖k‖)^11 * ‖d k‖
    rw [norm_mul, show (1+‖k‖)^11 = (1+‖k‖)^10 * (1+‖k‖) from pow_succ _ 10, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ((flight_frame_time_multiplier a).2 y k) (norm_nonneg _))
      (by positivity)
  have hWeight : Continuous (fun k : Space3 => (1+‖k‖)^10) := by fun_prop
  have hInt : Integrable (fun k => (1+‖k‖)^10 * ‖F k‖) :=
    hi.mono' (hWeight.aestronglyMeasurable.mul hMeas.norm) (.of_forall fun k => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hDom k)
  have hErr := hOutside ξ hl hMeas hInt
  change ‖flightFrameTimePacket F ξ -
    (∫ k, A.indicator (fun k => (flightFrameTimeMass k 1 ξ : ℂ) * F k) k)‖ ≤ _ at hErr
  rw [hBand] at hErr
  exact hErr.trans ((mul_le_mul_of_nonneg_left (integral_mono hInt hi hDom)
    (by positivity : 0 ≤ C * (l⁻¹)^m)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right K C) (by positivity))
      (integral_nonneg fun k => by positivity)))

end QG.Scalar.Fields
