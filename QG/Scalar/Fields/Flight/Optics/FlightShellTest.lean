import QG.Scalar.Measurements.Stations.Waves.StationWaveProjection
import QG.Scalar.Measurements.NullFaces.Operators.FaceProjectedGreenRows

/-! Testing the momentum shell by the imaginary pairing on the physical screen. -/

noncomputable section

namespace QG.Scalar.Fields

open MeasureTheory Set ScalarModel Boson QG.Scalar.Measurements.Stations
open scoped InnerProductSpace

open private stationWaveProjection_measurable from
  QG.Scalar.Measurements.Stations.Waves.StationWaveProjection
open private openingIndicatorValue_ae from QG.Scalar.Dynamics.Einstein.Opening.OpeningIntervalMotion

set_option autoImplicit false

/-- The shell norm is the bound tested by vectors supported on the same shell. -/
theorem flight_shell_test {b H M : ℝ} (hM : 0 ≤ M) (u : QG.Scalar.Laboratory.FaceOneBody) :
    ‖stationWaveProjection b H u.val‖ ≤ M ↔
      ∀ v : QG.Scalar.Laboratory.FaceOneBody, stationWaveProjection b H v.val = v.val →
        |(⟪v,u⟫_ℂ).im| ≤ M * ‖v‖ := by
  let S : Set Space3 := {p | H ≤ 1+b*‖p‖ ∧ 1+b*‖p‖ < 2*H}
  let P := stationWaveProjection b H
  have hRep (w : RealFrameAmbient) : P w =ᵐ[volume] S.indicator w :=
    openingIndicatorValue_ae (stationWaveProjection_measurable b H) w
  have hIdem (w : RealFrameAmbient) : P (P w) = P w := by
    apply Lp.ext
    filter_upwards [hRep w, hRep (P w)] with p hw hp
    by_cases hMem : p ∈ S
    · rw [hp, indicator_of_mem hMem]
    · rw [hp, indicator_of_notMem hMem, hw, indicator_of_notMem hMem]
  have hSymm (a w : RealFrameAmbient) : ⟪P a,w⟫_ℂ = ⟪a,P w⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hRep a, hRep w] with p ha hw
    rw [ha, hw]
    by_cases hMem : p ∈ S <;> simp [hMem]
  have hScreen : P u.val ∈ QG.Scalar.Laboratory.faceOneBodyBand (univ : Set Space3) := by
    refine ⟨?_, ae_of_all _ fun p hp => (hp (mem_univ p)).elim⟩
    filter_upwards [u.property.1, hRep u.val] with p hu hp
    change Screen p (WithLp.ofLp ((P u.val) p))
    rw [hp]
    by_cases hMem : p ∈ S
    · rw [indicator_of_mem hMem]
      exact hu
    · rw [indicator_of_notMem hMem]
      exact screen_zero p
  have hPair (v : QG.Scalar.Laboratory.FaceOneBody) (hv : P v.val = v.val) :
      ⟪v,u⟫_ℂ = ⟪v.val,P u.val⟫_ℂ := by
    change ⟪v.val,u.val⟫_ℂ = _
    simpa only [hv] using hSymm v.val u.val
  change ‖P u.val‖ ≤ M ↔ ∀ v : QG.Scalar.Laboratory.FaceOneBody, P v.val = v.val → |(⟪v,u⟫_ℂ).im| ≤ M * ‖v‖
  constructor
  · intro hBound v hv
    rw [hPair v hv]
    calc
      _ ≤ ‖⟪v.val,P u.val⟫_ℂ‖ := Complex.abs_im_le_norm _
      _ ≤ ‖v‖ * ‖P u.val‖ := norm_inner_le_norm _ _
      _ ≤ M * ‖v‖ := by
        rw [mul_comm M]
        exact mul_le_mul_of_nonneg_left hBound (norm_nonneg _)
  · intro hTest
    let v : QG.Scalar.Laboratory.FaceOneBody := Complex.I • (⟨P u.val, hScreen⟩ : QG.Scalar.Laboratory.FaceOneBody)
    have hVal : v.val = Complex.I • P u.val := rfl
    have hv : P v.val = v.val := by rw [hVal, map_smul, hIdem]
    have hNorm : ‖v‖ = ‖P u.val‖ := by
      change ‖v.val‖ = _
      rw [hVal, norm_smul, Complex.norm_I, one_mul]
    have hIm : |(⟪v,u⟫_ℂ).im| = ‖P u.val‖ ^ 2 := by
      rw [hPair v hv, hVal, inner_smul_left, Complex.conj_I, neg_mul, Complex.neg_im,
        Complex.I_mul_im, ← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ),
        abs_neg, abs_of_nonneg (sq_nonneg _)]
    have hBound := hTest v hv
    rw [hIm, hNorm] at hBound
    by_cases hZero : ‖P u.val‖ = 0
    · rwa [hZero]
    · have hPos : 0 < ‖P u.val‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hZero)
      exact le_of_mul_le_mul_right (by simpa only [pow_two] using hBound) hPos

end QG.Scalar.Fields
