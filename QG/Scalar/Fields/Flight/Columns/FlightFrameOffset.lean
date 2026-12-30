import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSlotTail
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingEnvelopeCompact

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open scoped SchwartzMap

open private slotTail_decay from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSlotTail
open private phase_norm from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredEnvelope
open private exteriorDensity exteriorDensity_sq_shift_integrable exteriorDensity_sq_integral
  from QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalExterior

def flightFrameOffset (l : ℝ) (p k : Space3) : ℝ := 1 + ‖l⁻¹ • (k - l^2 • p)‖

theorem flight_frame_offset_price (S : ℕ × ℕ → ℝ) (m : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ y p : Space3, ∀ f : 𝓢(Space3, ℂ),
      (∀ i, schwartzSeminormFamily ℝ Space3 ℂ i f ≤ S i) →
      let u := fun k => (((l * Real.sqrt l)⁻¹ : ℝ) : ℂ) * grazingCarrierPhase (-k) y *
        faceFlatComplexFourier f (l⁻¹ • (k - l^2 • p))
      let v := fun k => (flightFrameOffset l p k)^m • u k
      Measurable u ∧ MemLp v 2 volume ∧ lpNorm v 2 volume ≤ C := by
  obtain ⟨U, hCompact, hMember⟩ := pilotGrazingEnvelopeCompact S
  obtain ⟨D, hD, hDecay⟩ := slotTail_decay hCompact (m+2)
  let J := ∫ z, exteriorDensity z ^ 2
  have hJ : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  refine ⟨max 1 (D * Real.sqrt J), le_max_left _ _, ?_⟩
  intro l hl y p f hf u v
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  let ρ := l⁻¹
  have hρ : 0 < ρ := inv_pos.mpr hl₀
  let amp := (l * Real.sqrt l)⁻¹
  have hAmp : 0 ≤ amp := inv_nonneg.mpr (mul_nonneg hl₀.le (Real.sqrt_nonneg l))
  have hAmpSq : amp^2 = ρ^3 := by
    change ((l * Real.sqrt l)⁻¹)^2 = (l⁻¹)^3
    rw [inv_pow, mul_pow, Real.sq_sqrt hl₀.le, inv_pow, pow_succ l 2]
  let ξ := l^2 • p
  let X (k : Space3) := ρ • (k - ξ)
  have hX : Continuous X := (continuous_id.sub continuous_const).const_smul ρ
  have hPhase : Continuous (fun k : Space3 => grazingCarrierPhase (-k) y) := by
    unfold grazingCarrierPhase
    fun_prop
  have hu : Continuous u :=
    (continuous_const.mul hPhase).mul ((faceFlatComplexFourier f).continuous.comp hX)
  have hv : Continuous v := ((continuous_const.add hX.norm).pow m).smul hu
  let major (k : Space3) := (amp * D)^2 * exteriorDensity (X k)^2
  have hMajor : Integrable major volume := (exteriorDensity_sq_shift_integrable ξ hρ).const_mul _
  have hPoint (k : Space3) : ‖v k‖^2 ≤ major k := by
    let W := 1 + ‖X k‖
    let F := ‖faceFlatComplexFourier f (X k)‖
    have hW : 1 + ‖X k‖^2 ≤ W^2 := by
      dsimp only [W]
      nlinarith only [norm_nonneg (X k)]
    have hProduct : W^m * F * (1 + ‖X k‖^2) ≤ D := by
      calc
        _ ≤ W^m * F * W^2 := mul_le_mul_of_nonneg_left hW (by dsimp [W, F]; positivity)
        _ = W^(m+2) * F := by rw [pow_add]; ring
        _ ≤ D := hDecay f (hMember f hf) (X k)
    have hBound : W^m * F ≤ D * exteriorDensity (X k) := by
      rw [exteriorDensity, ← div_eq_mul_inv]
      exact (le_div_iff₀ (by positivity)).2 hProduct
    have hNorm : ‖v k‖ = amp * (W^m * F) := by
      change ‖W^m • ((amp : ℂ) * grazingCarrierPhase (-k) y * faceFlatComplexFourier f (X k))‖ = _
      rw [norm_smul, Real.norm_of_nonneg (by dsimp [W]; positivity), norm_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hAmp, phase_norm, mul_one]
      change W^m * (amp * F) = amp * (W^m * F)
      ring
    calc
      _ ≤ (amp * (D * exteriorDensity (X k)))^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hNorm ▸ mul_le_mul_of_nonneg_left hBound hAmp) _
      _ = major k := by dsimp only [major]; ring
  have hSquare : Integrable (fun k => ‖v k‖^2) volume := by
    refine hMajor.mono' (hv.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun k => ?_)
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hPoint k
  have hVolume : (∫ k, major k) = D^2 * J := by
    change (∫ k, (amp * D)^2 * exteriorDensity (ρ • (k - ξ))^2) = D^2 * J
    rw [integral_const_mul, exteriorDensity_sq_integral ξ hρ]
    change (amp * D)^2 * ((ρ^3)⁻¹ * J) = D^2 * J
    rw [mul_pow, hAmpSq]
    calc
      _ = (ρ^3 * (ρ^3)⁻¹) * (D^2 * J) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hρ.ne'), one_mul]
  refine ⟨hu.measurable, (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).2 hSquare, ?_⟩
  have hLp : lpNorm v 2 volume = Real.sqrt (∫ k, ‖v k‖^2) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp) hv.aestronglyMeasurable, Real.sqrt_eq_rpow]
    norm_num [Real.rpow_two]
  rw [hLp]
  calc
    _ ≤ Real.sqrt (D^2 * J) := Real.sqrt_le_sqrt ((integral_mono hSquare hMajor hPoint).trans_eq hVolume)
    _ = D * Real.sqrt J := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hD]
    _ ≤ _ := le_max_right _ _

end QG.Scalar.Fields
