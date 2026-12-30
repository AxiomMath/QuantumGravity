import QG.Scalar.Fields.Flight.Columns.FlightFrameScalarMaps

import QG.Scalar.Fields.Peierls.WaitMomentumRemainder

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp

open scoped InnerProductSpace

open private fourier_ae_eq_Lp_of_integrable from QG.Scalar.Fields.Peierls.WaitMomentumRemainder in
theorem flight_frame_position_sup :
    ∃ C ≥ (1:ℝ), ∀ {p : Function3}, Measurable p → (∃ M : ℝ, ∀ x, ‖p x‖ ≤ M) →
      MemLp p 2 volume → ∀ v : FourierLp, ∀ᵐ k ∂volume,
      ‖flightFramePositionOp (fun x => (p x:ℂ)) v k‖ ≤ C * lpNorm p 2 volume * ‖v‖ := by
  refine ⟨1, le_rfl, ?_⟩
  intro p hp ⟨M, hM⟩ hp₂ v
  let D : ℝ := 2 * Real.pi
  let T (x : Space3) := D • x
  let f (x : Space3) := (p x : ℂ)
  let r := f ∘ T
  have hf : Measurable f := Complex.continuous_ofReal.measurable.comp hp
  have hf₂ : MemLp f 2 volume := Complex.ofRealCLM.comp_memLp' hp₂
  have hD : 1 ≤ D := by
    dsimp only [D]
    linarith [Real.pi_gt_three]
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hT : Measurable T := (continuous_id.const_smul D).measurable
  have hMap : Measure.map T volume ≤ volume := by
    rw [show T = (D • ·) from rfl, Measure.map_addHaar_smul volume hD₀.ne',
      abs_of_nonneg (by positivity)]
    have hInv : (D ^ Module.finrank ℝ Space3)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ hD)
    intro s
    rw [Measure.smul_apply, smul_eq_mul]
    calc
      _ ≤ ENNReal.ofReal 1 * volume s := by gcongr
      _ = volume s := by simp
  have hfMap : MemLp f 2 (Measure.map T volume) := hf₂.mono_measure hMap
  have hr : MemLp r 2 volume := hfMap.comp_of_map hT.aemeasurable
  have hrNorm : lpNorm r 2 volume ≤ lpNorm p 2 volume := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm,
      ← eLpNorm_map_measure hfMap.aestronglyMeasurable hT.aemeasurable]
    apply ENNReal.toReal_mono hp₂.eLpNorm_ne_top
    refine (eLpNorm_mono_measure f hMap).trans_eq ?_
    exact eLpNorm_congr_norm_ae hf₂.aestronglyMeasurable hp₂.aestronglyMeasurable
      (Eventually.of_forall fun x => Complex.norm_real (p x))
  let u : FourierLp := 𝓕⁻ v
  let w : FourierLp := 𝓕⁻ (flightFramePositionOp f v)
  let z : Space3 → ℂ := r • (u : Space3 → ℂ)
  have hu := Lp.memLp u
  have hz₁ : MemLp z 1 volume := hr.smul hu
  have hRep : ⇑w =ᵐ[volume] z :=
    (flight_frame_position_op hf (fun x => (Complex.norm_real (p x)).trans_le (hM x))).2 v
  have hz₂ : MemLp z 2 volume := (Lp.memLp w).ae_eq hRep
  have hw : w = hz₂.toLp z := Lp.ext (hRep.trans hz₂.coeFn_toLp.symm)
  have huNorm : lpNorm (u : Space3 → ℂ) 2 volume = ‖v‖ := by
    rw [← toReal_eLpNorm, ← Lp.norm_def]
    exact (Lp.fourierTransformₗᵢ Space3 ℂ).symm.norm_map v
  have hHolder : (∫ x, ‖z x‖) ≤ lpNorm r 2 volume * lpNorm (u : Space3 → ℂ) 2 volume := by
    rw [← lpNorm_one_eq_integral_norm hz₁.aestronglyMeasurable, ← toReal_eLpNorm,
      ← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hr.eLpNorm_ne_top hu.eLpNorm_ne_top)
      (eLpNorm_smul_le_mul_eLpNorm hr.aestronglyMeasurable hu.aestronglyMeasurable)
  have hFourier := fourier_ae_eq_Lp_of_integrable (memLp_one_iff_integrable.mp hz₁) hz₂
  have hFw : (𝓕 w : FourierLp) = flightFramePositionOp f v :=
    (Lp.fourierTransformₗᵢ Space3 ℂ).apply_symm_apply _
  rw [← hw, hFw] at hFourier
  filter_upwards [hFourier] with k hk
  change ‖flightFramePositionOp f v k‖ ≤ 1 * lpNorm p 2 volume * ‖v‖
  rw [← hk, one_mul]
  refine (VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
    (innerₗ Space3) z k).trans (hHolder.trans ?_)
  rw [huNorm]
  exact mul_le_mul_of_nonneg_right hrNorm (norm_nonneg v)

end QG.Scalar.Fields
