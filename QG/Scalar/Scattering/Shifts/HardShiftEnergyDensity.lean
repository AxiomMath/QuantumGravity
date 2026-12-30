import QG.Canonical.HardShift
import QG.Scalar.Scattering.Shifts.HardShiftAngular
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The jitter pushforward in the active energy variable, with the exact
slope and support. This is the density used in the reverse integral. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Scattering
open Canonical.HardShift

theorem measurable_hardShiftJitter : Measurable jitter := by
  unfold jitter jitterBump
  exact ((expNegInvGlue.contDiff (n := 0)).continuous.measurable.comp
    (show Measurable (fun b : ℝ => 1 - 4*b^2) by fun_prop)).div measurable_const

def hardShiftEnergyDensity (base slope e : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (jitter ((e - base) / slope) / slope)

theorem hardShiftEnergyDensity_eq_zero {base slope e : ℝ} (hs : 0 < slope)
    (he : slope / 2 ≤ |e - base|) : hardShiftEnergyDensity base slope e = 0 := by
  have h : (1/2 : ℝ) ≤ |(e - base) / slope| := by
    rw [abs_div, abs_of_pos hs, le_div_iff₀ hs]
    linarith
  rw [hardShiftEnergyDensity, hardShift_jitter_eq_zero h, zero_div, ENNReal.ofReal_zero]

theorem hardShiftEnergyDensity_pushforward (base : ℝ) {slope : ℝ} (hs : 0 < slope)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ b : ℝ, ENNReal.ofReal (jitter b) * F (base + slope * b)) =
      ∫⁻ e : ℝ, hardShiftEnergyDensity base slope e * F e := by
  let G := fun e => ENNReal.ofReal (jitter ((e - base) / slope)) * F e
  have hG : Measurable G := (ENNReal.measurable_ofReal.comp
    (measurable_hardShiftJitter.comp (show Measurable (fun e : ℝ => (e-base)/slope) by fun_prop))).mul hF
  have hscale : Measure.map (fun b : ℝ => slope * b) volume = ENNReal.ofReal slope⁻¹ • volume := by
    simpa [smul_eq_mul, Module.finrank_self, abs_of_nonneg hs.le] using
      (Measure.map_addHaar_smul (volume : Measure ℝ) hs.ne')
  have hadd := measurePreserving_add_left (volume : Measure ℝ) base
  have hmap : Measure.map (fun b : ℝ => base + slope * b) volume = ENNReal.ofReal slope⁻¹ • volume := by
    change Measure.map ((fun y : ℝ => base + y) ∘ (fun b : ℝ => slope * b)) volume = _
    have hsmeas : Measurable (fun b : ℝ => slope * b) := by fun_prop
    rw [← Measure.map_map hadd.measurable hsmeas, hscale,
      Measure.map_smul _ hadd.measurable.aemeasurable, hadd.map_eq]
  have hab (b : ℝ) : (base + slope * b - base) / slope = b := by
    rw [add_sub_cancel_left, mul_comm, mul_div_cancel_right₀ _ hs.ne']
  calc
    _ = ∫⁻ b : ℝ, G (base + slope * b) := lintegral_congr fun b => by simp only [G, hab]
    _ = ∫⁻ e, G e ∂(ENNReal.ofReal slope⁻¹ • (volume : Measure ℝ)) := by
      rw [← hmap, lintegral_map hG (by fun_prop)]
    _ = _ := by
      rw [lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul _ hG]
      apply lintegral_congr
      intro e
      unfold hardShiftEnergyDensity G
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le), div_eq_inv_mul]
      apply congrArg (fun x : ℝ => ENNReal.ofReal x * F e)
      ring


def hardShiftJitterBound : ℝ :=
  expNegInvGlue 1 / ∫ b, jitterBump b

theorem hardShiftJitterBound_nonneg : 0 ≤ hardShiftJitterBound :=
  div_nonneg (expNegInvGlue.nonneg _) (integral_nonneg fun _ => expNegInvGlue.nonneg _)

theorem hardShift_jitter_le (b : ℝ) : jitter b ≤ hardShiftJitterBound := by
  unfold jitter hardShiftJitterBound
  exact div_le_div_of_nonneg_right (expNegInvGlue.monotone (sub_le_self 1 (by positivity)))
    (integral_nonneg fun _ => expNegInvGlue.nonneg _)

theorem measurable_hardShiftEnergyDensity :
    Measurable (fun z : ℝ × ℝ × ℝ => hardShiftEnergyDensity z.1 z.2.1 z.2.2) := by
  exact ENNReal.measurable_ofReal.comp
    ((measurable_hardShiftJitter.comp (by fun_prop :
      Measurable (fun z : ℝ × ℝ × ℝ => (z.2.2 - z.1) / z.2.1))).div measurable_snd.fst)

theorem hardShiftEnergyDensity_le {base slope e : ℝ} (hs : 0 < slope) :
    hardShiftEnergyDensity base slope e ≤ ENNReal.ofReal (hardShiftJitterBound / slope) :=
  ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hardShift_jitter_le _) hs.le)

end QG.Scalar.Scattering
