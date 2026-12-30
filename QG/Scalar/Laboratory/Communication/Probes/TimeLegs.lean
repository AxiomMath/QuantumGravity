import QG.Scalar.Laboratory.Communication.Probes.ListTail

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {m d e : ℕ} {a : Fin m → Bool}

def timeLeg (k : Space3) : ℝ := 1 / (1 + ‖k‖)^3

theorem timeLeg_pos (k : Space3) : 0 < timeLeg k := by
  unfold timeLeg
  positivity

theorem timeLeg_measurable : Measurable timeLeg := by
  unfold timeLeg
  fun_prop

theorem timeLeg_mem : MemLp timeLeg 2 volume := by
  apply (memLp_two_iff_integrable_sq timeLeg_measurable.aestronglyMeasurable).2
  refine radialTail_integrable.mono' (timeLeg_measurable.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun k => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), timeLeg, radialTail, div_pow, one_pow, ← pow_mul]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg k)) (by decide : 4 ≤ 3 * 2))

theorem timeLeg_pair (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ} {k l : Space3}
    (hk : ‖k‖ ≤ ‖t‖) (hl : ‖l‖ ≤ ‖t‖) :
    ‖labSplitTimeFactor R ρ t‖ ≤
      labSplitTimeDecayConstant R * timeLeg (ρ • k) * timeLeg (ρ • l) := by
  have hLeg (p : Space3) (hp : ‖p‖ ≤ ‖t‖) :
      (1 + ‖ρ • p‖)^3 ≤ (1 + ρ * ‖t‖)^3 := by
    rw [norm_smul, Real.norm_of_nonneg hρ.le]
    exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp hρ.le)) 3
  have hDen : (1 + ‖ρ • k‖)^3 * (1 + ‖ρ • l‖)^3 ≤ (1 + ρ * ‖t‖)^6 := by
    rw [show (6 : ℕ) = 3 + 3 by rfl, pow_add]
    exact mul_le_mul (hLeg k hk) (hLeg l hl) (by positivity) (by positivity)
  calc
    _ ≤ labSplitTimeDecayConstant R / (1 + ρ * ‖t‖)^6 := labSplitTimeFactor_decay R hρ t
    _ ≤ labSplitTimeDecayConstant R / ((1 + ‖ρ • k‖)^3 * (1 + ‖ρ • l‖)^3) :=
      div_le_div_of_nonneg_left (labSplitTimeDecayConstant_nonneg R) (by positivity) hDen
    _ = _ := by
      simp only [timeLeg, div_eq_mul_inv, mul_inv_rev]
      ac_rfl

end QG.Scalar.Measurements.Laboratory
