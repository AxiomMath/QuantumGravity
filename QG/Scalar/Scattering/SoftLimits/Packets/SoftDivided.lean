import QG.Scalar.Scattering.Shifts.HardShiftSectionAction
import QG.Scalar.Scattering.SoftLimits.Packets.SoftObservation

/-! The exact rescaling of the marked section in the two hard and one soft
observation coordinates. -/

noncomputable section

open MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

/-- The two-packet weight and the marked radius leave one power of the hard
scale in the denominator of the tensor. Both emitting lines retain their
full sampling integrals at the specified signed date. -/
theorem hardShift_soft_divided (c : Constants) {a : ℝ} (ha : 0 < a)
    (B D t : ℝ) (u : Sector 2) (p : Shell 2) (l : Space3) (s : Spins 3) :
    let k := softShiftShell a p l
    (a : ℂ) ^ 7 * hardShiftFreeMarked c B D t (rescalePacket a u) k s =
      if massShell k ∧ hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ D then
        ((-c.vertex * hardShiftMask c B (arguments k) / (2 * ‖l‖) : ℝ) : ℂ) *
          ∑ i : Fin 2, ((soft k i (s 2) / a : ℝ) : ℂ) *
            ∫ z, hardShiftFreePhase c t k i z *
              sample c k i (fun j => s j.castSucc) (fun y => u (a⁻¹ • y)) z ∂sampleMeasure
      else 0 := by
  let k := softShiftShell a p l
  let v : Sector 2 := fun y => u (a⁻¹ • y)
  dsimp only
  rw [hardShiftFreeMarked]
  split_ifs with hk
  · have hU : rescalePacket a u = (((a⁻¹ : ℝ) ^ 2 : ℝ) : ℂ) • v := rfl
    have hI (i : Fin 2) :
        (∫ z, hardShiftFreePhase c t k i z *
          sample c k i (fun j => s j.castSucc) (rescalePacket a u) z ∂sampleMeasure) =
        (((a⁻¹ : ℝ) ^ 2 : ℝ) : ℂ) *
          ∫ z, hardShiftFreePhase c t k i z *
            sample c k i (fun j => s j.castSucc) v z ∂sampleMeasure := by
      rw [hU]
      simp_rw [hardShiftSample_smul,
        mul_left_comm (hardShiftFreePhase c t k i _), integral_const_mul]
    have hl : ‖l‖ ≠ 0 := by
      intro h
      have hr : radius k ≠ 0 := norm_ne_zero_iff.mpr (hk.1.1 2)
      apply hr
      exact (softShiftShell_radius ha p l).trans (by rw [h, mul_zero])
    simp only [softShiftShell_radius ha, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hI i]
    push_cast
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hlC : (↑‖l‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
    field_simp
    simp only [v, one_div]
    rfl
  · rw [mul_zero]

end QG.Scalar.Scattering
