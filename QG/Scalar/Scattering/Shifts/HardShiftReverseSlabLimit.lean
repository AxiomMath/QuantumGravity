import QG.Scalar.Scattering.Shifts.HardShiftReverseLimit
import QG.Scalar.Scattering.Shifts.HardShiftReverseCoeffBound

/-! The raw Cartesian reverse row converges in square integral on every
bounded positive-energy section. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

theorem hardShiftReverseRow_sq_tendsto_on_slab (c : Constants) {B ε D : ℝ}
    (hB : 0 < B) (hsmall : B ≤ c.mass/2) (hε : 0 < ε) (hD : ε ≤ D)
    (i : Fin 2) (a : Spins 3) (s : Spins 2) {w : Sector 3} (hw : Measurable (fun k => w k a))
    (hwlo : ∀ k, energy k < ε → w k a = 0) {M : ℝ} (hM : 0 ≤ M)
    (hwbd : ∀ k, ‖w k a‖ ≤ M) :
    Tendsto (fun t => ∫⁻ y : Space3 × Sample,
      ENNReal.ofReal (‖hardShiftReverseRow c B D t y.1 i a s w y.2‖^2)
      ∂(volume : Measure Space3).prod sampleMeasure) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨C,hC,hCbd⟩ := hardShiftReverseSlab_coeff_bounded c hB hsmall hε hD
  refine hardShiftReverseRow_sq_tendsto_of_slab_bound c hB hsmall hε i a s hw hwlo
    (mul_nonneg hC hM) fun v o z he => ?_
  rw [hardShiftReverseAmplitude,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (hCbd v i a s o z he) (hwbd _) (norm_nonneg _) hC

end QG.Scalar.Scattering
