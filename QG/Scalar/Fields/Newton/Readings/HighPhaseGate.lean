import QG.Scalar.Fields.Newton.Activation.NewtonOrderedCopy
import QG.Scalar.Fields.Newton.Readings.NewtonReadSmooth

/-! The scalar ordered copy on five additive readings and three Wick readings. -/

noncomputable section

open scoped ContDiff Polynomial

namespace QG.Scalar.Fields

open ScalarModel Scattering
open private trialOrderedHeight trialOrderedBiasCorrection trialOrderedDamping trialOrderedGuard
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false

/-- The physical ordered-copy value on its eight raw scalar inputs. -/
def highPhaseGate (c : Constants) (a : ℝ) (j : ℕ) (b : ℝ) (p H : ℝ[X])
    (u : Fin 8 → ℝ) : ℝ :=
  newtonOrderedCopyValue c a j b p H
    (newtonOrderedPoint (fun i : Fin 5 => u (Fin.castAdd 3 i))) (u 5, u 6, u 7)

/-- The copy is smooth in the additive readings, including at zero measured momentum. -/
theorem high_phase_gate_smooth (c : Constants) {a b : ℝ} (ha : 0 < a) (_hb : 0 < b)
    (j : ℕ) (p H : ℝ[X]) : ContDiff ℝ ∞ (highPhaseGate c a j b p H) := by
  let P (u : Fin 8 → ℝ) (i : Fin 5) := u (Fin.castAdd 3 i)
  let z (u : Fin 8 → ℝ) := newtonOrderedPoint (P u)
  let h := trialOrderedHeight b
  have hP : ContDiff ℝ ∞ P := contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ (Fin.castAdd 3 i)
  have hh : 0 < h := (by norm_num : (0 : ℝ) < 4).trans_le (le_max_left _ _)
  have hsine : ContDiff ℝ ∞ (fun u => trialOrderedSineSymbol a (z u)) :=
    (newton_ordered_sine_smooth a).comp hP
  have hcosine : ContDiff ℝ ∞ (fun u => trialOrderedCosineSymbol a (z u)) :=
    (newton_ordered_cosine_smooth a).comp hP
  have hdefect : ContDiff ℝ ∞ (fun u => trialOrderedDefectSymbol a h (z u)) :=
    (newton_ordered_defect_smooth a h).comp hP
  have hsubtraction : ContDiff ℝ ∞ (fun u => trialOrderedSubtractionSymbol a (z u)) :=
    (newton_ordered_subtraction_smooth a).comp hP
  have hlength : ContDiff ℝ ∞ (fun u => trialOrderedLengthSymbol a h (z u)) :=
    (newton_ordered_length_smooth ha hh).comp hP
  let m (u : Fin 8 → ℝ) := (1 - 3 * Real.exp (-(j : ℝ))) * p.eval (u 5)
  have hp : ContDiff ℝ ∞ p.eval := by simpa using p.contDiff_aeval (𝕜 := ℝ) ∞
  have hH : ContDiff ℝ ∞ H.eval := by simpa using H.contDiff_aeval (𝕜 := ℝ) ∞
  have hm : ContDiff ℝ ∞ m := contDiff_const.mul (hp.comp (contDiff_apply ℝ ℝ (5 : Fin 8)))
  have hslack : ContDiff ℝ ∞ (fun u => H.eval
      (c.mass⁻¹ ^ 3 * m u + trialOrderedLengthSymbol a h (z u))) :=
    hH.comp ((contDiff_const.mul hm).add hlength)
  have hgate : ContDiff ℝ ∞ (fun u => newtonGateValue a h H (z u) (c.mass⁻¹ ^ 3 * m u)) := by
    unfold newtonGateValue
    exact (hsine.pow 2).add ((((hcosine.mul hdefect).mul hslack).mul hdefect).mul hcosine)
  have hunit : ContDiff ℝ ∞ (fun u : Fin 8 → ℝ => u 6) := contDiff_apply ℝ ℝ 6
  have hreserve : ContDiff ℝ ∞ (fun u : Fin 8 → ℝ => u 7) := contDiff_apply ℝ ℝ 7
  unfold highPhaseGate newtonOrderedCopyValue newtonBiasedCopyValue newtonCopyValue
  exact contDiff_const.mul
    ((hm.sub (contDiff_const.mul (((contDiff_const.sub hgate).pow 2).mul hm))).add
      ((hgate.pow 2).mul (((contDiff_const.mul hm).sub (contDiff_const.mul hunit)).sub
        ((hsubtraction.pow 2).mul hreserve))))

end QG.Scalar.Fields
