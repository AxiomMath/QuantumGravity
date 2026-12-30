import QG.Scalar.Scattering.SoftLimits.Packets.MarkMeasurable
import QG.Scalar.Scattering.Shifts.Shift
import QG.Scalar.Scattering.SoftLimits.Packets.SoftReference

/-! Measurability and an energy bound for the canonical dated soft trace. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering
open ScalarModel

open private markMeasurable_null markMeasurable_direction markMeasurable_Tsoft
  from QG.Scalar.Scattering.SoftLimits.Packets.MarkMeasurable
open private abs_entry_le_frobenius from QG.Scalar.Scattering.SoftLimits.Packets.SoftReference

/-- The marked soft trace is measurable for every date, including no date. -/
theorem measurable_softTrace (c : Constants) (a : ℝ) (t : Option ℝ) (i : Component) :
    Measurable (fun x : Shell 2 × Space3 => softTrace c a t x.1 x.2 i) := by
  have hleg (j : Fin 2) : Measurable (fun x : Shell 2 × Space3 => x.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  have hl : Measurable (fun x : Shell 2 × Space3 => unitDirection x.2) :=
    markMeasurable_direction measurable_snd
  have hform (j : Fin 2) :
      Measurable (fun x : Shell 2 × Space3 => formation c a t (x.1 j) x.2) := by
    cases t with
    | none => exact measurable_const
    | some s =>
      let w (x : Shell 2 × Space3) := a ^ 6 * s * ‖x.2‖ / c.hbar
      have hw : Measurable w := (measurable_const.mul measurable_snd.norm).div_const _
      have hc : Continuous cis :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have hangle : Measurable (fun x : Shell 2 × Space3 =>
          1 - ⟪unitDirection (x.1 j), unitDirection x.2⟫_ℝ) :=
        measurable_const.sub ((markMeasurable_direction (hleg j)).inner hl)
      exact measurable_const.sub ((hc.measurable.comp (hw.mul hangle)).mul
        (continuous_shiftChar.measurable.comp (hw.div_const _)))
  rcases i with ⟨u, v⟩ | ⟨⟩
  · exact Finset.measurable_sum _ fun j _ =>
      (Complex.continuous_ofReal.measurable.comp
        (markMeasurable_Tsoft (markMeasurable_null (hleg j)) hl u v)).mul (hform j)
  · exact measurable_const

/-- For a nonzero mark, the two hard legs give a bound by four times the
hard energy, uniform in the scale, date and observed component. -/
theorem norm_softTrace_le (c : Constants) (a : ℝ) (t : Option ℝ) (p : Shell 2)
    {l : Space3} (hl : l ≠ 0) (i : Component) :
    ‖softTrace c a t p l i‖ ≤ 4 * (total p).1 := by
  have henergy : (total p).1 = ∑ j : Fin 2, ‖p j‖ := by
    simp only [total, Prod.fst_sum, nullVec]
  have hlunit : ‖unitDirection l‖ = 1 := by
    rw [unitDirection, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hl)]
  rcases i with ⟨u, v⟩ | ⟨⟩
  · let T (j : Fin 2) := Tsoft (nullVec (p j)) (unitDirection l)
    have hterm (j : Fin 2) :
        ‖(T j u v : ℂ) * formation c a t (p j) l‖ ≤ 4 * ‖p j‖ := by
      have hentry : ‖(T j u v : ℂ)‖ ≤ 2 * ‖p j‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (abs_entry_le_frobenius (T j) u v).trans (norm_Tsoft_le _ rfl _ hlunit)
      rw [norm_mul]
      calc
        _ ≤ (2 * ‖p j‖) * 2 :=
          mul_le_mul hentry (norm_formation_le c a t (p j) l) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    change ‖∑ j : Fin 2, (T j u v : ℂ) * formation c a t (p j) l‖ ≤ _
    rw [henergy, Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hterm j)
  · simp only [softTrace, norm_zero, henergy]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => norm_nonneg (p j))

end QG.Scalar.Scattering
