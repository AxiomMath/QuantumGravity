import QG.Scalar.Laboratory.Paths.PathEnergyGraph
import QG.Recognition.Energy

/-! The wait centre is bounded by the mean and centered RMS charge. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Laboratory

open ScalarModel Recognition Witness

set_option autoImplicit false

/-- A linear true-energy mean and a square-root scale centered RMS bound
place the center itself on the linear scale. -/
theorem pathWait_centre_le {c : Constants} (x : Realized c) {L a B D : ℝ}
    (hL : 1 ≤ L) (hB : 0 ≤ B) (ρ : State x.H)
    (mean : ρ.mean x.D.energy ≤ ENNReal.ofReal (B * L))
    (hrms : appliesRms ρ x.D.energy.operator a (D * Real.sqrt L)) :
    |a| ≤ (B + 1 + D ^ 2) * L := by
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  let μ := stateLaw ρ x.D.energy
  have hPos : ∀ᵐ e ∂μ, 0 ≤ e := by
    change ∀ᵐ e ∂stateLaw ρ x.D.energy, 0 ≤ e
    rw [stateLaw, Measure.ae_sum_iff]
    exact fun n => positiveAE x.D.positive (ρ.vec n)
  have hSecond : (∫⁻ e, ENNReal.ofReal ((e - a) ^ 2) ∂μ) ≤ ENNReal.ofReal (D ^ 2 * L) := by
    simpa only [mul_pow, Real.sq_sqrt hL₀] using
      ((PathEnergyGraph.appliesRms_iff_secondMoment ρ x.D.energy a (D * Real.sqrt L)).mp hrms)
  have hCentre : ENNReal.ofReal |a| ≤
      ∫⁻ e, ENNReal.ofReal e + 1 + ENNReal.ofReal ((e - a) ^ 2) ∂μ := by
    calc
      _ = ∫⁻ _ : ℝ, ENNReal.ofReal |a| ∂μ := by
        rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [hPos] with e he
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add he zero_le_one,
          ← ENNReal.ofReal_add (add_nonneg he zero_le_one) (sq_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (e - a - 1 / 2), sq_nonneg (e - a + 1 / 2)]
  have hm : Measurable (fun e : ℝ => ENNReal.ofReal e + 1) :=
    ENNReal.measurable_ofReal.add measurable_const
  rw [lintegral_add_left hm, lintegral_add_left ENNReal.measurable_ofReal,
    lintegral_const, measure_univ, mul_one] at hCentre
  have hP : 0 ≤ (B + 1 + D ^ 2) * L := by positivity
  apply (ENNReal.ofReal_le_ofReal_iff hP).mp
  have hMean : (∫⁻ e, ENNReal.ofReal e ∂μ) ≤ ENNReal.ofReal (B * L) := by
    change (∫⁻ e, ENNReal.ofReal e ∂stateLaw ρ x.D.energy) ≤ _
    rwa [← trueMean]
  refine hCentre.trans ((add_le_add (add_le_add hMean le_rfl) hSecond).trans ?_)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (mul_nonneg hB hL₀) zero_le_one,
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hB hL₀) zero_le_one)
      (mul_nonneg (sq_nonneg D) hL₀)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

end QG.Scalar.Laboratory
