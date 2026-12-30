import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeriesMajorant
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeriesProduct
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeriesPlane

/-! The closed-cube series on a measurable patch of the physical contact plane. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open private wickShellCosine wickShellCosine_deriv from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeriesCosine
open private wickShell_cosineProduct_norm_le from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeriesProduct

/-- A summable cosine envelope gives the integrated cube expansion on
the original contact plane. The integrable wave factor can incorporate
the indicator of the cube patch and the spectator and spin factors. -/
theorem relativeEntry_wickShellSeries_cubePlane {d m : ℕ}
    (f : (Fin d → ℝ) → ℂ) (hf : Continuous f) {M : ℝ}
    (hDecay : ∀ n, ‖relativeEntry_wickShellCubeCoeff f n‖ ≤
      M * ∏ j, relativeEntry_wickShellCosineWeight (n j))
    (χ : RegularWickShellCoordinates m → (Fin d → ℝ)) (hχ : Measurable χ)
    (w : RegularWickShellCoordinates m → ℂ)
    (hw : Integrable w (relativeEntry_wickShellMeasure m))
    (hPatch : ∀ᵐ p ∂relativeEntry_wickShellMeasure m, w p ≠ 0 → ∀ j, χ p j ∈ Icc (0 : ℝ) 1) :
    HasSum (fun n : Fin d → ℕ => ∫ p, relativeEntry_wickShellCubeCoeff f n *
      ((∏ j, wickShellCosine (n j) (χ p j)) * w p) ∂relativeEntry_wickShellMeasure m)
      (∫ p, f (χ p) * w p ∂relativeEntry_wickShellMeasure m) := by
  have hCoeff : Summable fun n => ‖relativeEntry_wickShellCubeCoeff f n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hDecay
      ((relativeEntry_wickShellCosineProduct_summable d).mul_left M)
  refine relativeEntry_wickShellSeries_planeHasSum _ hCoeff _ _ hw.norm ?_ ?_ ?_ ?_
  · exact ae_of_all _ fun p => norm_nonneg (w p)
  · intro n
    apply AEStronglyMeasurable.mul _ hw.aestronglyMeasurable
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_prod
    intro j _
    have hcos : Continuous (wickShellCosine (n j)) :=
      continuous_iff_continuousAt.mpr fun x => (wickShellCosine_deriv (n j) x).continuousAt
    exact hcos.measurable.comp ((measurable_pi_apply j).comp hχ)
  · exact fun n => ae_of_all _ fun p => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (wickShell_cosineProduct_norm_le n (χ p))
  · filter_upwards [hPatch] with p hp
    by_cases hZero : w p = 0
    · simp [hZero]
    · simpa only [mul_assoc] using
        (relativeEntry_wickShellCube_reconstruct f hf hCoeff (χ p) (hp hZero)).mul_right (w p)

end QG.Scalar.Fields
