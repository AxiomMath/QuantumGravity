import QG.Scalar.Scattering.Collision.Angular.AngularTree
import QG.Scalar.Scattering.Collision.Angular.PairScreen

/-! Representatives and the remaining two comparison inputs of DeflectionLaw. -/

noncomputable section
open Filter MeasureTheory
namespace QG.Scalar.Scattering
open ScalarModel

theorem orderedExponential_screens (c : Constants) (A : CollisionData) {t : ℝ} (ht : 0 < t) :
    AngularScreens (orderedExponential c A t) :=
  screen_angularSeries (screen_orderedSG c A t ht) (measurable_ordered_fibre c A t)
    (orderedSG_bound c A t ht)

/-- The unadjusted representative is fixed by the series on each fibre. -/
theorem angularExp_unique {B T : AngularKernel} (h : angularExp B T) :
    ∀ᵐ v ∂phaseTwo, ∀ᵐ u ∂phaseTwo, T v u = angularSeries B v u := by
  filter_upwards [h] with v hv
  filter_upwards [hv] with u hu
  funext i j
  exact (hu i j).tsum_eq.symm

/-- Passing from the explicit unadjusted representative to the physical
compression requires the scalar charge equation and equality of deflection
at every positive fibre on the same data. -/
theorem deflectionLaw_of_measured {c : Constants} {x : Realized c}
    (p : Packets x) (A : CollisionData)
    (hT : ∀ t > (0 : ℝ), ∃ T, MeasuredSG p t T ∧ angularHS T ∧
      deflection T t = deflection (orderedExponential c A t) t)
    (hu : ∀ z > (0 : ℝ),
      let f := fun t => deflection (orderedExponential c A t) t / (t+z/hStar)
      IntegrableOn f (Set.Ioi 0) ∧
      (A.u z)⁻¹ = z⁻¹ + A.fixedPoint⁻¹ + A.strength * ∫ t in Set.Ioi 0, f t) :
    DeflectionLaw p A := by
  choose! T h using hT
  refine ⟨orderedExponential c A, T, ?_, hu⟩
  intro t ht
  obtain ⟨hExp, hHS, _⟩ := orderedExponential_spec c A ht
  exact ⟨hExp, (h t ht).1, (h t ht).2.1, hHS, (h t ht).2.2⟩

end QG.Scalar.Scattering
