import QG.Scalar.Measurements.Stations.Variation.StationMomentumLoad
import QG.Scalar.Geometry.Dirichlet.MetricTTEquation
import QG.Geometry.Constraints.Boundary

/-! Move the compact test derivative through the free transverse momentum. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel
open QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationMomentum_transverse (c : Constants) (w : Label)
    (π k : Function3) (hk : ContDiff ℝ 1 k)
    (A : Metric3) (hA : ∀ i j, Continuous (fun x => A x i j))
    (i : Axis) (f : Test) (hf : HasCompactSupport ⇑f)
    (he : (∫ x : Space3, ∑ j, partialD f j x *
          (k x * (velocity (energyData c w) (tt i j) x / c.kappa + A x i j))) =
        -(∫ x : Space3, partialD (position (energyData c w) sc) i x * (π x * f x)) / 2) :
    (∫ x : Space3, ∑ j, partialD f j x * (k x * A x i j)) =
      stationMomentumLoad c w π (partialD k) i f := by
  let B : Metric3 := fun x => Matrix.of fun p q => c.kappa⁻¹ * velocity (energyData c w) (tt p q) x
  let v : Vector3 := fun j x => B x j i
  have hB : SpatialTT B := velocity_spatialTT (QG.Canonical.CarrierLabels.smoothLabels c w) _
  have hv (j : Axis) : ContDiff ℝ 1 (v j) := hB.smooth j i
  have hvRow (j : Axis) (x : Space3) : v j x = velocity (energyData c w) (tt i j) x / c.kappa := by
    calc
      _ = B x i j := (hB.symmetric x).apply i j
      _ = _ := by simp only [B, Matrix.of_apply, div_eq_mul_inv, mul_comm]
  have hDiv (x : Space3) : divergence v x = 0 := hB.divergence i x
  let F (x : Space3) := ∑ j : Axis, (k x * partialD f j x) * v j x
  let G (x : Space3) := ∑ j : Axis, (f x * partialD k j x) * v j x
  let H (x : Space3) := ∑ j : Axis, partialD f j x * (k x * A x i j)
  have hSmooth : ContDiff ℝ 1 (f : Function3) := f.smooth 1
  have hDf (j : Axis) : HasCompactSupport (partialD f j) := hf.fderiv_apply ℝ (axis j)
  have hF : Integrable F := integrable_finsetSum _ fun j _ =>
    Continuous.integrable_of_hasCompactSupport
      ((hk.continuous.mul (partialD_continuous hSmooth j)).mul (hv j).continuous)
      (hDf j).mul_left.mul_right
  have hG (j : Axis) : Integrable (fun x => (f x * partialD k j x) * v j x) :=
    Continuous.integrable_of_hasCompactSupport
      ((f.continuous.mul (partialD_continuous hk j)).mul (hv j).continuous)
      hf.mul_right.mul_right
  have hH : Integrable H := integrable_finsetSum _ fun j _ =>
    Continuous.integrable_of_hasCompactSupport
      ((partialD_continuous hSmooth j).mul (hk.continuous.mul (hA i j)))
      (hDf j).mul_right
  have hIBP := (divergence_ibp hv (hk.mul hSmooth) hf.mul_left).2
  have hProd (x : Space3) :
      (∑ j : Axis, partialD (fun y => k y * f y) j x * v j x) = F x + G x := by
    have hDer (j : Axis) : partialD (fun y => k y * f y) j x =
        k x * partialD f j x + f x * partialD k j x :=
      partialD_mul (hk.differentiable one_ne_zero x) (f.differentiable x) j
    simp only [hDer, add_mul, Finset.sum_add_distrib, F, G]
  simp only [hDiv, mul_zero, integral_zero, hProd] at hIBP
  rw [integral_add hF (integrable_finsetSum _ fun j _ => hG j)] at hIBP
  have hZero : (∫ x, F x) = -(∫ x, G x) := by linarith only [hIBP]
  have hSplit (x : Space3) :
      (∑ j, partialD f j x *
        (k x * (velocity (energyData c w) (tt i j) x / c.kappa + A x i j))) = F x + H x := by
    simp only [F, H, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hvRow]; ring
  have hLoad : (∫ x, G x) =
      ∑ j : Axis, (∫ x : Space3, velocity (energyData c w) (tt i j) x *
        (partialD k j x * f x)) / c.kappa := by
    change (∫ x, ∑ j : Axis, (f x * partialD k j x) * v j x) = _
    rw [integral_finsetSum _ (fun j _ => hG j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_div]
    exact integral_congr_ae (.of_forall fun x => by simp only [hvRow]; ring)
  simp_rw [hSplit] at he
  rw [integral_add hF hH, hZero, hLoad] at he
  change (∫ x, H x) = _
  unfold stationMomentumLoad
  linarith only [he]

end QG.Scalar.Measurements.Stations
