import QG.Scalar.Measurements.Stations.AngularModes.StationAngularRotation
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularTile

/-! Extension by zero from a signed angular chart. -/

open Filter Set QG.ScalarModel
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Transport a chart potential to the signed half-space and set it to zero elsewhere. -/
noncomputable def stationAngularExtend (d : ℝ) (f : Function3) : Function3 := fun x =>
  if 0 < d*x 0 then f (stationAngularCoord x) else 0

/-- The extended support is contained in the ray image of the chart support. -/
theorem stationAngularExtend_support {d : ℝ} (hd : d^2=1) {f : Function3}
    (hc : HasCompactSupport f) (hi : tsupport f ⊆ stationAngularDomain) :
    tsupport (stationAngularExtend d f) ⊆ stationAngularRay d '' tsupport f := by
  have hRay : ContinuousOn (stationAngularRay d) stationAngularDomain :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.smul
      ((stationAngularPoint_continuous d).comp
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).prodMk
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))).continuousOn
  refine closure_minimal ?_ (hc.image_of_continuousOn (hRay.mono hi)).isClosed
  intro x hx
  by_cases hSign : 0 < d*x 0
  · refine ⟨stationAngularCoord x, subset_closure ?_, (stationAngularCoord_ray hd hSign).2⟩
    change f (stationAngularCoord x) ≠ 0
    change stationAngularExtend d f x ≠ 0 at hx
    simpa only [stationAngularExtend, ite_eq_left hSign] using hx
  · exact (hx (by simp only [stationAngularExtend, ite_eq_right hSign])).elim

/-- Compact support inside the chart makes the extension smooth on the entire space. -/
theorem stationAngularExtend_smooth {d : ℝ} (hd : d^2=1) {f : Function3}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hi : tsupport f ⊆ stationAngularDomain) :
    ContDiff ℝ ∞ (stationAngularExtend d f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hSign : 0 < d*x 0
  · have hx : x 0 ≠ 0 := right_ne_zero_of_mul hSign.ne'
    have hOpen : IsOpen {y : Space3 | 0 < d*y 0} :=
      isOpen_lt continuous_const
        (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)
    apply (hf.contDiffAt.comp x (stationAngularCoord_smooth hx)).congr_of_eventuallyEq
    filter_upwards [hOpen.mem_nhds hSign] with y hy
    change 0 < d*y 0 at hy
    simp only [stationAngularExtend, ite_eq_left hy, Function.comp_apply]
  · have hOutside : x ∉ tsupport (stationAngularExtend d f) := by
      intro hx
      obtain ⟨q, hq, rfl⟩ := stationAngularExtend_support hd hc hi hx
      exact hSign (stationAngularRay_coord hd (hi hq)).1
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hOutside)

/-- Pulling the extension back along an admissible ray recovers the chart potential. -/
theorem stationAngularExtend_ray {d : ℝ} (hd : d^2=1) (f : Function3)
    {q : Space3} (hq : q ∈ stationAngularDomain) :
    stationAngularExtend d f (stationAngularRay d q) = f q := by
  obtain ⟨hSign, hCoord⟩ := stationAngularRay_coord hd hq
  rw [stationAngularExtend, ite_eq_left hSign, hCoord]

end QG.Scalar.Measurements.Stations
