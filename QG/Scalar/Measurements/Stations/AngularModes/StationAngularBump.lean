import QG.Scalar.Measurements.Stations.AngularModes.StationAngularCutoff
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularExtend

/-! Cartesian bumps obtained by extending station angular cutoffs by zero. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

set_option autoImplicit false

namespace StationAngularCutoff

variable {O : Disk} {p : ℕ} (T : StationAngularCutoff O p)

/-- The chart cutoff extended by zero in Cartesian coordinates. -/
def bump : Function3 := stationAngularExtend T.d T.χ

theorem bump_smooth : ContDiff ℝ ∞ T.bump :=
  stationAngularExtend_smooth T.sign T.smooth T.compact T.inside

theorem bump_region : tsupport T.bump ⊆ O.region := by
  intro x hx
  obtain ⟨q, hq, rfl⟩ := stationAngularExtend_support T.sign T.compact T.inside hx
  exact T.region q hq

theorem bump_compact : HasCompactSupport T.bump :=
  (isCompact_closedBall O.center O.radius).of_isClosed_subset (isClosed_tsupport _)
    (T.bump_region.trans Metric.ball_subset_closedBall)

theorem bump_chart {x : Space3} (hx : x ∈ tsupport T.bump) :
    0 < T.d*x 0 ∧ stationAngularCoord x ∈ tsupport T.χ := by
  obtain ⟨q, hq, rfl⟩ := stationAngularExtend_support T.sign T.compact T.inside hx
  obtain ⟨hSign, hCoord⟩ := stationAngularRay_coord T.sign (T.inside hq)
  exact ⟨hSign, hCoord.symm ▸ hq⟩

/-- The interior of the angular plateau gives a Cartesian neighborhood on which
the bump is constant. -/
theorem bump_one {z φ : ℝ} (hz : |z-T.z| < Real.pi/p) (hφ : |φ-T.φ| < Real.pi/p) :
    z ∈ Set.Ioo (-1:ℝ) 1 ∧ φ ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) ∧
    0 < T.d * stationAngularPoint T.d z φ 0 ∧
    stationAngularCoord (stationAngularPoint T.d z φ) = WithLp.toLp 2 ![1,z,φ] ∧
    T.bump =ᶠ[𝓝 (stationAngularPoint T.d z φ)] (fun _ => 1) := by
  let q : Space3 := WithLp.toLp 2 ![1,z,φ]
  let x := stationAngularPoint T.d z φ
  have hPos : 0 < Real.pi / (p : ℝ) := div_pos Real.pi_pos (by exact_mod_cast T.pos)
  have hr : |q 0 - 1| < Real.pi/p := by
    change |(1 : ℝ) - 1| < Real.pi/p
    simpa only [sub_self, abs_zero] using hPos
  have hqSupp : q ∈ tsupport T.χ := by
    apply subset_tsupport
    exact Function.mem_support.mpr ((T.plateau q hr hz hφ).trans_ne one_ne_zero)
  have hqDomain := T.inside hqSupp
  have hRay : stationAngularRay T.d q = x := by
    change (1 : ℝ) • x = x
    exact one_smul ℝ x
  have hInverse := stationAngularRay_coord T.sign hqDomain
  rw [hRay] at hInverse
  obtain ⟨hSign, hCoord⟩ := hInverse
  refine ⟨hqDomain.2.1, hqDomain.2.2, hSign, hCoord, ?_⟩
  let U : Set Space3 := {y | |y 0 - 1| < Real.pi/p ∧ |y 1 - T.z| < Real.pi/p ∧
    |y 2 - T.φ| < Real.pi/p}
  have hOpenBand (j : Fin 3) (c : ℝ) :
      IsOpen {y : Space3 | |y j - c| < Real.pi/p} :=
    isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.sub continuous_const).abs)
      continuous_const
  have hOpen : IsOpen U := (hOpenBand 0 1).inter ((hOpenBand 1 T.z).inter (hOpenBand 2 T.φ))
  have hNear : stationAngularCoord ⁻¹' U ∈ 𝓝 x :=
    (stationAngularCoord_smooth (right_ne_zero_of_mul hSign.ne')).continuousAt.preimage_mem_nhds
      (hOpen.mem_nhds (by rw [hCoord]; exact ⟨hr, hz, hφ⟩))
  have hHalfOpen : IsOpen {y : Space3 | 0 < T.d * y 0} :=
    isOpen_lt continuous_const
      (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)
  filter_upwards [hHalfOpen.mem_nhds hSign, hNear] with y hy hPlateau
  change 0 < T.d * y 0 at hy
  change stationAngularCoord y ∈ U at hPlateau
  rw [bump, stationAngularExtend, ite_eq_left hy]
  exact T.plateau _ hPlateau.1 hPlateau.2.1 hPlateau.2.2

end StationAngularCutoff


end QG.Scalar.Measurements.Stations
