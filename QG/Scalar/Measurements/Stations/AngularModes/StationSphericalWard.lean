import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalLift
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalRay
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalDeriv
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalTangent
import QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredDiamond
import QG.Scalar.Measurements.NullFaces.Flux.FaceLocalizedWardGreen

/-! Orthogonal covariance of the original Ward variation on the signed seed patch. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory QG.Scalar.Geometry
open private energyData_add from QG.Scalar.Geometry.Normalization.LabelHessian

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {b τ d : ℝ}

private theorem sphericalRay_small (w : Label) (hs : xNorm 6 (energyData c z) < d) :
    ∀ᶠ a : ℝ in 𝓝 0, xNorm 6 (energyData c (z + a • w)) ≤ d := by
  have hc : Continuous (fun a : ℝ =>
      xNorm 6 (energyData c z) + |a| * xNorm 6 (energyData c w)) := by fun_prop
  have ht : ∀ᶠ a : ℝ in 𝓝 0,
      xNorm 6 (energyData c z) + |a| * xNorm 6 (energyData c w) < d :=
    (hc.continuousAt (x := 0)).tendsto.eventually_lt_const (by simpa using hs)
  filter_upwards [ht] with a ha
  rw [energyData_add,energyData_smul]
  have hw := Canonical.CarrierLabels.smoothLabels c w 6
  exact (xNorm_add_le (Canonical.CarrierLabels.smoothLabels c z 6) (x_smul a hw)).trans
    (by rw [xNorm_smul a hw]; exact ha.le)

/-- The same rotated label realizes the rotated amplitude and the
mixed polar components on every leaf of the given diamond. -/
def StationSphericalWard (D : Diamond e b z) : Prop :=
  ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) (w : Label), ∃ w' : Label,
    amplitude c.hbar w' = facePastRotateAmp U (amplitude c.hbar w) ∧
    ∀ a ∈ D.patch, ∀ (v : QuotientPoint) (n : Angle),
      WithLp.toLp 2 (tangentMix D (faceWardVariation D w').1 a (U n.val) v) =
        U (WithLp.toLp 2 (tangentMix D (faceWardVariation D w).1 a n.val v))

theorem stationSpherical_ward (e : Canonical.Background x) (hτ : 0 < τ) :
    ∃ d > (0:ℝ), ∀ {χ : Test} {θ : Param} {z : Label} {b : ℝ}
      (hχ : Completion χ) (hz : Seed c χ θ z), xNorm 6 (energyData c z) < d →
      ∀ P : SeedDiamondRawInputs e z τ b, StationSphericalWard (P.realize hχ hz) := by
  obtain ⟨δ,hδ,hM⟩ := stationSpherical_path e hτ
  refine ⟨δ,hδ,?_⟩
  intro χ θ z b hχ hz hs P U w
  let D := P.realize hχ hz
  obtain ⟨w',hAmp,hRay⟩ := stationSpherical_ray hχ hz U w
  refine ⟨w',hAmp,?_⟩
  intro a ha v
  have hq : DifferentiableAt ℝ D.q a :=
    (((D.chart.2.2.1 1).1).contDiffAt (D.chart.1.mem_nhds ha)).differentiableAt_one
  have ht : |(D.q a).1| ≤ τ := (abs_lt.mpr (P.date a ⟨ha.1,ha.2.1⟩)).le
  apply stationSpherical_tangent D U _ _ v a hq
  intro n
  let Y (p : Label) (u : ℝ) := e.flow (energyData c (z + u • p))
  let Z (p : Label) (m : Space3) (u : ℝ) :=
    metricPath c e.lift (Y p u) (radialMap D.q a m)
  apply stationSpherical_deriv U (Z w n.val) (Z w' (U n.val))
  filter_upwards [sphericalRay_small w hs] with u hu
  have hRad : radialMap D.q a (U n.val) = ((D.q a).1,U ((D.q a).2 • n.val)) := by
    rw [map_smul]
    rfl
  dsimp only [Z]
  rw [hRad]
  exact hM (Canonical.CarrierLabels.smoothLabels c _) (Canonical.CarrierLabels.smoothLabels c _)
    hu U (hRay u) (D.q a).1 ht ((D.q a).2 • n.val)

end QG.Scalar.Measurements.Stations
