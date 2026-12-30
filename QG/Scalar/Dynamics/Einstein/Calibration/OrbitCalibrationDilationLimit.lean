import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationDilation
import QG.Scalar.Geometry.Radial.Mesh.RadialNativeMesh

/-! Joint strong convergence under positive changes of scale and strong
changes of the transverse amplitude. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields

set_option autoImplicit false

local notation "E" => (screenSpace : Type)

/-- Positive scales act strongly continuously on each fixed screen vector. -/
theorem orbit_dilate_continuous (x : E) :
    Continuous (fun B : Ioi (0 : ℝ) => orbitDilate B.property x) :=
  (Geometry.ampLp_dilate_continuous (screen_valid x)).subtype_mk _

attribute [local irreducible] orbitDilate

/-- Strong convergence of both inputs implies strong convergence of the
dilated vectors in the same Fourier Lebesgue norm. -/
theorem orbit_dilate_tendsto {ι : Type*} {l : Filter ι} {B : ι → ℝ} {B₀ : ℝ}
    (hB : ∀ i, 0 < B i) (hB₀ : 0 < B₀) {x : ι → E} {x₀ : E}
    (hScale : Tendsto B l (𝓝 B₀)) (hInput : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun i => orbitDilate (hB i) (x i)) l (𝓝 (orbitDilate hB₀ x₀)) := by
  have hPositive : Tendsto (fun i => (⟨B i, hB i⟩ : Ioi (0 : ℝ))) l
      (𝓝 ⟨B₀, hB₀⟩) := tendsto_subtype_rng.mpr hScale
  have hFixed : Tendsto (fun i => orbitDilate (hB i) x₀) l
      (𝓝 (orbitDilate hB₀ x₀)) :=
    (orbit_dilate_continuous x₀).continuousAt.tendsto.comp hPositive
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hNear := Metric.tendsto_nhds.mp hInput (ε / 2) (half_pos hε)
  have hFixedNear := Metric.tendsto_nhds.mp hFixed (ε / 2) (half_pos hε)
  filter_upwards [hNear, hFixedNear] with i hi hfi
  have hDistance : dist (orbitDilate (hB i) (x i)) (orbitDilate (hB i) x₀) =
      dist (x i) x₀ := (orbitDilate (hB i)).isometry.dist_eq _ _
  have hTriangle := dist_triangle (orbitDilate (hB i) (x i)) (orbitDilate (hB i) x₀)
    (orbitDilate hB₀ x₀)
  rw [hDistance] at hTriangle
  exact hTriangle.trans_lt ((add_lt_add hi hfi).trans_eq (add_halves ε))

end QG.Scalar.Dynamics.Einstein
