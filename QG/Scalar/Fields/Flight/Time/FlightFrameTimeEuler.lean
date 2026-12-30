import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingADM
import QG.Scalar.Fields.Flight.Corrections.FlightFrameGraphCone
import QG.Scalar.Measurements.Survey.Rim.PilotUniformRaySpray

/-! The canonical cone satisfies Euler's identity and realizes the normalized
cone symbol on an assembled isotropic slice. -/

noncomputable section

open Filter
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Canonical QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Geometry QG.Geometry.Hamiltonian
open QG.Scalar.Geometry (DensityValues)

set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem flight_frame_time_euler {g : Metric4} {s : ℝ} {y p : Space3}
    (hd : DifferentiableAt ℝ (ScalarModel.Stations.coneFrequency g s y) p) :
    ScalarModel.Stations.coneFrequency g s y p =
      ⟪p,(pilotConeVector g s y p).1⟫_ℝ := by
  let F := ScalarModel.Stations.coneFrequency g s y
  have hHom (r : ℝ) (hr : 0 < r) : F (r • p) = r * F p := by
    let h := g (s,y)
    have hQuad :
        (∑ i : Axis, ∑ j : Axis, (spatialBlock h)⁻¹ i j * (r • p) i * (r • p) j) =
          r^2 * ∑ i : Axis, ∑ j : Axis, (spatialBlock h)⁻¹ i j * p i * p j := by
      simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hShift : (∑ i : Axis, shiftOf h i * (r • p) i) = r * ∑ i : Axis, shiftOf h i * p i := by
      simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    dsimp only [F, ScalarModel.Stations.coneFrequency]
    rw [hQuad, hShift, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
    ring
  have hScale : HasDerivAt (fun r : ℝ => r • p) p 1 := by
    simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const p
  have hDF : HasDerivAt (fun r : ℝ => F (r • p)) (fderiv ℝ F p p) 1 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 1 hScale (one_smul ℝ p).symm
  have hLinear : HasDerivAt (fun r : ℝ => r * F p) (F p) 1 := by
    simpa only [one_mul] using (hasDerivAt_id' (1 : ℝ)).mul_const (F p)
  have hNear : (fun r : ℝ => F (r • p)) =ᶠ[𝓝 (1 : ℝ)] (fun r => r * F p) :=
    (eventually_gt_nhds (show (0 : ℝ) < 1 from zero_lt_one)).mono fun r hr => hHom r hr
  calc
    F p = fderiv ℝ F p p := (hLinear.congr_of_eventuallyEq hNear).unique hDF
    _ = fderiv ℝ F p (∑ i, p i • axis i) :=
      congrArg (fun w => fderiv ℝ F p w) (axis_sum p).symm
    _ = _ := by
      rw [map_sum, grazingInner_coords]
      exact Finset.sum_congr rfl fun i _ => map_smul (fderiv ℝ F p) (p i) (axis i)

theorem flight_frame_time_metric {g : Metric4} {s : ℝ} {y : Space3} (H : DensityValues)
    (hp : 0 < (1+H.lapseCorrection)/(flightFrameRoot H)^2)
    (hg : g (s,y) = assemble (1:Mat3)
      ((1+H.lapseCorrection)/(flightFrameRoot H)^2) H.shift) (p : Space3) :
    (ScalarModel.Stations.coneFrequency g s y p : ℂ) = flightFrameCone H p := by
  let N := (1+H.lapseCorrection)/(flightFrameRoot H)^2
  have hOne : (1 : Mat3).PosDef := Matrix.PosDef.one
  have hQuad : (∑ i : Axis, ∑ j : Axis, (1 : Mat3) i j * p i * p j) = ‖p‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [pow_two]
    · intro j _ h
      simp [Ne.symm h]
    · simp
  have hCone : ScalarModel.Stations.coneFrequency g s y p = N * ‖p‖ - ∑ i, H.shift i * p i := by
    unfold ScalarModel.Stations.coneFrequency
    change lapseOf (g (s,y)) * _ - _ = _
    rw [hg, Energy.lapseOf_assemble _ _ _ hOne hp, Energy.spatialBlock_assemble,
      Energy.shiftOf_assemble _ _ _ hOne, inv_one, hQuad, Real.sqrt_sq (norm_nonneg _)]
  exact congrArg (fun r : ℝ => (r : ℂ)) hCone

end QG.Scalar.Fields
