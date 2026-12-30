import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerFourier
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerPhysical

/-! Identification with the registered physical scalar column. -/

noncomputable section

open QG.ScalarModel
open QG.ScalarModel.BH

namespace QG.Scalar.Laboratory

open private markerComovingArg from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerFourier
open private markerPhysicalValue markerJacobian markerLength_pos from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerPhysical

/-- The Cartesian Fourier input is the actual all-scalar coefficient of
the physical marker with the momentum dilation's Jacobian half-density. -/
theorem oneDateMarkerComoving_eq_physical (c : Constants) {a : ℝ} (ha : 0 < a)
    (ρ : ℝ) (p : OneDateMarkerCartesian) :
    oneDateMarkerComovingValue a ρ p =
      (Real.sqrt ((a * c.length)⁻¹ ^ Module.finrank ℝ OneDateMarkerCartesian) : ℂ) *
        oneDateMarkerPhysical c a ρ ((a * c.length)⁻¹ • oneDateMarkerCartesianChart p) (fun _ => sc) := by
  let s := (a * c.length)⁻¹
  have hc := markerLength_pos c
  have hs : 0 < s := inv_pos.mpr (mul_pos ha hc)
  have hScale : c.length * s = a⁻¹ := by
    dsimp [s]
    field_simp
  have hDim : Module.finrank ℝ (Shell 3) = Module.finrank ℝ OneDateMarkerCartesian :=
    oneDateMarkerCartesianChart.toLinearEquiv.finrank_eq.symm
  have hArg : c.length • (s • oneDateMarkerCartesianChart p) = markerComovingArg a p := by
    rw [smul_smul, hScale, markerComovingArg, map_smul]
  have hJ : Real.sqrt (s ^ Module.finrank ℝ OneDateMarkerCartesian) *
      Real.sqrt (markerJacobian c) = Real.sqrt (a⁻¹ ^ Module.finrank ℝ OneDateMarkerCartesian) := by
    rw [markerJacobian, hDim, ← Real.sqrt_mul (pow_nonneg hs.le _), ← mul_pow, mul_comm s, hScale]
  rw [oneDateMarkerComovingValue, oneDateMarkerPhysical, ite_eq_left rfl, markerPhysicalValue]
  change _ = (Real.sqrt (s ^ Module.finrank ℝ OneDateMarkerCartesian) : ℂ) *
    ((Real.sqrt (markerJacobian c) *
      oneDateMarkerWave a (oneDateMarkerEnvelope ρ) (c.length • (s • oneDateMarkerCartesianChart p)) : ℝ) : ℂ)
  rw [hArg, ← Complex.ofReal_mul, ← mul_assoc, hJ]

end QG.Scalar.Laboratory
