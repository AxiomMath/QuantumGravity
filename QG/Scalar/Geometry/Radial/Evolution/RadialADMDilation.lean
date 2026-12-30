import QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation

/-! Change of length in the full-space radial ADM integral. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Geometry
open ScalarModel QG.Geometry
open QG.Canonical.BH.FractionSymbol (mass)
open private partialD_dilation from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation

private theorem laplacian_dilation (b : ℝ) (f : Function3) (x : Space3) :
    grad2 (fun z => f (b • z)) x = b ^ 2 * grad2 f (b • x) := by
  unfold grad2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [partialD_dilation]
  have h : (fun z : Space3 => b * partialD f i (b • z)) =
      (fun z : Space3 => (b • partialD f i) (b • z)) := rfl
  rw [h, congrFun (partialD_dilation b (b • partialD f i) i)]
  change b * partialD (fun z => b * partialD f i z) i (b • x) = _
  rw [congrFun (partialD_scale b (partialD f i) i)]
  ring

/-- For a positive physical length scale `L`, the conformal factor after
rescaling the radial coordinate has ADM mass `L` times the old mass.
The integral and scaling are on the original Lebesgue three-space. -/
theorem radialADM_dilation {L : ℝ} (hL : 0 < L) (ψ : ℝ → ℝ) :
    mass (fun r => ψ (L⁻¹ * r)) = L * mass ψ := by
  let f (x : Space3) := ψ ‖x‖
  have hfun : (fun x : Space3 => ψ (L⁻¹ * ‖x‖)) = fun x => f (L⁻¹ • x) := by
    funext x
    simp only [f, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
  simp only [mass, hfun,laplacian_dilation]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume (grad2 f) L⁻¹
    (hR := inv_nonneg.mpr hL.le),finrank_euclideanSpace_fin,smul_eq_mul]
  simp only [inv_pow,inv_inv]
  field_simp [hL.ne']
  rfl

end QG.Scalar.Geometry
