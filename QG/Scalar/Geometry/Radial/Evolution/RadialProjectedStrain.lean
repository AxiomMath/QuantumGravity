import QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalTTProjection
import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedShiftScreen
import QG.Scalar.Geometry.Dirichlet.SpatialTT

/-! The constant conformal part of the differentiated native shift strain
vanishes under the actual physical projection. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet.SelectedScalarDirection

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Scalar.Fields
open private realInverseAngular from QG.Scalar.Geometry.Dirichlet.Plancherel

set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
    {A : Canonical.BH.Continuation g J} {K : Set ℝ}

/-- The undifferentiated coefficient's constant end times the selected
shift strain, with one Cartesian derivative, is killed in physical
Lebesgue L². This holds for the very same strain and spectral
representatives that occur in the compact-date commutator price. -/
theorem constant_tangent_strain_projection_zero (r : SelectedScalarDirection A K C)
    {Y : Space3 → Axis → ℂ} (a : Axis)
    (H : ∀ i j, SpatialLpJets 2 6 (r.tangentShiftStrain i j))
    (hStrain : ∀ i j, (fun k => radialNativeShiftStrain Y k (tt i j)) =ᵐ[volume]
      slotFourier (r.tangentShiftStrain i j) (H i j).value) :
    spatialTT.starProjection (spatialTensorL2
      (fun x => Matrix.of fun i j => partialD (r.tangentShiftStrain i j) a x)
      (fun i j => ((H i j).diff a).value)) = 0 := by
  let U : TensorL2 := spatialTensorL2
    (fun x => Matrix.of fun i j => partialD (r.tangentShiftStrain i j) a x)
    (fun i j => ((H i j).diff a).value)
  let v : Amp := fun k b => derivWeight a (fun l => radialNativeShiftStrain Y l b) k
  have hv (i j : Axis) : (fun k => v k (tt i j)) =ᵐ[volume] ⇑(angularFourierL2 (U (i,j))) := by
    filter_upwards [hStrain i j, angularFourierL2_partialD ((H i j).lower (by decide : 1 ≤ 6)) a]
      with k hk hd
    change (k a : ℂ) * Complex.I * radialNativeShiftStrain Y k (tt i j) =
      angularFourierL2 (((H i j).diff a).value.toLp _) k
    rw [hd, hk, mul_comm (k a : ℂ) Complex.I]
  have hz : ∀ᵐ k ∂volume, v k sc = 0 := .of_forall fun k => by
    simp [v, derivWeight, radialNativeShiftStrain, sc]
  obtain ⟨h, hEq⟩ := radial_physical_tt_projection U hv hz
  have hScreen (b : Component) (k : Space3) : radialMeshFibreProjection k (v k) b = 0 := by
    change (∑ c, ((k a : ℂ) * Complex.I * radialNativeShiftStrain Y k c) *
      QG.Boson.TensorTests.screenCoordinate c k b) = 0
    simp_rw [mul_assoc, ← Finset.mul_sum, ← mul_assoc (↑(k a) : ℂ) Complex.I]
    change (k a : ℂ) * Complex.I * radialMeshFibreProjection k (radialNativeShiftStrain Y k) b = 0
    rw [radial_screen_native_shift_strain, mul_zero]
  change spatialTT.starProjection U = 0
  ext ⟨i,j⟩ : 1
  rw [hEq i j]
  have he : (h i j).toLp _ = (0 : FourierLp) := by
    apply Lp.ext
    filter_upwards [(h i j).coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume : Measure Space3)] with k hk hk₀
    rw [hk, hk₀, hScreen, Pi.zero_apply]
  rw [he, map_zero]
  rfl

end QG.Scalar.Geometry.Dirichlet.SelectedScalarDirection
