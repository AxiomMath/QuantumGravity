import QG.Scalar.Geometry.Radial.Regularity.RadialNoLossMomentumInput
import QG.Scalar.Geometry.Radial.Regularity.RadialOrderThreeCoefficients
import QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumTransport

/-! The native ADM momentum at the same order as the energy norm. -/

noncomputable section
open Filter MeasureTheory Set Matrix
open scoped ContDiff ENNReal Topology

namespace QG.Scalar.Geometry.Dirichlet.HighScalar.OrderThree
open QG.Scalar.Geometry.Dirichlet.HighScalar (CoefficientRay RateRay CoefficientJets RateJets ValueJets coefficient_det negative_power_jet_price)
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

open private scalarOnly_tensor_fields from QG.Canonical.RadialFields
open private spatialDerivative_append_word from QG.Scalar.Geometry.MassVariation.MassRayEntranceSpatialJets
open private long_gradient_formula momentum_gradient_split from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumTransport

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

export HighScalar.NoLoss (tensor_velocity_ray)

theorem momentum_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (i j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C)) (fun r s x => r.momentum s x i j) := by
  have hV := (tensor_velocity_ray (A := A) (K := K) (C := C) m i j).scale units.kappa⁻¹
  have hY (k a : Axis) := aux_gradient_ray (A := A) (C := C) hK hC hm (false,some a) k
  have hD := (RateRay.fun_sum Finset.univ (fun k _ => hY k k)).scale (2/3 * kr i j)
  apply (((hV.add (hY i j)).add (hY j i)).sub hD).eventuallyEq
  exact fun r x => Filter.Eventually.of_forall fun s => by
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp only [SelectedScalarDirection.momentum, Fields.momentum, Matrix.of_apply,
      Energy.data, Energy.potentials, auxiliarySlot, div_eq_mul_inv]
    ring

end QG.Scalar.Geometry.Dirichlet.HighScalar.OrderThree
