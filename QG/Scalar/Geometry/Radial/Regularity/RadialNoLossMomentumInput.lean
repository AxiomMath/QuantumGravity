import QG.Scalar.Geometry.Radial.Regularity.RadialNoLossCoefficients
import QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumTransport

/-! The native ADM momentum at the same order as the energy norm. -/

noncomputable section
open Filter MeasureTheory Set Matrix
open scoped ContDiff ENNReal Topology

namespace QG.Scalar.Geometry.Dirichlet.HighScalar.NoLoss
open QG.Scalar.Geometry.Dirichlet.HighScalar (CoefficientRay RateRay CoefficientJets RateJets ValueJets coefficient_det negative_power_jet_price)
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

open private scalarOnly_tensor_fields from QG.Canonical.RadialFields
open private spatialDerivative_append_word from QG.Scalar.Geometry.MassVariation.MassRayEntranceSpatialJets
open private long_gradient_formula momentum_gradient_split from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumTransport

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

private theorem zero_coefficient_jets (m : ℕ) :
    CoefficientJets m 2 (0 : Function3) := by
  refine ⟨fun _ => contDiff_const, fun l _ x => ?_⟩
  rw [spatialDerivative_zero, Pi.zero_apply, norm_zero]
  norm_num

private theorem zero_rate_jets (m : ℕ) : RateJets m 2 (0 : Function3) := by
  refine ⟨fun _ => contDiff_const, fun l _ => ?_⟩
  simp only [spatialDerivative_zero, MemLp.zero, lpNorm_zero, true_and]
  norm_num

theorem tensor_velocity_ray (m : ℕ) (i j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C))
      (fun r s => velocity (r.free s) (tt i j)) := by
  refine ⟨2, by norm_num, fun r => velocity r.w (tt i j), fun r => ⟨
    r.free_velocity_word (tt i j) [], ?_, ?_, ?_⟩⟩
  · dsimp only
    rw [r.free_zero, (scalarOnly_tensor_fields (A.lift r.t).1 i j).2]
    exact zero_coefficient_jets m
  · dsimp only
    rw [r.free_zero, (scalarOnly_tensor_fields (A.lift r.t).1 i j).2]
    exact zero_rate_jets m
  · refine ⟨velocity_smooth_order r.hw _, fun a ha => radial_velocity_word_l2 a ha r.hw (tt i j)⟩

theorem momentum_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 6 ≤ m) (i j : Axis) :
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

end QG.Scalar.Geometry.Dirichlet.HighScalar.NoLoss
