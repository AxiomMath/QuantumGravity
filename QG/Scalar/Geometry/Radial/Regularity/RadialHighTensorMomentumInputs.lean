import QG.Scalar.Geometry.Radial.Regularity.RadialHighScalarCoefficients
import QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumTransport

/-! Second stationary jets and free tensor inputs for the literal
momentum generator at a fixed high spatial order. -/

noncomputable section
open Filter MeasureTheory Set Matrix
open scoped ContDiff ENNReal Topology

namespace QG.Scalar.Geometry.Dirichlet.HighScalar
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

open private scalarOnly_tensor_fields from QG.Canonical.RadialFields
open private spatialDerivative_append_word from QG.Scalar.Geometry.MassVariation.MassRayEntranceSpatialJets
open private long_gradient_formula momentum_gradient_split from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumTransport

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

theorem aux_second_ray (hK : IsCompact K) {m : ℕ} (hm : 6 ≤ m)
    (q : AuxiliarySlot) (i j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C))
      (fun r s => partialD (partialD (auxiliarySlot (r.aux s) q) j) i) := by
  obtain ⟨B,hB,hCentre⟩ := continuation_centre_auxiliary_spatialDerivative_norms_on_compact A hK (m+2)
  obtain ⟨D,hD,hTangent⟩ := continuation_selected_tangent_high_gradient_jets A hK (m+1)
    (hm.trans m.le_succ)
  refine ⟨max B D, hB.trans (le_max_left _ _), fun r =>
    spatialDerivative (auxiliarySlot (nativeAuxiliaryIncrement r.v) q) [i,j],
      fun r => ⟨r.jet q [i,j] (by simp), ?_, ?_, ?_⟩⟩
  · dsimp only
    rw [(r.stationary hK).1]
    have hSmooth := ((A.lift r.t).2.2.2.2.2.1.regular _ (auxiliarySlot_mem _ q)).1
    refine ⟨spatial_smooth hSmooth [i,j], fun l hl x => ?_⟩
    change ‖spatialDerivative (spatialDerivative (auxiliarySlot (A.a r.t) q) [i,j]) l x‖ ≤ _
    rw [spatialDerivative_append_word]
    exact ((hCentre r.t r.ht q (l ++ [i,j]) (by simpa using hl)).1 x).trans (le_max_left _ _)
  · dsimp only
    rw [(r.stationary hK).1]
    have hSmooth := ((A.lift r.t).2.2.2.2.2.1.regular _ (auxiliarySlot_mem _ q)).1
    refine ⟨spatial_smooth hSmooth [i,j], fun l hl => ?_⟩
    change MemLp (spatialDerivative (spatialDerivative (auxiliarySlot (A.a r.t) q) [i,j]) l) 2 volume ∧
      lpNorm (spatialDerivative (spatialDerivative (auxiliarySlot (A.a r.t) q) [i,j]) l) 2 volume ≤ _
    rw [spatialDerivative_append_word]
    obtain ⟨h,hb⟩ := ((hCentre r.t r.ht q (l ++ [i,j]) (by simpa using hl)).2.2 (by simp)).1
    exact ⟨h,hb.trans (le_max_left _ _)⟩
  · have hDer q x := r.jet q [] (by simp) x
    have hSmooth := continuation_selected_tangent_smooth A r.t r.w r.hw r.v hDer q
    refine ⟨spatial_smooth hSmooth [i,j], fun l hl => ?_⟩
    rw [spatialDerivative_append_word]
    obtain ⟨h,hb⟩ := hTangent r.t r.ht r.w r.hw r.v hDer q (l ++ [i,j]) (by simp)
      (by simpa using hl)
    exact ⟨h,hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (weight_nonneg m r))⟩

private theorem zero_coefficient_jets (m : ℕ) :
    CoefficientJets m 2 (0 : Function3) := by
  refine ⟨fun _ => contDiff_const, fun l _ x => ?_⟩
  rw [spatialDerivative_zero, Pi.zero_apply, norm_zero]
  norm_num

private theorem zero_rate_jets (m : ℕ) : RateJets m 2 (0 : Function3) := by
  refine ⟨fun _ => contDiff_const, fun l _ => ?_⟩
  simp only [spatialDerivative_zero, MemLp.zero, lpNorm_zero, true_and]
  norm_num

theorem tensor_velocity_ray (m : ℕ) (i j : Axis) (l : List Axis) (hl : l.length ≤ 1) :
    RateRay m (weight m (A := A) (K := K) (C := C))
      (fun r s => spatialDerivative (velocity (r.free s) (tt i j)) l) := by
  refine ⟨2, by norm_num, fun r => spatialDerivative (velocity r.w (tt i j)) l, fun r => ⟨
    r.free_velocity_word (tt i j) l, ?_, ?_, ?_⟩⟩
  · dsimp only
    rw [r.free_zero, (scalarOnly_tensor_fields (A.lift r.t).1 i j).2, spatialDerivative_zero]
    exact zero_coefficient_jets m
  · dsimp only
    rw [r.free_zero, (scalarOnly_tensor_fields (A.lift r.t).1 i j).2, spatialDerivative_zero]
    exact zero_rate_jets m
  · refine ⟨spatial_smooth (velocity_smooth_order r.hw _) l, fun a ha => ?_⟩
    rw [spatialDerivative_append_word]
    exact radial_velocity_word_l2 (m := m+1) (a ++ l) (by simp only [List.length_append]; omega)
      r.hw (tt i j)

theorem tensor_position_ray (m : ℕ) (i j : Axis) (l : List Axis)
    (hl₀ : 0 < l.length) (hl : l.length ≤ 2) :
    RateRay m (weight m (A := A) (K := K) (C := C))
      (fun r s => spatialDerivative (position (r.free s) (tt i j)) l) := by
  refine ⟨2, by norm_num, fun r => spatialDerivative (position r.w (tt i j)) l, fun r => ⟨
    r.free_position_word (tt i j) l, ?_, ?_, ?_⟩⟩
  · dsimp only
    rw [r.free_zero, (scalarOnly_tensor_fields (A.lift r.t).1 i j).1, spatialDerivative_zero]
    exact zero_coefficient_jets m
  · dsimp only
    rw [r.free_zero, (scalarOnly_tensor_fields (A.lift r.t).1 i j).1, spatialDerivative_zero]
    exact zero_rate_jets m
  · refine ⟨spatial_smooth (position_smooth_order r.hw _) l, fun a ha => ?_⟩
    rw [spatialDerivative_append_word]
    exact radial_position_word_l2 (m := m+1) (a ++ l)
      (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega) r.hw (tt i j)

theorem metric_second_ray (hK : IsCompact K) {m : ℕ} (hm : 6 ≤ m) (k l i j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C))
      (fun r s => spatialDerivative (fun x => r.metric s x i j) [k,l]) := by
  have h := ((aux_second_ray (A := A) (C := C) hK hm (false,none) k l).scale (kr i j)).add
    ((tensor_position_ray m i j [k,l] (by simp) (by simp)).scale units.kappa)
  refine h.eventuallyEq fun r x => ?_
  filter_upwards [(r.stationary hK).2] with s hs
  exact (congrFun (r.metric_word_of_pos s [k,l] (by simp)
    (hs.regular _ (auxiliarySlot_mem _ (false,none))).1 i j) x).symm

theorem momentum_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 6 ≤ m) (i j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C)) (fun r s x => r.momentum s x i j) := by
  have hV := (tensor_velocity_ray (A := A) (K := K) (C := C) m i j [] (by simp)).scale units.kappa⁻¹
  have hY (k a : Axis) := aux_gradient_ray (A := A) (C := C) hK hC hm (false,some a) k
  have hD := (RateRay.fun_sum Finset.univ (fun k _ => hY k k)).scale (2/3 * kr i j)
  apply (((hV.add (hY i j)).add (hY j i)).sub hD).eventuallyEq
  exact fun r x => Filter.Eventually.of_forall fun s => by
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp only [SelectedScalarDirection.momentum, Fields.momentum, Matrix.of_apply,
      Energy.data, Energy.potentials, auxiliarySlot, div_eq_mul_inv, spatialDerivative, List.foldr_nil]
    ring

theorem momentum_gradient_ray (hK : IsCompact K) {m : ℕ} (hm : 6 ≤ m) (k i j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C)) (fun r s x => entryD (r.momentum s) k i j x) := by
  have hV := (tensor_velocity_ray (A := A) (K := K) (C := C) m i j [k] (by simp)).scale units.kappa⁻¹
  have hY (a b : Axis) := aux_second_ray (A := A) (C := C) hK hm (false,some a) k b
  have hL := ((hY i j).add (hY j i)).sub
    ((RateRay.fun_sum Finset.univ (fun l _ => hY l l)).scale (2/3 * kr i j))
  refine (hV.add hL).eventuallyEq fun r x => ?_
  filter_upwards [(r.stationary hK).2] with s hs
  rw [momentum_gradient_split r hs k i j x]
  let Y (l : Axis) := auxiliarySlot (r.aux s) (false,some l)
  change _ = units.kappa⁻¹ * partialD (velocity (r.free s) (tt i j)) k x +
    partialD (longitudinal Y i j) k x
  rw [long_gradient_formula Y (fun l => (hs.regular _ (auxiliarySlot_mem _ (false,some l))).1 2)]
  rfl

theorem momentum_transport_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 6 ≤ m) (i j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C))
      (fun r s x => Hamiltonian.momentumLie (r.momentum s) (r.shift s) x i j) := by
  have hN := weight_nonneg (A := A) (K := K) (C := C) m
  have hV (k : Axis) := aux_value_ray (A := A) (C := C) hK hC hm (true,some k)
  have hVD (k a : Axis) := aux_gradient_ray (A := A) (C := C) hK hC hm (true,some a) k
  have hP := momentum_ray (A := A) (C := C) hK hC hm
  exact RateRay.fun_sum Finset.univ fun k _ =>
    ((((hV k).mul_rate hN (momentum_gradient_ray hK hm k i j)).add
      ((hVD k k).mul hN (hP i j))).sub
      ((hP k j).mul hN (hVD k i))).sub
      ((hP i k).mul hN (hVD k j))

end QG.Scalar.Geometry.Dirichlet.HighScalar
