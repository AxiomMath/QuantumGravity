import QG.Scalar.Geometry.Radial.Regularity.RadialHighTensorMomentumInputs
import QG.Scalar.Geometry.Radial.Evolution.RadialTensorMetricPrices
import QG.Scalar.Geometry.Radial.Evolution.RadialAffinePhaseRate

/-! Higher ordered spatial derivatives of the selected tensor configuration rate. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.Dirichlet.HighScalar

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open private normalCoeff normal_metric_eq normal_differentiability normal_coeff_gradient
  sum_product_deriv from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMetricNormal
open private metricLie_gradient from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMetricShift
open private tensor_metric_gradient_split from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMetricPrices
open private Y from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumTransport

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

private theorem tensor_normal_coefficient_ray (hK : IsCompact K) (hC : 0 ≤ C)
    {m : ℕ} (hm : 6 ≤ m) (i j k l : Axis) :
    CoefficientRay m (weight m (A := A) (K := K) (C := C))
      (fun r s => normalCoeff r s i j k l) := by
  have hH := metric_ray (A := A) (C := C) hK hC hm
  have hA := (hH i k).mul (weight_nonneg m) (hH l j)
  have hB := ((hH i j).mul (weight_nonneg m) (hH k l)).scale (-1/2)
  refine (((time_coeff_ray hK hC hm).mul (weight_nonneg m) (hA.add hB)).scale
    (2 * units.gamma / units.kappa)).eventuallyEq fun r x => Eventually.of_forall fun s => ?_
  change _ = (2 * units.gamma / units.kappa) * (r.scalarTimeCoeff s x *
    (r.metric s x i k * r.metric s x l j - (1/2) * (r.metric s x i j * r.metric s x k l)))
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

private theorem tensor_normal_coefficient_gradient_ray (hK : IsCompact K) (hC : 0 ≤ C)
    {m : ℕ} (hm : 6 ≤ m) (a i j k l : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C))
      (fun r s => partialD (normalCoeff r s i j k l) a) := by
  have hH := metric_ray (A := A) (C := C) hK hC hm
  have hD := metric_gradient_ray (A := A) (C := C) hK hC hm a
  have hW := time_coeff_ray (A := A) (C := C) hK hC hm
  have hWd := time_coeff_gradient_ray (A := A) (C := C) hK hC hm a
  have hN := weight_nonneg (A := A) (K := K) (C := C) m
  have h₁ := hWd.mul_coefficient hN (((hH i k).mul hN (hH l j)).add
    (((hH i j).mul hN (hH k l)).scale (-1/2)))
  have h₂ b c d e := ((hD b c).mul_coefficient hN (hH d e)).add
    ((hH b c).mul_rate hN (hD d e))
  refine ((h₁.add (hW.mul_rate hN ((h₂ i k l j).sub
    ((h₂ i j k l).scale (1/2))))).scale (2 * units.gamma / units.kappa)).eventuallyEq
      fun r x => ?_
  filter_upwards [(r.stationary hK).2] with s hs
  rw [normal_coeff_gradient r hs a i j k l x]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, matD_apply, entryD]
  ring

private theorem tensor_normal_gradient_ray (hK : IsCompact K) (hC : 0 ≤ C)
    {m : ℕ} (hm : 6 ≤ m) (a i j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C)) (fun r s =>
      partialD (fun y => units.kappa⁻¹ *
        (r.lapse s y * Hamiltonian.speed units.gamma (r.metric s y) (r.momentum s y) i j)) a) := by
  have hCo := tensor_normal_coefficient_ray (A := A) (C := C) hK hC hm i j
  have hCoD := tensor_normal_coefficient_gradient_ray (A := A) (C := C) hK hC hm a i j
  have hP := momentum_ray (A := A) (C := C) hK hC hm
  have hPD := momentum_gradient_ray (A := A) (C := C) hK hm a
  have hN := weight_nonneg (A := A) (K := K) (C := C) m
  have h := RateRay.fun_sum Finset.univ fun k _ => RateRay.fun_sum Finset.univ fun l _ =>
    ((hCoD k l).mul hN (hP k l)).add ((hCo k l).mul_rate hN (hPD k l))
  refine h.eventuallyEq fun r x => ?_
  filter_upwards [(r.stationary hK).2] with s hs
  obtain ⟨hW,hM⟩ := normal_differentiability r hs x
  have hF (k l : Axis) : DifferentiableAt ℝ (normalCoeff r s i j k l) x :=
    (hW.mul (((hM i k).mul (hM l j)).sub (((hM i j).mul (hM k l)).const_mul _))).const_mul _
  have hY k := (hs.regular _ (auxiliarySlot_mem _ (false,some k))).1 2
  have hG (k l : Axis) : DifferentiableAt ℝ (fun y => r.momentum s y k l) x := by
    rw [show (fun y => r.momentum s y k l) = (units.kappa⁻¹ • velocity (r.free s) (tt k l)) +
        longitudinal (Y r s) k l from funext fun y => by
      simp only [SelectedScalarDirection.momentum, Fields.momentum, Matrix.of_apply,
        Energy.data, Energy.potentials, longitudinal, divergence, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, div_eq_mul_inv, Y]
      ring]
    have hπ := (velocity_smooth_order (r.free_smooth s) (tt k l) 1).differentiable one_ne_zero x
    exact (hπ.const_smul _).add (longitudinal_diff hY k l x)
  simp_rw [normal_metric_eq r s i j]
  exact (sum_product_deriv hF hG a).symm

private theorem tensor_shift_gradient_ray (hK : IsCompact K) (hC : 0 ≤ C)
    {m : ℕ} (hm : 6 ≤ m) (a i j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C)) (fun r s =>
      partialD (fun y => Hamiltonian.metricLie (r.metric s) (r.shift s) y i j) a) := by
  have hV k := aux_value_ray (A := A) (C := C) hK hC hm (true,some k)
  have hVd b k := aux_gradient_ray (A := A) (C := C) hK hC hm (true,some k) b
  have hVdd b k := aux_second_ray (A := A) (C := C) hK hm (true,some k) a b
  have hM := metric_ray (A := A) (C := C) hK hC hm
  have hMd := metric_gradient_ray (A := A) (C := C) hK hC hm
  have hN := weight_nonneg (A := A) (K := K) (C := C) m
  have h := RateRay.fun_sum Finset.univ fun k _ =>
    ((((((hVd a k).mul hN (hMd k i j)).add
      ((hV k).mul_rate hN (metric_second_ray hK hm a k i j))).add
      ((hMd a k j).mul hN (hVd i k))).add
      ((hM k j).mul_rate hN (hVdd i k))).add
      ((hMd a i k).mul hN (hVd j k))).add ((hM i k).mul_rate hN (hVdd j k))
  refine h.eventuallyEq fun r x => ?_
  filter_upwards [(r.stationary hK).2, r.metric_smooth_near hK] with s hs hSmooth
  exact (metricLie_gradient r hs (hSmooth 2) a i j x).symm

/-- The native tensor gradients on the selected chart before spatial TT projection. -/
private theorem tensor_metric_gradient_jet_ray (hK : IsCompact K) (hC : 0 ≤ C)
    {m : ℕ} (hm : 6 ≤ m) (a i j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C)) (fun r s =>
      partialD (fun y => units.kappa⁻¹ * (r.gen s y).metric i j) a) := by
  refine ((tensor_normal_gradient_ray hK hC hm a i j).add
    ((tensor_shift_gradient_ray hK hC hm a i j).scale units.kappa⁻¹)).eventuallyEq fun r x => ?_
  filter_upwards [tensor_metric_gradient_split hK r a i j x] with s hs
  exact hs.symm

theorem radial_affine_tensor_metric_gradient_jet_price (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) {m : ℕ} (hm : 6 ≤ m) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ K, ∀ w, SmoothEnergy w → ∀ a i j : Axis,
      ∃ S : Function3, SpatialLpJets 2 m S ∧
      (∀ x, HasDerivAt (fun s => partialD (fun y => units.kappa⁻¹ *
        (radialAffineGenerator A t w s y).metric i j) a x) (S x) 0) ∧
      ∀ l : List Axis, l.length ≤ m →
        lpNorm (spatialDerivative S l) 2 volume ≤ B * xNorm (m+1) w := by
  obtain ⟨C,hC,hDir⟩ := radial_selected_direction_on_compact A hK
  choose B hB S hS using fun a i j => tensor_metric_gradient_jet_ray
    (A := A) (C := C) hK hC hm a i j
  let D : ℝ := ∑ q : Axis × Axis × Axis, B q.1 q.2.1 q.2.2
  have hD : 0 ≤ D := Finset.sum_nonneg fun q _ => hB q.1 q.2.1 q.2.2
  refine ⟨D,hD,fun t ht w hw a i j => ?_⟩
  obtain ⟨r,hr,hw'⟩ := hDir t ht w hw
  have h := hS a i j r
  have hb : B a i j ≤ D := Finset.single_le_sum
    (f := fun q : Axis × Axis × Axis => B q.1 q.2.1 q.2.2)
    (fun q _ => hB q.1 q.2.1 q.2.2) (Finset.mem_univ (a,i,j))
  refine ⟨S a i j r,⟨h.2.2.2.smooth,fun l hl => (h.2.2.2.bound l hl).1⟩,?_,
    fun l hl => ?_⟩
  · intro x
    rw [← hr, ← hw']
    exact h.1 x
  · rw [← hw']
    exact (h.2.2.2.bound l hl).2.trans (mul_le_mul_of_nonneg_right hb (weight_nonneg m r))

end QG.Scalar.Geometry.Dirichlet.HighScalar
