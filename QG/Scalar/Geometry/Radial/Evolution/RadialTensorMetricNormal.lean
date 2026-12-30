import QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumTransport

/-! The gradient of the normal ADM metric rate on the selected tangent.
The frozen free-momentum coefficient is the tensor energy weight. -/

noncomputable section
open Filter Matrix Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open private partialD_product from QG.Scalar.Geometry.Radial.Evolution.RadialScalarGeneratorRemainder
open private Y long_gradient_ray momentum_gradient_split from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumTransport
open private scalarOnly_tensor_fields from QG.Canonical.RadialFields
open private det_smooth from QG.Scalar.Geometry.Spacetime.MetricSecondJetLimit

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

private theorem sum_product_deriv {F G : Axis → Axis → Function3} {x : Space3}
    (hF : ∀ k l, DifferentiableAt ℝ (F k l) x)
    (hG : ∀ k l, DifferentiableAt ℝ (G k l) x) (a : Axis) :
    partialD (fun y => ∑ k, ∑ l, (F k l * G k l) y) a x =
      ∑ k, ∑ l, (partialD (F k l) a x * G k l x + F k l x * partialD (G k l) a x) := by
  rw [partialD_sum Finset.univ (fun k _ => DifferentiableAt.fun_sum
    fun l _ => (hF k l).mul (hG k l))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [partialD_sum Finset.univ (fun l _ => (hF k l).mul (hG k l))]
  exact Finset.sum_congr rfl fun l _ => partialD_product (hF k l) (hG k l) a

namespace SelectedScalarDirection

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

private abbrev normalCoeff (r : SelectedScalarDirection A K C) (s : ℝ)
    (i j k l : Axis) (x : Space3) :=
  (2 * units.gamma / units.kappa) * (r.scalarTimeCoeff s x *
    (r.metric s x i k * r.metric s x l j - (1 / 2) * (r.metric s x i j * r.metric s x k l)))

private theorem normal_coeff_ray (hK : IsCompact K) (hC : 0 ≤ C) (i j k l : Axis) :
    CoefficientRay (weight (A := A) (K := K) (C := C)) (fun r s => r.normalCoeff s i j k l) := by
  have hH := metric_ray (A := A) (C := C) hK hC
  exact ((time_coeff_ray hK hC).mul weight_nonneg
    (((hH i k).mul weight_nonneg (hH l j)).sub
      (((hH i j).mul weight_nonneg (hH k l)).scale (1/2)))).scale _

private theorem normal_differentiability (r : SelectedScalarDirection A K C) {s : ℝ}
    (hs : Energy.Stationary units (r.free s) 0 (r.aux s)) (x : Space3) :
    DifferentiableAt ℝ (r.scalarTimeCoeff s) x ∧
    ∀ i j, DifferentiableAt ℝ (fun y => r.metric s y i j) x := by
  have hr := Energy.regularPoint_of_stationary hs (r.free_smooth s)
  have hM : MatSmooth 1 (r.metric s) := fun i j => (hr.metric i j).of_le (by norm_num)
  have hD := (hr.positive x).det_pos
  exact ⟨((contDiff_const.add hr.n).differentiable one_ne_zero x).mul
    ((((det_smooth hM).differentiable one_ne_zero x).sqrt hD.ne').inv (Real.sqrt_pos.mpr hD).ne'),
    fun i j => (hM i j).differentiable one_ne_zero x⟩

private theorem normal_coeff_gradient (r : SelectedScalarDirection A K C) {s : ℝ}
    (hs : Energy.Stationary units (r.free s) 0 (r.aux s)) (a i j k l : Axis) (x : Space3) :
    partialD (r.normalCoeff s i j k l) a x =
      (2 * units.gamma / units.kappa) *
        (partialD (r.scalarTimeCoeff s) a x *
          (r.metric s x i k * r.metric s x l j - (1/2) * (r.metric s x i j * r.metric s x k l)) +
         r.scalarTimeCoeff s x *
          ((entryD (r.metric s) a i k x * r.metric s x l j +
            r.metric s x i k * entryD (r.metric s) a l j x) -
            (1/2) * (entryD (r.metric s) a i j x * r.metric s x k l +
              r.metric s x i j * entryD (r.metric s) a k l x))) := by
  obtain ⟨hW,hM⟩ := r.normal_differentiability hs x
  let H (i j : Axis) : Function3 := fun y => r.metric s y i j
  let G : Function3 := H i k * H l j - (1/2 : ℝ) • (H i j * H k l)
  have hA : DifferentiableAt ℝ (H i k * H l j) x := (hM i k).mul (hM l j)
  have hB : DifferentiableAt ℝ ((1/2 : ℝ) • (H i j * H k l)) x :=
    ((hM i j).mul (hM k l)).const_smul _
  have hh : DifferentiableAt ℝ G x := hA.sub hB
  have hd : partialD G a x = partialD (H i k * H l j) a x -
      (1/2) * partialD (H i j * H k l) a x := by
    change (fderiv ℝ ((H i k * H l j) - (1/2 : ℝ) • (H i j * H k l)) x) (axis a) = _
    rw [fderiv_sub hA hB, _root_.sub_apply, fderiv_const_smul_field]
    rfl
  change partialD (fun y => (2 * units.gamma / units.kappa) * (r.scalarTimeCoeff s * G) y) a x = _
  rw [partialD_scale]
  change (2 * units.gamma / units.kappa) * partialD (r.scalarTimeCoeff s * G) a x = _
  rw [partialD_product hW hh, hd, partialD_product (hM i k) (hM l j),
    partialD_product (hM i j) (hM k l)]
  simp only [G, H, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, entryD]

private theorem normal_coeff_gradient_ray (hK : IsCompact K) (hC : 0 ≤ C) (a i j k l : Axis) :
    RateRay (weight (A := A) (K := K) (C := C)) (fun r s => partialD (r.normalCoeff s i j k l) a) := by
  have hH := metric_ray (A := A) (C := C) hK hC
  have hD := metric_gradient_ray (A := A) (C := C) hK hC a
  have hW := time_coeff_ray (A := A) (C := C) hK hC
  have hWd := time_coeff_gradient_ray (A := A) (C := C) hK hC a
  have h₁ := hWd.mul_coefficient weight_nonneg (((hH i k).mul weight_nonneg (hH l j)).sub
    (((hH i j).mul weight_nonneg (hH k l)).scale (1/2)))
  have h₂ a b c d := ((hD a b).mul_coefficient weight_nonneg (hH c d)).add
    ((hH a b).mul_rate weight_nonneg (hD c d))
  refine ((h₁.add (hW.mul_rate weight_nonneg ((h₂ i k l j).sub
    ((h₂ i j k l).scale (1/2))))).scale (2 * units.gamma / units.kappa)).eventuallyEq
      fun r x => ?_
  filter_upwards [(r.stationary hK).2] with s hs
  simpa only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, matD_apply, entryD] using
    (r.normal_coeff_gradient hs a i j k l x).symm

private theorem normal_coeff_zero (hK : IsCompact K) (r : SelectedScalarDirection A K C)
    (i j k l : Axis) (x : Space3) :
    r.normalCoeff 0 i j k l x * units.kappa⁻¹ =
      radialPrincipalWeight A r.t x (tt i j) none *
        (kr i k * kr l j - (1/2) * kr i j * kr k l) := by
  unfold normalCoeff scalarTimeCoeff
  rw [r.metric_zero hK x]
  have hV : Real.sqrt (r.frozenConformal x • (1 : Mat3)).det = conf (A.D r.t) ‖x‖ ^ 6 := by
    rw [← r.metric_zero hK x, r.volume_zero hK]
  rw [hV, r.frozenConformal_eq]
  have hN : r.lapse 0 x = 1 + (A.a r.t).2.1 x :=
    congrArg (fun u : Aux => 1 + u.2.1 x) (r.stationary hK).1
  rw [hN]
  change _ = ((1 + (A.a r.t).2.1 x) * conf (A.D r.t) ‖x‖ ^ 2) *
    (kr i k * kr l j - (1/2) * kr i j * kr k l)
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, kr]
  have hψ : conf (A.D r.t) ‖x‖ ≠ 0 :=
    (zero_lt_one.trans_le (regularSolve_conformal_ge_one
      (regularSolve_toAmp_of_represents (A.lift r.t)) x)).ne'
  field_simp [hψ, (kappa_pos units).ne']
  rw [kappa_sq]

private theorem normal_metric_eq (r : SelectedScalarDirection A K C) (s : ℝ) (i j : Axis)
    (x : Space3) :
    units.kappa⁻¹ * (r.lapse s x * Hamiltonian.speed units.gamma (r.metric s x) (r.momentum s x) i j) =
      ∑ k, ∑ l, r.normalCoeff s i j k l x * r.momentum s x k l := by
  let H := r.metric s x
  let P := r.momentum s x
  have hMat : (H * P * H) i j = ∑ k, ∑ l, H i k * H l j * P k l := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  change units.kappa⁻¹ * (r.lapse s x *
    ((2 * units.gamma / Real.sqrt H.det) * ((H * P * H) i j - (dot3 H P / 2) * H i j))) = _
  rw [hMat]
  simp only [normalCoeff, scalarTimeCoeff, dot3, div_eq_mul_inv]
  change _ = ∑ k, ∑ l, 2 * units.gamma * units.kappa⁻¹ *
    (r.lapse s x * (Real.sqrt H.det)⁻¹ *
      (H i k * H l j - (1/2) * (H i j * H k l))) * P k l
  rw [show 2 * units.gamma * (Real.sqrt H.det)⁻¹ = (2 * units.gamma) * (Real.sqrt H.det)⁻¹ from rfl]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem tensor_metric_normal_remainder (hK : IsCompact K) (hC : 0 ≤ C) (a i j : Axis) :
    RateRay (weight (A := A) (K := K) (C := C)) (fun r s x =>
      partialD (fun y => units.kappa⁻¹ *
        (r.lapse s y * Hamiltonian.speed units.gamma (r.metric s y) (r.momentum s y) i j)) a x -
      radialPrincipalWeight A r.t x (tt i j) none * partialD (velocity (r.free s) (tt i j)) a x) := by
  have hco := normal_coeff_ray (A := A) (C := C) hK hC i j
  have hCd := normal_coeff_gradient_ray (A := A) (C := C) hK hC a i j
  have hP := momentum_ray (A := A) (C := C) hK hC
  have hBase (k l : Axis) : BaseRate (fun (r : SelectedScalarDirection A K C) s =>
      partialD (velocity (r.free s) (tt k l)) a) := by
    refine (RateRay.zero (N := weight)).base.atZero fun r => ?_
    simp only [r.free_zero,(scalarOnly_tensor_fields (A.lift r.t).1 k l).2,partialD_zero]
    rfl
  have hDiff (k l : Axis) (r : SelectedScalarDirection A K C) (x : Space3) :=
    (r.free_velocity_word (tt k l) [a] x).differentiableAt
  have h := RateRay.fun_sum Finset.univ fun k _ => RateRay.fun_sum Finset.univ fun l _ =>
    (((hCd k l).mul weight_nonneg (hP k l)).add
      (((hco k l).scale units.kappa⁻¹).sub_base_mul weight_nonneg (hBase k l) (hDiff k l))).add
      ((hco k l).mul_rate weight_nonneg (long_gradient_ray hK a k l))
  refine h.eventuallyEq fun r x => ?_
  filter_upwards [(r.stationary hK).2] with s hs
  obtain ⟨hW,hM⟩ := r.normal_differentiability hs x
  have hF (k l : Axis) : DifferentiableAt ℝ (r.normalCoeff s i j k l) x :=
    (hW.mul (((hM i k).mul (hM l j)).sub (((hM i j).mul (hM k l)).const_mul _))).const_mul _
  have hY k := (hs.regular _ (auxiliarySlot_mem _ (false,some k))).1 2
  have hG (k l : Axis) : DifferentiableAt ℝ (fun y => r.momentum s y k l) x := by
    rw [show (fun y => r.momentum s y k l) = (units.kappa⁻¹ • velocity (r.free s) (tt k l)) +
        longitudinal (Y r s) k l from funext fun y => by
      simp only [momentum, Fields.momentum, Matrix.of_apply, Energy.data, Energy.potentials,
        longitudinal, divergence, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
      ring]
    have hπ := (velocity_smooth_order (r.free_smooth s) (tt k l) 1).differentiable one_ne_zero x
    exact (hπ.const_smul _).add (longitudinal_diff hY k l x)
  have hPr :
      (∑ k, ∑ l, r.normalCoeff 0 i j k l x * units.kappa⁻¹ *
        partialD (velocity (r.free s) (tt k l)) a x) =
      radialPrincipalWeight A r.t x (tt i j) none * partialD (velocity (r.free s) (tt i j)) a x := by
    simp only [r.normal_coeff_zero hK, sub_mul, Finset.sum_sub_distrib, mul_sub]
    have ht : (∑ k, partialD (velocity (r.free s) (tt k k)) a x) = 0 := by
      rw [← partialD_sum Finset.univ (fun k _ =>
        (velocity_smooth_order (r.free_smooth s) (tt k k) 1).differentiable one_ne_zero x)]
      rw [show (fun y => ∑ k, velocity (r.free s) (tt k k) y) = 0 from
        funext (free_transverse (r.free_smooth s)).2.2.1, partialD_zero]
      rfl
    simp [kr, mul_ite, ite_mul, ← Finset.mul_sum, ht, eq_comm]
  have hD := sum_product_deriv hF hG a
  have he : (fun y => units.kappa⁻¹ *
      (r.lapse s y * Hamiltonian.speed units.gamma (r.metric s y) (r.momentum s y) i j)) =
      (fun y => ∑ k, ∑ l, (r.normalCoeff s i j k l * fun y => r.momentum s y k l) y) :=
    funext (r.normal_metric_eq s i j)
  rw [he, hD, ← hPr]
  change (∑ k, ∑ l, (partialD (r.normalCoeff s i j k l) a x * r.momentum s x k l +
      (units.kappa⁻¹ * r.normalCoeff s i j k l x - units.kappa⁻¹ * r.normalCoeff 0 i j k l x) *
        partialD (velocity (r.free s) (tt k l)) a x +
      r.normalCoeff s i j k l x * partialD (longitudinal (Y r s) k l) a x)) = _
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  change _ = _ + r.normalCoeff s i j k l x * entryD (r.momentum s) a k l x - _
  rw [momentum_gradient_split r hs a k l x]
  ring

end SelectedScalarDirection

end QG.Scalar.Geometry.Dirichlet
