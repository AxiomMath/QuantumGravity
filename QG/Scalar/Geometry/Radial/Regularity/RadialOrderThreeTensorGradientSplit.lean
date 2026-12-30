import QG.Scalar.Geometry.Radial.Regularity.RadialOrderThreeScalarCoefficients
import QG.Scalar.Geometry.Radial.Regularity.RadialOrderThreeTensorRemainder
import QG.Scalar.Geometry.Radial.Evolution.RadialTensorMetricDirection
import QG.Scalar.Geometry.Radial.Regularity.RadialHighTensorMomentumInputs

/-! The native tensor configuration gradient with only the frozen
wave, transport and shift Hessian terms extracted. -/

noncomputable section
open Filter Matrix Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet.HighScalar.OrderThree
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open QG.Scalar.Geometry.Dirichlet.HighScalar (CoefficientRay RateRay RateJets BaseRate)

open private normalCoeff normal_metric_eq normal_differentiability normal_coeff_gradient
  normal_coeff_zero sum_product_deriv from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMetricNormal
open private centre_word_price from QG.Scalar.Geometry.Radial.Regularity.RadialNoLossInputs
open private aux_variation_prices from QG.Scalar.Geometry.Radial.Regularity.RadialOrderThreeInputs
open private partialD_product partialD_add from QG.Scalar.Geometry.Radial.Evolution.RadialScalarGeneratorRemainder
open private metricLie_gradient from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMetricShift
open private tensor_metric_gradient_split from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMetricPrices
open private Y momentum_gradient_split from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumTransport
open private long_gradient_ray from QG.Scalar.Geometry.Radial.Regularity.RadialOrderThreeTensorRemainder
open private scalarOnly_tensor_fields from QG.Canonical.RadialFields

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

private theorem tensor_normal_coefficient_ray (hK : IsCompact K) (hC : 0 ≤ C)
    {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (i j k l : Axis) :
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
    {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (a i j k l : Axis) :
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

theorem tensor_metric_normal_remainder (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (a i j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C)) (fun r s x =>
      partialD (fun y => units.kappa⁻¹ *
        (r.lapse s y * Hamiltonian.speed units.gamma (r.metric s y) (r.momentum s y) i j)) a x -
      radialPrincipalWeight A r.t x (tt i j) none * partialD (velocity (r.free s) (tt i j)) a x) := by
  have hco := tensor_normal_coefficient_ray (A := A) (C := C) hK hC hm i j
  have hCd := tensor_normal_coefficient_gradient_ray (A := A) (C := C) hK hC hm a i j
  have hP := momentum_ray (A := A) (C := C) hK hC hm
  have hBase (k l : Axis) : BaseRate m (fun (r : SelectedScalarDirection A K C) s =>
      partialD (velocity (r.free s) (tt k l)) a) := by
    refine BaseRate.of_zero fun r => ?_
    simp only [r.free_zero,(scalarOnly_tensor_fields (A.lift r.t).1 k l).2,partialD_zero]
  have hDiff (k l : Axis) (r : SelectedScalarDirection A K C) (x : Space3) :=
    (r.free_velocity_word (tt k l) [a] x).differentiableAt
  have h := RateRay.fun_sum Finset.univ fun k _ => RateRay.fun_sum Finset.univ fun l _ =>
    (((hCd k l).mul (weight_nonneg m) (hP k l)).add
      (((hco k l).scale units.kappa⁻¹).sub_base_mul (weight_nonneg m) (hBase k l) (hDiff k l))).add
      ((hco k l).mul_rate (weight_nonneg m) (long_gradient_ray hK hC hm a k l))
  refine h.eventuallyEq fun r x => ?_
  filter_upwards [(r.stationary hK).2] with s hs
  obtain ⟨hW,hM⟩ := normal_differentiability r hs x
  have hF (k l : Axis) : DifferentiableAt ℝ (normalCoeff r s i j k l) x :=
    (hW.mul (((hM i k).mul (hM l j)).sub (((hM i j).mul (hM k l)).const_mul _))).const_mul _
  have hY k := (hs.regular _ (auxiliarySlot_mem _ (false,some k))).1 2
  have hG (k l : Axis) : DifferentiableAt ℝ (fun y => r.momentum s y k l) x := by
    rw [show (fun y => r.momentum s y k l) = (units.kappa⁻¹ • velocity (r.free s) (tt k l)) +
        longitudinal (Y r s) k l from funext fun y => by
      simp only [SelectedScalarDirection.momentum, Fields.momentum, Matrix.of_apply, Energy.data, Energy.potentials,
        longitudinal, divergence, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
      ring]
    have hπ := (velocity_smooth_order (r.free_smooth s) (tt k l) 1).differentiable one_ne_zero x
    exact (hπ.const_smul _).add (longitudinal_diff hY k l x)
  have hPr :
      (∑ k, ∑ l, normalCoeff r 0 i j k l x * units.kappa⁻¹ *
        partialD (velocity (r.free s) (tt k l)) a x) =
      radialPrincipalWeight A r.t x (tt i j) none * partialD (velocity (r.free s) (tt i j)) a x := by
    simp only [normal_coeff_zero hK r, sub_mul, Finset.sum_sub_distrib, mul_sub]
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
      (fun y => ∑ k, ∑ l, (normalCoeff r s i j k l * fun y => r.momentum s y k l) y) :=
    funext (normal_metric_eq r s i j)
  rw [he, hD, ← hPr]
  change (∑ k, ∑ l, (partialD (normalCoeff r s i j k l) a x * r.momentum s x k l +
      (units.kappa⁻¹ * normalCoeff r s i j k l x - units.kappa⁻¹ * normalCoeff r 0 i j k l x) *
        partialD (velocity (r.free s) (tt k l)) a x +
      normalCoeff r s i j k l x * partialD (longitudinal (Y r s) k l) a x)) = _
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  change _ = _ + normalCoeff r s i j k l x * entryD (r.momentum s) a k l x - _
  rw [momentum_gradient_split r hs a k l x]
  ring

theorem tensor_metric_shift_remainder (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (a i j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C)) (fun r s x =>
      partialD (fun y => Hamiltonian.metricLie (r.metric s) (r.shift s) y i j) a x -
      units.kappa * (∑ k, (A.a r.t).2.2 k x *
        partialD (partialD (position (r.free s) (tt i j)) k) a x) -
      r.frozenConformal x * (partialD (partialD (r.shift s j) i) a x +
        partialD (partialD (r.shift s i) j) a x)) := by
  have hV k := aux_value_ray (A := A) (C := C) hK hC hm (true,some k)
  have hVd a k := aux_gradient_ray (A := A) (C := C) hK hC hm (true,some k) a
  have hM := metric_ray (A := A) (C := C) hK hC hm
  have hMd := metric_gradient_ray (A := A) (C := C) hK hC hm
  have hMd2 k := HighScalar.metric_second_ray (A := A) (C := C) hK (m := 6) le_rfl a k i j
  have hQ k := (hV k).sub_base_mul (weight_nonneg m) (restrict_base_rate (by omega) (BaseRate.of_rate (hMd2 k)))
    (rate_differentiable (hMd2 k))
  have hU k := ((hV k).base_frozen (weight_nonneg m)).mul_rate (weight_nonneg m)
    ((aux_second_ray (A := A) hK hC hm (false,none) (by simp) a k).scale (kr i j))
  have hShiftHessian (k l : Axis) (r : SelectedScalarDirection A K C) (x : Space3) :=
    (r.jet (true,some k) [a,l] (by simp) x).differentiableAt
  have hS₁ k := (hM k j).sub_base_mul (weight_nonneg m) (restrict_base_rate (by omega) (BaseRate.of_rate (HighScalar.aux_second_ray hK (m := 6) le_rfl (true,some k) a i)))
    (hShiftHessian k i)
  have hS₂ k := (hM i k).sub_base_mul (weight_nonneg m) (restrict_base_rate (by omega) (BaseRate.of_rate (HighScalar.aux_second_ray hK (m := 6) le_rfl (true,some k) a j)))
    (hShiftHessian k j)
  have h := RateRay.fun_sum Finset.univ fun k _ => ((((((hVd a k).mul (weight_nonneg m) (hMd k i j)).add
    (hQ k)).add (hU k)).add ((hMd a k j).mul (weight_nonneg m) (hVd i k))).add (hS₁ k)).add
    (((hMd a i k).mul (weight_nonneg m) (hVd j k)).add (hS₂ k))
  refine h.eventuallyEq fun r x => ?_
  filter_upwards [(r.stationary hK).2, r.metric_smooth_near hK] with s hs hm
  have hH (k : Axis) : partialD (entryD (r.metric s) k i j) a x =
      kr i j * partialD (partialD (r.conformal s) k) a x +
      units.kappa * partialD (partialD (position (r.free s) (tt i j)) k) a x :=
    congrFun (r.metric_word_of_pos s [a,k] (by simp)
      (hs.regular _ (auxiliarySlot_mem _ (false,none))).1 i j) x
  have hV₀ (k : Axis) : r.shift 0 k x = (A.a r.t).2.2 k x :=
    congrArg (fun a : Aux => a.2.2 k x) (r.stationary hK).1
  have hF₁ : (∑ k, r.metric 0 x k j * partialD (partialD (r.shift s k) i) a x) =
      r.frozenConformal x * partialD (partialD (r.shift s j) i) a x := by
    simp [r.metric_zero hK, Matrix.one_apply, mul_ite, ite_mul]
  have hF₂ : (∑ k, r.metric 0 x i k * partialD (partialD (r.shift s k) j) a x) =
      r.frozenConformal x * partialD (partialD (r.shift s i) j) a x := by
    simp [r.metric_zero hK, Matrix.one_apply, mul_ite, ite_mul]
  have hL := metricLie_gradient r hs (hm 2) a i j x
  rw [hL, mul_add (r.frozenConformal x), ← hF₁, ← hF₂]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ k, (partialD (r.shift s k) a x * entryD (r.metric s) k i j x +
    (r.shift s k x - r.shift 0 k x) * partialD (entryD (r.metric s) k i j) a x +
    r.shift 0 k x * (kr i j * partialD (partialD (r.conformal s) k) a x) +
    entryD (r.metric s) a k j x * partialD (r.shift s k) i x +
    (r.metric s x k j - r.metric 0 x k j) * partialD (partialD (r.shift s k) i) a x +
    (entryD (r.metric s) a i k x * partialD (r.shift s k) j x +
    (r.metric s x i k - r.metric 0 x i k) * partialD (partialD (r.shift s k) j) a x))) = _
  simp only [hV₀, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hH k]
  ring

theorem tensor_metric_remainder (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (a i j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C)) (fun r s x =>
      partialD (fun y => units.kappa⁻¹ * (r.gen s y).metric i j) a x -
      radialPrincipalWeight A r.t x (tt i j) none * partialD (velocity (r.free s) (tt i j)) a x -
      (∑ k, (A.a r.t).2.2 k x * partialD (partialD (position (r.free s) (tt i j)) k) a x) -
      units.kappa⁻¹ * (r.frozenConformal x * (partialD (partialD (r.shift s j) i) a x +
        partialD (partialD (r.shift s i) j) a x))) := by
  refine ((tensor_metric_normal_remainder (A := A) hK hC hm a i j).add
    ((tensor_metric_shift_remainder hK hC hm a i j).scale units.kappa⁻¹)).eventuallyEq
      fun r x => ?_
  filter_upwards [tensor_metric_gradient_split hK r a i j x] with s hs
  rw [hs]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [(kappa_pos units).ne']
  ring

theorem gen_tensor_metric_gradient_priced (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (a i j : Axis) :
    ∃ B ≥ (0 : ℝ), ∃ d : SelectedScalarDirection A K C → Function3, ∀ r,
      RateJets m (B * weight m r) (d r) ∧ ∀ x,
      HasDerivAt (fun s => partialD (fun y => units.kappa⁻¹ * (r.gen s y).metric i j) a x)
        (d r x + radialPrincipalWeight A r.t x (tt i j) none *
          partialD (velocity r.w (tt i j)) a x +
          (∑ k, (A.a r.t).2.2 k x *
            partialD (partialD (position r.w (tt i j)) k) a x) +
          units.kappa⁻¹ * (r.frozenConformal x *
            (partialD (partialD (r.tangentShift j) i) a x +
              partialD (partialD (r.tangentShift i) j) a x))) 0 := by
  obtain ⟨B, hB, d, hd⟩ := tensor_metric_remainder (A := A) hK hC hm a i j
  refine ⟨B, hB, d, fun r => ⟨(hd r).2.2.2, fun x => ?_⟩⟩
  have hV := (r.free_velocity_word (tt i j) [a] x).const_mul
    (radialPrincipalWeight A r.t x (tt i j) none)
  have hQ := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    (r.free_position_word (tt i j) [a,k] x).const_mul ((A.a r.t).2.2 k x)
  have hShift (k l : Axis) :
      HasDerivAt (fun s => partialD (partialD (r.shift s k) l) a x)
        (partialD (partialD (r.tangentShift k) l) a x) 0 :=
    r.jet (true,some k) [a,l] (by simp) x
  have hS := (((hShift j i).add (hShift i j)).const_mul (r.frozenConformal x)).const_mul
    units.kappa⁻¹
  apply ((((hd r).1 x).add hV).add hQ |>.add hS).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => ?_)
  simp only [Pi.add_apply,spatialDerivative,List.foldr_cons,List.foldr_nil]
  ring


/-- The strain of the actual selected shift tangent has the same fixed-order
cost as the original selected free tangent. -/
theorem tangent_shift_strain_jets (hK : IsCompact K) (hC : 0 ≤ C)
    {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) :
    ∃ G ≥ (0 : ℝ), ∀ (r : SelectedScalarDirection A K C) (i j : Axis),
      RateJets m (G * weight m r) (r.tangentShiftStrain i j) := by
  obtain ⟨G, hG, hVar⟩ := aux_variation_prices (A := A) hK hC hm
  refine ⟨G+G, add_nonneg hG hG, fun r i j => ?_⟩
  rw [add_mul]
  exact ((hVar r (true,some j)).2 i).add ((hVar r (true,some i)).2 j)

/-- Put the gradient on the full frozen-conformal shift strain. The extra
product-rule term has fixed-order cost alongside the two free principal
terms. -/
theorem gen_tensor_metric_gradient_screen_input (hK : IsCompact K) (hC : 0 ≤ C)
    {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (a i j : Axis) :
    ∃ B ≥ (0 : ℝ), ∃ d : SelectedScalarDirection A K C → Function3, ∀ r,
      RateJets m (B * weight m r) (d r) ∧ ∀ x,
      HasDerivAt (fun s => partialD (fun y => units.kappa⁻¹ * (r.gen s y).metric i j) a x)
        (d r x + radialPrincipalWeight A r.t x (tt i j) none *
          partialD (velocity r.w (tt i j)) a x +
          (∑ k, (A.a r.t).2.2 k x *
            partialD (partialD (position r.w (tt i j)) a) k x) +
          units.kappa⁻¹ * partialD (r.frozenConformal * r.tangentShiftStrain i j) a x) 0 := by
  obtain ⟨B, hB, d, hd⟩ := gen_tensor_metric_gradient_priced (A := A) hK hC hm a i j
  obtain ⟨D, hD, hCoeff⟩ := centre_word_price (A := A) hK m
  obtain ⟨G, hG, hAux⟩ := aux_variation_prices (A := A) hK hC hm
  let M := ‖units.kappa⁻¹‖ * ((2 : ℝ)^m * (D * (G+G)))
  refine ⟨B + M, add_nonneg hB (by dsimp only [M]; positivity), fun r =>
    d r + (-units.kappa⁻¹) • (partialD r.frozenConformal a * r.tangentShiftStrain i j), fun r => ?_⟩
  have hq : partialD r.frozenConformal a =
      partialD (auxiliarySlot (A.a r.t) (false,none)) a := by
    funext x
    change partialD (fun y => 1 + (A.a r.t).1.1 y) a x = _
    simp only [partialD, fderiv_const_add]
    rfl
  have hD' : HighScalar.CoefficientJets m D (partialD r.frozenConformal a) := by
    rw [hq]
    exact (hCoeff r.t r.ht (false,none) [a] (by simp)).1
  have hV (k l : Axis) : RateJets m (G * weight m r) (partialD (r.tangentShift k) l) :=
    (hAux r (true,some k)).2 l
  have hS : RateJets m ((G+G) * weight m r) (r.tangentShiftStrain i j) := by
    rw [add_mul]
    exact (hV j i).add (hV i j)
  have hP := hD'.mul_rate hS hD (mul_nonneg (add_nonneg hG hG) (weight_nonneg m r))
  constructor
  · have h := (hd r).1.add (hP.scale (-units.kappa⁻¹))
    change RateJets m _ (d r + (-units.kappa⁻¹) •
      (fun x => partialD r.frozenConformal a x * r.tangentShiftStrain i j x))
    convert h using 1
    simp only [norm_neg, M]
    ring
  · intro x
    have hCon : DifferentiableAt ℝ r.frozenConformal x := by
      refine (differentiableAt_const (c := 1)).add ?_
      exact (((A.lift r.t).2.2.2.2.2.1.regular _
        (auxiliarySlot_mem _ (false,none))).1 1).differentiable one_ne_zero x
    have hStrain := partialD_product hCon ((hS.smooth 1).differentiable one_ne_zero x) a
    have hAdd : partialD (r.tangentShiftStrain i j) a x =
        partialD (partialD (r.tangentShift j) i) a x +
          partialD (partialD (r.tangentShift i) j) a x :=
      partialD_add (((hV j i).smooth 1).differentiable one_ne_zero x)
        (((hV i j).smooth 1).differentiable one_ne_zero x) a
    have hComm (k : Axis) :
        partialD (partialD (position r.w (tt i j)) k) a x =
          partialD (partialD (position r.w (tt i j)) a) k x :=
      congrFun (partialD_comm (position_smooth_order r.hw (tt i j) 2) k a) x
    apply ((hd r).2 x).congr_deriv
    simp only [hStrain, hAdd, hComm, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring


end QG.Scalar.Geometry.Dirichlet.HighScalar.OrderThree
