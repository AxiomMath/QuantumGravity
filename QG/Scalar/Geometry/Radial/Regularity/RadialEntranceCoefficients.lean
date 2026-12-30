import QG.Scalar.Geometry.Radial.Regularity.RadialEntranceInputs

/-! The inverse-metric and volume factors on the selected physical rays. -/

noncomputable section
open Filter Matrix Set Metric
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet.EntrancePhysical

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open private det_smooth inverse_differentiableAt matD_inv_at from QG.Scalar.Geometry.Spacetime.MetricSecondJetLimit
open private positiveExtension positiveExtension_pos positiveExtension_eq positiveExtension_smooth from QG.Scalar.Geometry.Radial.Regularity.RadialRateZeroCoefficients
open private partialD_volume partialD_volume_inverse from QG.Scalar.Geometry.Radial.Evolution.RadialScalarGeneratorCoefficients

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

variable (hK : IsCompact K) (r : SelectedScalarDirection A K C)

private theorem coefficient_det {M : ℝ → Space3 → Mat3}
    (h : ∀ i j, Coeff (fun u x => M u x i j)) :
    Coeff (fun u x => (M u x).det) := by
  simp only [Matrix.det_apply', Fin.prod_univ_three]
  exact SmoothRay.fun_sum Finset.univ fun σ _ =>
    ((((h (σ 0) 0).mul (h (σ 1) 1) False.elim).mul (h (σ 2) 2) False.elim)).scale _

include hK

private theorem det_rpow (p : ℝ) :
    Coeff (fun u x => (r.metric u x).det ^ p) := by
  have hDet := coefficient_det (metric_value hK r)
  have hsmooth (n : ℕ) : ContDiff ℝ n (fun x => positiveExtension x ^ p) :=
    (positiveExtension_smooth n).rpow_const_of_ne fun x => (positiveExtension_pos x).ne'
  apply (hDet.comp hsmooth).eventuallyEq
  obtain ⟨B,hB,he⟩ := hDet.bounded
  have hNear := hB.continuousAt.eventually (ball_mem_nhds (B 0) (by norm_num : 0 < (1/4 : ℝ)))
  have hZero := he.self_of_nhds
  filter_upwards [hNear,he] with u hu hEq
  intro x
  have hDetZero : 1 ≤ (r.metric 0 x).det := by
    rw [r.det_zero hK]
    exact one_le_pow₀ (r.frozenConformal_ge_one x)
  have hDiff := (BoundedContinuousFunction.norm_coe_le_norm (B u - B 0) x).trans_lt
    (show ‖B u - B 0‖ < (1/4 : ℝ) by rwa [← dist_eq_norm])
  simp only [BoundedContinuousFunction.sub_apply,Real.norm_eq_abs,hEq,hZero] at hDiff
  have hPos : (3/4 : ℝ) ≤ (r.metric u x).det := by linarith [(abs_lt.mp hDiff).1]
  exact congrArg (fun y : ℝ => y ^ p) (positiveExtension_eq hPos)

theorem volume_inverse :
    Coeff (fun u x => (Real.sqrt (r.metric u x).det)⁻¹) := by
  refine (det_rpow hK r (-(1/2))).eventuallyEq ?_
  filter_upwards [(r.stationary hK).2] with u hu
  intro x
  have hd : 0 ≤ (r.metric u x).det := (hu.margins x).1.det_pos.le
  rw [Real.rpow_neg hd, Real.sqrt_eq_rpow]

theorem volume : Coeff (fun u x => Real.sqrt (r.metric u x).det) := by
  simpa only [Real.sqrt_eq_rpow] using det_rpow hK r (1/2)

theorem metric_inverse (i j : Axis) :
    Coeff (fun u x => (r.metric u x)⁻¹ i j) := by
  let M (u : ℝ) (x : Space3) := (r.metric u x).updateRow j (Pi.single i 1)
  have hM (a b : Axis) : Coeff (fun u x => M u x a b) := by
    by_cases ha : a = j
    · subst a
      simp only [M, Matrix.updateRow_self]
      exact SmoothRay.const _
    · simpa only [M, Matrix.updateRow_ne ha] using metric_value hK r a b
  have hi : Coeff (fun u x => (r.metric u x).det⁻¹) := by
    simpa only [Real.rpow_neg_one] using det_rpow hK r (-1)
  refine (hi.mul (coefficient_det hM) False.elim).eventuallyEq (.of_forall fun u x => ?_)
  change (r.metric u x).det⁻¹ * (M u x).det = (r.metric u x)⁻¹ i j
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]

theorem lapse_value : Coeff (fun u => r.lapse u) :=
  (SmoothRay.const 1).add (aux_value hK r (true,none))

theorem lapse_gradient (k : Axis) : Rate (fun u => partialD (r.lapse u) k) := by
  refine (aux_gradient hK r (true,none) k).eventuallyEq (.of_forall fun u x => ?_)
  change partialD (auxiliarySlot (r.aux u) (true,none)) k x =
    partialD (fun x => 1 + auxiliarySlot (r.aux u) (true,none) x) k x
  simp only [partialD, fderiv_const_add]

theorem time_coeff : Coeff (fun u => r.scalarTimeCoeff u) :=
  (lapse_value hK r).mul (volume_inverse hK r) False.elim

theorem flux_coeff (i j : Axis) : Coeff (fun u => r.scalarFluxCoeff u i j) :=
  (((lapse_value hK r).mul (volume hK r) False.elim).mul (metric_inverse hK r i j) False.elim)

private theorem trace_gradient (k : Axis) :
    Rate (fun u x => (matD (r.metric u) k x * (r.metric u x)⁻¹).trace) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact SmoothRay.fun_sum Finset.univ fun i _ =>
    SmoothRay.fun_sum Finset.univ fun j _ =>
    (metric_gradient hK r k i j).mul_coefficient (metric_inverse hK r j i)

private theorem inverse_gradient (k i j : Axis) :
    Rate (fun u => partialD (fun x => (r.metric u x)⁻¹ i j) k) := by
  have h : Rate (fun u x =>
      ((r.metric u x)⁻¹ * matD (r.metric u) k x * (r.metric u x)⁻¹) i j) := by
    simp only [Matrix.mul_apply]
    exact SmoothRay.fun_sum Finset.univ fun l _ =>
      (SmoothRay.fun_sum Finset.univ fun m _ =>
        (metric_inverse hK r i m).mul_rate (metric_gradient hK r k m l)).mul_coefficient
      (metric_inverse hK r l j)
  refine (h.scale (-1)).eventuallyEq ?_
  filter_upwards [r.metric_smooth_near hK, (r.stationary hK).2] with u hu hs
  intro x
  have h := congrArg (fun M : Mat3 => M i j) (matD_inv_at (hu 1) (hs.margins x).1.det_pos.ne' k)
  simpa only [matD_apply, Matrix.neg_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul] using h.symm

theorem time_coeff_gradient (k : Axis) :
    Rate (fun u => partialD (r.scalarTimeCoeff u) k) := by
  have h := (lapse_gradient hK r k).mul_coefficient (volume_inverse hK r)
  have h' := (time_coeff hK r).mul_rate (trace_gradient hK r k)
  refine (h.sub (h'.scale (1/2))).eventuallyEq ?_
  filter_upwards [r.metric_smooth_near hK, (r.stationary hK).2] with u hu hs
  intro x
  have hD : 0 < (r.metric u x).det := (hs.margins x).1.det_pos
  have hN : DifferentiableAt ℝ (r.lapse u) x := (((hs.regular _ (auxiliarySlot_mem _ (true,none))).1 1).differentiable
    one_ne_zero x).const_add (1 : ℝ)
  have hv : DifferentiableAt ℝ (fun y => (Real.sqrt (r.metric u y).det)⁻¹) x :=
    (((det_smooth (hu 1)).differentiable one_ne_zero x).sqrt hD.ne').inv
    (Real.sqrt_pos.mpr hD).ne'
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  change _ = partialD (fun y => r.lapse u y * (Real.sqrt (r.metric u y).det)⁻¹) k x
  rw [partialD_mul hN hv, partialD_volume_inverse (hu 1) hD]
  simp only [Pi.mul_apply, SelectedScalarDirection.scalarTimeCoeff]
  ring

theorem flux_coeff_gradient (k i j : Axis) :
    Rate (fun u => partialD (r.scalarFluxCoeff u i j) k) := by
  have hV := volume hK r
  have hB := metric_inverse hK r i j
  have h := ((lapse_gradient hK r k).mul_coefficient hV).mul_coefficient hB
  have h' := (flux_coeff hK r i j).mul_rate (trace_gradient hK r k)
  have h'' := ((lapse_value hK r).mul hV False.elim).mul_rate (inverse_gradient hK r k i j)
  refine ((h.add (h'.scale (1/2))).add h'').eventuallyEq ?_
  filter_upwards [r.metric_smooth_near hK, (r.stationary hK).2] with u hu hs
  intro x
  have hD : 0 < (r.metric u x).det := (hs.margins x).1.det_pos
  have hN : DifferentiableAt ℝ (r.lapse u) x := (((hs.regular _ (auxiliarySlot_mem _ (true,none))).1 1).differentiable
    one_ne_zero x).const_add (1 : ℝ)
  have hv : DifferentiableAt ℝ (fun y => Real.sqrt (r.metric u y).det) x :=
    ((det_smooth (hu 1)).differentiable one_ne_zero x).sqrt hD.ne'
  have hInv := inverse_differentiableAt (hu 1) hD.ne' i j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change _ = partialD (fun y => r.lapse u y * Real.sqrt (r.metric u y).det * (r.metric u y)⁻¹ i j) k x
  have hNV : DifferentiableAt ℝ (fun y => r.lapse u y * Real.sqrt (r.metric u y).det) x := hN.mul hv
  rw [partialD_mul hNV hInv, partialD_mul hN hv, partialD_volume (hu 1) hD]
  simp only [Pi.mul_apply, SelectedScalarDirection.scalarFluxCoeff, SelectedScalarDirection.lapse, Pi.add_apply, Pi.one_apply]
  ring

end QG.Scalar.Geometry.Dirichlet.EntrancePhysical
