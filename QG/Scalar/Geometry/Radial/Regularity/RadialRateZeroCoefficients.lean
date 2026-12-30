import QG.Scalar.Geometry.Radial.Regularity.RadialRateZeroInputs

/-! The inverse-metric and volume factors on the selected physical rays. -/

noncomputable section
open Filter Matrix Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet.RateContinuity

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open private det_smooth inverse_differentiableAt matD_inv_at from QG.Scalar.Geometry.Spacetime.MetricSecondJetLimit
open private partialD_volume partialD_volume_inverse from QG.Scalar.Geometry.Radial.Evolution.RadialScalarGeneratorCoefficients

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ} {t : ℝ} {w : Amp}

variable (hK : IsCompact K) (D : LocalDirections A K C t w)
local notation "R" => D.direction

private theorem coefficient_det {M : ℝ → ℝ → Space3 → Mat3}
    (h : ∀ i j, Coeff t (fun s u x => M s u x i j)) :
    Coeff t (fun s u x => (M s u x).det) := by
  simp only [Matrix.det_apply', Fin.prod_univ_three]
  exact ContinuousPhysicalRay.fun_sum Finset.univ fun σ _ =>
    ((((h (σ 0) 0).mul (h (σ 1) 1) False.elim).mul (h (σ 2) 2) False.elim)).scale _

private def positiveExtension (x : ℝ) : ℝ :=
  x + ((1/2 : ℝ) - x) * Real.smoothTransition (3 - 4*x)

private theorem positiveExtension_pos (x : ℝ) : 0 < positiveExtension x := by
  unfold positiveExtension
  by_cases hx : x ≤ 1/2
  · rw [Real.smoothTransition.one_of_one_le (by linarith)]
    linarith
  · have h := Real.smoothTransition.le_one (3 - 4*x)
    have hh := mul_nonneg (show 0 ≤ x - (1/2 : ℝ) by linarith)
      (show 0 ≤ 1 - Real.smoothTransition (3 - 4*x) by linarith)
    nlinarith

private theorem positiveExtension_eq {x : ℝ} (hx : (3/4 : ℝ) ≤ x) : positiveExtension x = x := by
  unfold positiveExtension
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),mul_zero,add_zero]

private theorem positiveExtension_smooth (n : ℕ) : ContDiff ℝ n positiveExtension := by
  exact contDiff_id.add ((contDiff_const.sub contDiff_id).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))))

include hK

private theorem det_rpow (p : ℝ) :
    Coeff t (fun s u x => ((R s).metric u x).det ^ p) := by
  have hDet := coefficient_det (metric_value hK D)
  have hsmooth (n : ℕ) : ContDiff ℝ n (fun x => positiveExtension x ^ p) :=
    (positiveExtension_smooth n).rpow_const_of_ne fun x => (positiveExtension_pos x).ne'
  apply (hDet.comp hsmooth).eventuallyEq
  obtain ⟨d,hd⟩ := hDet
  filter_upwards [hd.derivative] with s hs
  intro x
  have h₀ : 1 ≤ ((R s).metric 0 x).det := by
    rw [(R s).det_zero hK]
    exact one_le_pow₀ ((R s).frozenConformal_ge_one x)
  filter_upwards [continuousAt_const.eventually_lt (hs x).continuousAt
    (show (3/4 : ℝ) < ((R s).metric 0 x).det from (by norm_num : (3/4 : ℝ) < 1).trans_le h₀)]
    with u hu
  exact congrArg (fun y : ℝ => y ^ p) (positiveExtension_eq hu.le)

theorem volume_inverse :
    Coeff t (fun s u x => (Real.sqrt ((R s).metric u x).det)⁻¹) := by
  refine (det_rpow hK D (-(1/2))).eventuallyEq (.of_forall fun s x => ?_)
  filter_upwards [((R s).stationary hK).2] with u hu
  have hd : 0 ≤ ((R s).metric u x).det := (hu.margins x).1.det_pos.le
  rw [Real.rpow_neg hd, Real.sqrt_eq_rpow]

theorem volume : Coeff t (fun s u x => Real.sqrt ((R s).metric u x).det) := by
  simpa only [Real.sqrt_eq_rpow] using det_rpow hK D (1/2)

theorem metric_inverse (i j : Axis) :
    Coeff t (fun s u x => ((R s).metric u x)⁻¹ i j) := by
  let M (s u : ℝ) (x : Space3) := ((R s).metric u x).updateRow j (Pi.single i 1)
  have hM (a b : Axis) : Coeff t (fun s u x => M s u x a b) := by
    by_cases ha : a = j
    · subst a
      simp only [M, Matrix.updateRow_self]
      exact ContinuousPhysicalRay.const _
    · simpa only [M, Matrix.updateRow_ne ha] using metric_value hK D a b
  have hi : Coeff t (fun s u x => ((R s).metric u x).det⁻¹) := by
    simpa only [Real.rpow_neg_one] using det_rpow hK D (-1)
  refine (hi.mul (coefficient_det hM) False.elim).eventuallyEq (.of_forall fun s x =>
    .of_forall fun u => ?_)
  change ((R s).metric u x).det⁻¹ * (M s u x).det = ((R s).metric u x)⁻¹ i j
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]

theorem lapse_value : Coeff t (fun s => (R s).lapse) :=
  (ContinuousPhysicalRay.const 1).add (aux_value hK D (true,none))

theorem lapse_gradient (k : Axis) : Rate t (fun s u => partialD ((R s).lapse u) k) := by
  refine (aux_gradient hK D (true,none) k).eventuallyEq (.of_forall fun s x =>
    .of_forall fun u => ?_)
  change partialD (auxiliarySlot ((R s).aux u) (true,none)) k x =
    partialD (fun x => 1 + auxiliarySlot ((R s).aux u) (true,none) x) k x
  simp only [partialD, fderiv_const_add]

theorem time_coeff : Coeff t (fun s => (R s).scalarTimeCoeff) :=
  (lapse_value hK D).mul (volume_inverse hK D) False.elim

theorem flux_coeff (i j : Axis) : Coeff t (fun s u => (R s).scalarFluxCoeff u i j) :=
  (((lapse_value hK D).mul (volume hK D) False.elim).mul (metric_inverse hK D i j) False.elim)

private theorem trace_gradient (k : Axis) :
    Rate t (fun s u x => (matD ((R s).metric u) k x * ((R s).metric u x)⁻¹).trace) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact ContinuousPhysicalRay.fun_sum Finset.univ fun i _ =>
    ContinuousPhysicalRay.fun_sum Finset.univ fun j _ =>
    (metric_gradient hK D k i j).mul_coefficient (metric_inverse hK D j i)

private theorem inverse_gradient (k i j : Axis) :
    Rate t (fun s u => partialD (fun x => ((R s).metric u x)⁻¹ i j) k) := by
  have h : Rate t (fun s u x =>
      (((R s).metric u x)⁻¹ * matD ((R s).metric u) k x * ((R s).metric u x)⁻¹) i j) := by
    simp only [Matrix.mul_apply]
    exact ContinuousPhysicalRay.fun_sum Finset.univ fun l _ =>
      (ContinuousPhysicalRay.fun_sum Finset.univ fun m _ =>
        (metric_inverse hK D i m).mul_rate (metric_gradient hK D k m l)).mul_coefficient
      (metric_inverse hK D l j)
  refine (h.scale (-1)).eventuallyEq (.of_forall fun s x => ?_)
  let r := R s
  filter_upwards [r.metric_smooth_near hK, (r.stationary hK).2] with u hu hs
  have h := congrArg (fun M : Mat3 => M i j) (matD_inv_at (hu 1) (hs.margins x).1.det_pos.ne' k)
  simpa only [matD_apply, Matrix.neg_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul] using h.symm

theorem time_coeff_gradient (k : Axis) :
    Rate t (fun s u => partialD ((R s).scalarTimeCoeff u) k) := by
  have h := (lapse_gradient hK D k).mul_coefficient (volume_inverse hK D)
  have h' := (time_coeff hK D).mul_rate (trace_gradient hK D k)
  refine (h.sub (h'.scale (1/2))).eventuallyEq (.of_forall fun s x => ?_)
  let r := R s
  filter_upwards [r.metric_smooth_near hK, (r.stationary hK).2] with u hu hs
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
    Rate t (fun s u => partialD ((R s).scalarFluxCoeff u i j) k) := by
  have hV := volume hK D
  have hB := metric_inverse hK D i j
  have h := ((lapse_gradient hK D k).mul_coefficient hV).mul_coefficient hB
  have h' := (flux_coeff hK D i j).mul_rate (trace_gradient hK D k)
  have h'' := ((lapse_value hK D).mul hV False.elim).mul_rate (inverse_gradient hK D k i j)
  refine ((h.add (h'.scale (1/2))).add h'').eventuallyEq (.of_forall fun s x => ?_)
  let r := R s
  filter_upwards [r.metric_smooth_near hK, (r.stationary hK).2] with u hu hs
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

end QG.Scalar.Geometry.Dirichlet.RateContinuity
