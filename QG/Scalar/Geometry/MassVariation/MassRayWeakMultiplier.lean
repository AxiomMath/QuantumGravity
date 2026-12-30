import QG.Scalar.Geometry.MassVariation.MassRayMultiplierAffine
import QG.Scalar.Geometry.MassVariation.MassRayStationarySecant

/-! The actual weak stationarity map changes by exactly the saddle
Hessian when only the lapse and shift are changed. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2000000

open private weakDensity_eq_paramS planeInputs_continuous_of_smooth_direction coordinates_values from
  QG.Scalar.Geometry.MassVariation.MassRayWeakHessianPairing
open private canonicalKernel_continuous_of_plane from QG.Scalar.Geometry.MassVariation.MassRayStationarySecant
open private paramS paramS_continuousAt from QG.Scalar.Geometry.Dirichlet.PerturbMixed
open private jet_zero_outside from QG.Scalar.Geometry.Dirichlet.PerturbNearby

@[reducible] private local instance multiplierSaddleNormedSpace : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

@[reducible] private local instance multiplierSaddleInnerProduct : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

/-- For a change of lapse and shift alone, the full averaged weak
Jacobian equals the base Hessian applied to that change. This is an exact
identity in Lebesgue measure against every compact physical test. -/
theorem weakVariation_sub_eq_multiplier_hessian {c : Constants} {y : Amp} {a d w : Aux}
    (hr : Energy.RegularPoint c y a) (hy : SmoothEnergy y)
    (ha : ∀ f ∈ auxFields a, ContDiff ℝ 2 f) (hd : ∀ f ∈ auxFields d, ContDiff ℝ 2 f)
    (hm : ∀ x, IsMultiplierJet (auxiliaryJetAt d x)) (hw : QG.ScalarModel.variation w) :
    weakVariation c y (a + d) w - weakVariation c y a w =
      ∫ x, auxiliaryKernelDensity (canonicalHessianKernel c y a) d w x := by
  let B := planeInputs c y a d w
  let F (t : ℝ) (x : Space3) :=
    fderiv ℝ (densityAtJet c (baseDensityValues c y (a+t • d) x)
      (baseDensityRates c y (a+t • d) x)) 0 (auxiliaryJetAt w x)
  have hB : Continuous B := planeInputs_continuous_of_smooth_direction hr hy ha hd hw
  have hMetric (x : Space3) : 0 < (baseDensityValues c y a x).metric.det := (hr.positive x).det_pos
  have hpos (t : ℝ) (x : Space3) : 0 < paramPlaneDet ((t,0),B x) := by
    have he : (valuesOfJet (paramPlaneJet ((t,0),B x))).metric = 0 := by
      ext i j
      simp [B, planeInputs, paramPlaneJet, valuesOfJet, (hm x none).1]
    simp only [paramPlaneDet, DensityValues.shiftBy, he, smul_zero, add_zero]
    change 0 < (DensityValues.ofCoords (B x).1).metric.det
    rw [show (DensityValues.ofCoords (B x).1) = baseDensityValues c y a x from
      coordinates_values _]
    exact hMetric x
  have hCont (t : ℝ) : Continuous (F t) := by
    simp_rw [F, weakDensity_eq_paramS hr ha hd t _ (hpos t _)]
    let Q (x : Space3) : ParamPlane := ((t,0), B x)
    change Continuous (paramS c ∘ Q)
    have hQ : Continuous Q := (continuous_const (y := (t, (0 : ℝ)))).prodMk hB
    exact continuous_iff_continuousAt.mpr fun x =>
      (paramS_continuousAt c (p := Q x) (hpos t x)).comp hQ.continuousAt
  have hInt (t : ℝ) : Integrable (F t) := by
    apply (hCont t).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (auxiliarySupport_compact hw)
    intro x hx
    have hz : auxiliaryJetAt w x = 0 := funext fun i => jet_zero_outside hx i
    simp only [F, hz, map_zero]
  have hpoint (x : Space3) :
      F 1 x - F 0 x = auxiliaryKernelDensity (canonicalHessianKernel c y a) d w x := by
    let H := baseDensityValues c y a x
    let R := baseDensityRates c y a x
    let m := auxiliaryJetAt d x
    let v := auxiliaryJetAt w x
    have hV : baseDensityValues c y (a + d) x = H.shiftBy (valuesOfJet m) 1 := by
      simpa only [baseDensityValues, H, m, valuesOfJet_at, one_smul] using densityValues_affine c (Energy.data y) a d 1 x
    have hD : baseDensityRates c y (a + d) x = R.shiftBy (ratesOfJet m) 1 := by
      simpa only [baseDensityRates, R, m, ratesOfJet_at, one_smul] using densityRates_affine c (Energy.data y) a d 1 x
        (fun f hf => (ha f hf).differentiable (by norm_num) x)
        (fun f hf => (hd f hf).differentiable (by norm_num) x)
        (fun i j => (hr.metric i j).differentiable (by norm_num) x)
    have hshift : densityAtJet c (H.shiftBy (valuesOfJet m) 1) (R.shiftBy (ratesOfJet m) 1) =
        fun p => densityAtJet c H R (p + m) := by
      funext p
      rw [add_comm p m, densityAtJet_shift_base]
    simp only [F, one_smul, zero_smul, add_zero, hV, hD, hshift]
    rw [fderiv_comp_add_right, zero_add, densityAtJet_fderiv_multiplier_sub c H R (hMetric x) m v (hm x)]
    exact densityJet_hessian_expand c H R m v
  have he : weakVariation c y (a+d) w - weakVariation c y a w = (∫ x, F 1 x) - ∫ x, F 0 x := by
    simp only [weakVariation, F, one_smul, zero_smul, add_zero]
  rw [he, ← integral_sub (hInt 1) (hInt 0)]
  exact integral_congr_ae (.of_forall hpoint)

/-- The same exact lapse-shift difference is the original weak saddle
operator on the completed direction. -/
theorem weakVariation_sub_eq_weakHessian_multiplier {c : Constants} {y : Amp} {a d : Aux}
    (hr : Energy.RegularPoint c y a) (hy : SmoothEnergy y)
    (ha : ∀ f ∈ auxFields a, ContDiff ℝ 2 f) (hd : ∀ f ∈ auxFields d, ContDiff ℝ 2 f)
    (hm : ∀ x, IsMultiplierJet (auxiliaryJetAt d x))
    (K : WeakHessianCoefficients)
    (hK : ∀ i j, K.kernel i j =ᵐ[volume] canonicalHessianKernel c y a i j)
    (u : AuxiliarySlot → ScalarCompletion 6) (hu : ∀ q x, dirichletValue 4 (u q) x = auxiliarySlot d q x)
    (v : TestAux) (hv : compactAux v) :
    weakVariation c y (a + d) (testAux v) - weakVariation c y a (testAux v) =
      ⟪weakHessianOperator K (strongAuxiliaryForget u), includeWeakAux v⟫_ℝ := by
  rw [weakHessianOperator_apply_strong_test K _ (canonicalKernel_continuous_of_plane hr
    (planeInputs_continuous_of_smooth_direction hr hy ha hd hv)) hK u d hu v hv]
  exact weakVariation_sub_eq_multiplier_hessian hr hy ha hd hm hv

open private compactAuxSubmodule includeCompactWeak dense_includeCompactWeak from
  QG.Scalar.Geometry.MassVariation.MassRayWideWeakInverse

/-- An invertible reference saddle controls the weak Dirichlet norm of a
pure multiplier correction of a stationary endpoint. The bound uses the
full frozen-multiplier residual in the same weak Hilbert space. -/
theorem weakMultiplierCorrection_norm_le {c : Constants} {y : Amp} {a d : Aux}
    (hr : Energy.RegularPoint c y a) (hy : SmoothEnergy y)
    (ha : ∀ f ∈ auxFields a, ContDiff ℝ 2 f) (hd : ∀ f ∈ auxFields d, ContDiff ℝ 2 f)
    (hm : ∀ x, IsMultiplierJet (auxiliaryJetAt d x))
    (hstat : Energy.Stationary c y 0 (a+d))
    (K : WeakHessianCoefficients)
    (hK : ∀ i j, K.kernel i j =ᵐ[volume] canonicalHessianKernel c y a i j)
    (u : AuxiliarySlot → ScalarCompletion 6) (hu : ∀ q x, dirichletValue 4 (u q) x = auxiliarySlot d q x)
    (R : WeakAuxiliary)
    (hR : ∀ (v : TestAux), compactAux v →
      ⟪R, includeWeakAux v⟫_ℝ = weakVariation c y a (testAux v))
    (T : WeakAuxiliary ≃L[ℝ] WeakAuxiliary) {C e : ℝ}
    (hC : 0 ≤ C) (he : C * e ≤ 1 / 2)
    (hInv : ∀ z, ‖T.symm z‖ ≤ C * ‖z‖)
    (hDiff : ‖T.toContinuousLinearMap - weakHessianOperator K‖ ≤ e) :
    ‖strongAuxiliaryForget u‖ ≤ 2 * C * ‖R‖ := by
  let z := strongAuxiliaryForget u
  have hEq : weakHessianOperator K z = -R := by
    apply (ext_inner_right ℝ)
    intro v
    refine dense_includeCompactWeak.induction_on v
      (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
    intro v
    change ⟪weakHessianOperator K z, includeWeakAux v.val⟫_ℝ = ⟪-R, includeWeakAux v.val⟫_ℝ
    rw [← weakVariation_sub_eq_weakHessian_multiplier hr hy ha hd hm K hK u hu v.val v.property,
      stationary_compact_weak_zero hstat hy v.val v.property, zero_sub, inner_neg_left, hR v.val v.property]
  let L : WeakAuxiliary →L[ℝ] WeakAuxiliary := T.toContinuousLinearMap - weakHessianOperator K
  have hL : ‖L‖ ≤ e := hDiff
  have hBound : ‖L z‖ ≤ e * ‖z‖ :=
    (L.le_opNorm z).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg z))
  have hT : T z = L z + -R := by
    change T z = (T.toContinuousLinearMap - weakHessianOperator K) z + -R
    rw [sub_apply, ContinuousLinearEquiv.coe_coe, hEq, sub_add_cancel]
  have hNorm : ‖T z‖ ≤ e * ‖z‖ + ‖R‖ := by
    rw [hT]
    calc
      ‖L z + -R‖ ≤ ‖L z‖ + ‖-R‖ := norm_add_le _ _
      _ ≤ e * ‖z‖ + ‖R‖ := add_le_add hBound (norm_neg R).le
  have hz := (hInv (T z)).trans (mul_le_mul_of_nonneg_left hNorm hC)
  rw [T.symm_apply_apply, mul_add, ← mul_assoc] at hz
  have hprice := mul_le_mul_of_nonneg_right he (norm_nonneg z)
  have hsmall : ‖z‖ ≤ (1/2) * ‖z‖ + C * ‖R‖ := hz.trans (add_le_add_left hprice _)
  change ‖z‖ ≤ _
  linarith only [hsmall]

end QG.Scalar.Geometry.Dirichlet
