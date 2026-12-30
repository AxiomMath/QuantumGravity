import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierEndCharge

/-! The canonical momenta are analytic in the configuration and linear
in its physical first derivatives on a fixed near-flat chart. -/

noncomputable section
open Filter Metric Set QG.ScalarModel QG.Canonical
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice
open Gauge

open private EndConfig EndJet endJetColumn endSpatial endShift endLapse endSecondForm
  endMomentum endSpatial_zero endLapse_zero endConfig endJet reducedMetric_endConfig
  endMomentum_eq from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierEndCharge

private theorem analyticAt_endMetric (i j : Index) :
    AnalyticAt ℝ (fun z : EndConfig => reducedMetric z i j) 0 := by
  change AnalyticAt ℝ (fun z : EndConfig => flat4 i j + z (.inl (i,j))) 0
  let A : EndConfig →L[ℝ] ℝ := ContinuousLinearMap.proj (.inl (i,j))
  have hA := A.analyticAt (0 : EndConfig)
  change AnalyticAt ℝ (fun z : EndConfig => z (.inl (i,j))) 0 at hA
  exact analyticAt_const.fun_add hA

private theorem analyticAt_endDet {M : EndConfig → Mat3}
    (hM : ∀ i j, AnalyticAt ℝ (fun z => M z i j) 0) :
    AnalyticAt ℝ (fun z => (M z).det) 0 := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul
    (Finset.analyticAt_fun_prod _ fun i _ => hM (σ i) i)

private theorem analyticAt_endSpatialInv (i j : Axis) :
    AnalyticAt ℝ (fun z : EndConfig => (endSpatial z)⁻¹ i j) 0 := by
  have hSpatial (i j : Axis) : AnalyticAt ℝ (fun z => endSpatial z i j) 0 :=
    analyticAt_endMetric i.succ j.succ
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((analyticAt_endDet hSpatial).inv
    (show (endSpatial 0).det ≠ 0 by simp [endSpatial_zero])).fun_mul
  apply analyticAt_endDet
  intro a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact analyticAt_const
  · simpa only [Matrix.updateRow_ne ha] using hSpatial a b

private theorem analyticAt_endShift (k : Axis) : AnalyticAt ℝ (endShift k) 0 := by
  change AnalyticAt ℝ (fun z => ∑ i : Axis, (endSpatial z)⁻¹ k i * reducedMetric z 0 i.succ) 0
  exact Finset.analyticAt_fun_sum _ fun i _ => (analyticAt_endSpatialInv k i).fun_mul
    (analyticAt_endMetric 0 i.succ)

private theorem analyticAt_endSqrt {f : EndConfig → ℝ} (hf : AnalyticAt ℝ f 0)
    (h0 : 0 < f 0) : AnalyticAt ℝ (fun z => Real.sqrt (f z)) 0 := by
  have hLog : AnalyticAt ℝ Real.log (f 0) := analyticAt_id.log h0
  have he : AnalyticAt ℝ (fun z => Real.exp (Real.log (f z) * (1 / 2))) 0 :=
    analyticAt_rexp.comp ((hLog.comp hf).fun_mul analyticAt_const)
  refine he.congr ?_
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds h0)] with z hz
  exact ((Real.sqrt_eq_rpow _).trans (Real.rpow_def_of_pos hz _)).symm

private theorem analyticAt_endLapse : AnalyticAt ℝ endLapse 0 := by
  have h0 : reducedInverse 0 0 0 = -1 := by rw [reducedInverse_zero]; simp
  exact analyticAt_endSqrt (((analyticAt_reducedInverse 0 0).inv (by rw [h0]; norm_num)).fun_neg)
    (by change 0 < -(reducedInverse 0 0 0)⁻¹; rw [h0]; norm_num)

private theorem analyticAt_endVolume :
    AnalyticAt ℝ (fun z => Real.sqrt (endSpatial z).det) 0 :=
  analyticAt_endSqrt (analyticAt_endDet fun i j => analyticAt_endMetric i.succ j.succ)
    (by simp [endSpatial_zero])

private theorem analyticAt_endSecondForm (i j : Axis) (w : EndJet) :
    AnalyticAt ℝ (fun z => endSecondForm z i j w) 0 := by
  have hShiftRate (a k : Axis) : AnalyticAt ℝ
      (fun z => (fderiv ℝ (endShift k) z) (endJetColumn a.succ w)) 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ (endJetColumn a.succ w)).analyticAt _).comp
      (analyticAt_endShift k).fderiv
  have hDen := (analyticAt_const.fun_mul analyticAt_endLapse).inv
    (show 2 * endLapse 0 ≠ 0 by rw [endLapse_zero]; norm_num)
  simp only [endSecondForm, smul_apply, smul_eq_mul,
    sub_apply, sum_apply, ContinuousLinearMap.proj_apply,
    add_apply, ContinuousLinearMap.comp_apply]
  exact hDen.fun_mul (analyticAt_const.fun_sub (Finset.analyticAt_fun_sum _ fun k _ =>
    (((analyticAt_endShift k).fun_mul analyticAt_const).fun_add
      ((analyticAt_endMetric k.succ j.succ).fun_mul (hShiftRate i k))).fun_add
      ((analyticAt_endMetric i.succ k.succ).fun_mul (hShiftRate j k))))

private theorem analyticAt_endMomentum (c : Constants) (i j : Axis) (w : EndJet) :
    AnalyticAt ℝ (fun z => endMomentum c z i j w) 0 := by
  simp only [endMomentum, smul_apply, smul_eq_mul,
    sub_apply, sum_apply]
  exact (analyticAt_endVolume.fun_mul (g := fun _ => c.gamma⁻¹) analyticAt_const
    |>.congr (Eventually.of_forall fun _ => (div_eq_mul_inv _ _).symm)).fun_mul
    ((Finset.analyticAt_fun_sum _ fun l _ => (analyticAt_endSpatialInv l j).fun_mul
      (Finset.analyticAt_fun_sum _ fun k _ => (analyticAt_endSpatialInv i k).fun_mul
        (analyticAt_endSecondForm k l w))).fun_sub
      ((analyticAt_endSpatialInv i j).fun_mul (Finset.analyticAt_fun_sum _ fun k _ =>
        Finset.analyticAt_fun_sum _ fun l _ => (analyticAt_endSpatialInv k l).fun_mul
          (analyticAt_endSecondForm k l w))))

private def endScalarMomentum (z : EndConfig) : EndJet →L[ℝ] ℝ :=
  (Real.sqrt (endSpatial z).det / endLapse z) •
    (ContinuousLinearMap.proj (0, .inr ()) -
      ∑ k : Axis, endShift k z • ContinuousLinearMap.proj (k.succ, .inr ()))

private theorem analyticAt_endScalarMomentum (w : EndJet) :
    AnalyticAt ℝ (fun z => endScalarMomentum z w) 0 := by
  simp only [endScalarMomentum, smul_apply, smul_eq_mul,
    sub_apply, sum_apply, ContinuousLinearMap.proj_apply]
  exact (analyticAt_endVolume.fun_div analyticAt_endLapse (by rw [endLapse_zero]; exact one_ne_zero)).fun_mul
    (analyticAt_const.fun_sub (Finset.analyticAt_fun_sum _ fun k _ =>
      (analyticAt_endShift k).fun_mul analyticAt_const))

private theorem endScalarMomentum_eq (Z : Development) (p : Four) :
    endScalarMomentum (endConfig Z p) (endJet Z p) = scalarPi Z p := by
  simp [endScalarMomentum, endJet, carrierField, endSpatial, endLapse, endShift,
    scalarPi, reducedMetric_endConfig]

/-- The momentum coefficients in the same metric and scalar chart as the
reduced evolution. The right input is one coordinate of the first jet. -/
def carrierMomentumCoefficient (c : Constants) (s : (Axis × Axis) ⊕ Unit)
    (k : ReducedRate) (z : ReducedComponent → ℝ) : ℝ :=
  Sum.elim (fun ij : Axis × Axis => endMomentum c z ij.1 ij.2 (Pi.single k 1))
    (fun _ => endScalarMomentum z (Pi.single k 1)) s

theorem analyticAt_carrierMomentumCoefficient (c : Constants)
    (s : (Axis × Axis) ⊕ Unit) (k : ReducedRate) :
    AnalyticAt ℝ (carrierMomentumCoefficient c s k) 0 := by
  cases s with
  | inl ij => exact analyticAt_endMomentum c ij.1 ij.2 (Pi.single k 1)
  | inr u => exact analyticAt_endScalarMomentum (Pi.single k 1)

theorem exists_carrierMomentum_eq_sum (c : Constants) :
    ∃ ε > 0, ∀ {Z : Development} {p : Four},
      ‖fun j => carrierField Z j p‖ < ε →
      ContDiffAt ℝ 2 Z.1 p → ContDiffAt ℝ 2 Z.2 p →
      ∀ s : (Axis × Axis) ⊕ Unit,
        Sum.elim (fun ij : Axis × Axis => densitized c Z.1 p ij.1 ij.2) (fun _ => scalarPi Z p) s =
          ∑ k : ReducedRate, carrierMomentumCoefficient c s k (fun j => carrierField Z j p) *
            d4 (carrierField Z k.2) k.1 p := by
  have hNear : ∀ᶠ z : EndConfig in 𝓝 0, ∀ i, DifferentiableAt ℝ (endShift i) z :=
    eventually_all.mpr fun i => (analyticAt_endShift i).eventually_analyticAt.mono
      fun _ h => h.differentiableAt
  obtain ⟨ε,hε,hNear⟩ := Metric.mem_nhds_iff.mp hNear
  refine ⟨ε,hε,?_⟩
  intro Z p hSmall hg hφ s
  have hShift := hNear (mem_ball_zero_iff.mpr hSmall)
  have hLinear (A : EndJet →L[ℝ] ℝ) :
      A (endJet Z p) = ∑ k : ReducedRate, A (Pi.single k 1) * endJet Z p k := by
    have hBasis : (∑ k : ReducedRate, endJet Z p k • Pi.single k (1 : ℝ)) = endJet Z p := by
      exact (pi_eq_sum_univ' (endJet Z p)).symm
    conv_lhs => rw [← hBasis, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul,smul_eq_mul,mul_comm]
  cases s with
  | inl ij =>
    exact (endMomentum_eq c hg hφ hShift ij.1 ij.2).symm.trans
      (hLinear (endMomentum c (endConfig Z p) ij.1 ij.2))
  | inr u =>
    exact (endScalarMomentum_eq Z p).symm.trans (hLinear (endScalarMomentum (endConfig Z p)))

end QG.Scalar.Geometry.AuxiliaryPrice
