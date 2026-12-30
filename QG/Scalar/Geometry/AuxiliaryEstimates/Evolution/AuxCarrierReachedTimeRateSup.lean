import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicDefect
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicReadout

/-! The physical time-rate bound for the exact projected field from the
local reduced rows and the actual velocity compression defect. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxHeartbeats 1200000

open private evalMode_cylinderL2_add from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicReadout
open private normL1_finite from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedReadout
open private cutPrice_finite from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource

private theorem norm_reducedAcceleration_le_of_prices (c : Constants) (z : ReducedComponent → ℝ)
    (j : ReducedComponent) (w : ReducedRate → ℝ) (m : Axis → Index → ℝ)
    {K V D : ℝ} (hK : 0 ≤ K) (hV : 0 ≤ V)
    (hprincipal : ∀ i b, ‖reducedPrincipal z i b‖ ≤ K)
    (hquadratic : ∀ k l, ‖reducedQuadratic c z j k l‖ ≤ K)
    (hrate : ∀ k, ‖w k‖ ≤ V) (hderiv : ∀ i b, ‖m i b‖ ≤ D) :
    ‖reducedAcceleration c z j w m‖ ≤
      (Fintype.card Axis : ℝ) * (Fintype.card Index : ℝ) * (K * D) +
      (Fintype.card ReducedRate : ℝ)^2 * (K * V^2) := by
  unfold reducedAcceleration
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc
      _ ≤ ∑ i, ∑ b, ‖reducedPrincipal z i b * m i b‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ ≤ ∑ _ : Axis, ∑ _ : Index, K * D := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ => by
        rw [norm_mul]
        exact mul_le_mul (hprincipal i b) (hderiv i b) (norm_nonneg _) hK
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]
  · calc
      _ ≤ ∑ k, ∑ l, ‖reducedQuadratic c z j k l * (w k * w l)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ ≤ ∑ _ : ReducedRate, ∑ _ : ReducedRate, K * V^2 :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => by
          rw [norm_mul,norm_mul,pow_two]
          exact mul_le_mul (hquadratic k l) (mul_le_mul (hrate k) (hrate l) (norm_nonneg _) hV)
            (by positivity) hK
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,pow_two,mul_assoc]

/-- The exact time-rate readout on a reached slice is controlled by the
physical rate and shifted rate-derivative prices and the actual defect.
The constants depend only on coefficient bounds and the fixed index
sets. The estimate holds at every phase and point of the real fitted
chart, uniformly in the cutoff. -/
theorem norm_evalMode_cylinderCompressedField_timeRate_le {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    (s n : ℕ) (Q θ : ℝ) (x : Space3) (a : ReducedComponent → HarmonicLp 1)
    (u : CylinderReducedState) (j : ReducedComponent)
    (z : ReducedComponent → ℝ) (w : ReducedRate → ℝ) (m : Axis → Index → ℝ)
    {K V D η : ℝ} (hK : 0 ≤ K) (hV : 0 ≤ V)
    (ha : P.Fits s (configurationSources s n a u))
    (hM : ‖cylinderMassSource M s (configurationSources s n a u)‖ < 1)
    (hz : ∀ i, z ∈ eball (0 : ReducedComponent → ℝ) (P.radius i))
    (hval : ∀ i, evalMode Q (sourceDensity s (configurationSources s n a u i)) θ x = (z i : ℂ))
    (hrate : ∀ k, evalMode Q (intersectionDensity s (sourceRate s n u k)) θ x = (w k : ℂ))
    (hderiv : ∀ i b, evalMode Q (intersectionDensity s
      (sourceRateDerivative s n Q u i (b,j))) θ x = (m i b : ℂ))
    (hprincipal : ∀ i b, ‖reducedPrincipal z i b‖ ≤ K)
    (hquadratic : ∀ k l, ‖reducedQuadratic c z j k l‖ ≤ K)
    (hrateSup : ∀ k, ‖w k‖ ≤ V) (hderivSup : ∀ i b, ‖m i b‖ ≤ D)
    (hdefect :
      let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
      let e := cylinderCompressedField P M s n Q a u (.inr (0,j)) - f
      ‖(evalMode Q (fun l k => e (l,k)) θ x).re‖ ≤ η) (k : Index) :
    ‖(evalMode Q (fun l ξ => cylinderCompressedField P M s n Q a u (.inr (k,j)) (l,ξ)) θ x).re‖ ≤
      max D (η + (Fintype.card Axis : ℝ) * (Fintype.card Index : ℝ) * (K * D) +
        (Fintype.card ReducedRate : ℝ)^2 * (K * V^2)) := by
  induction k using Fin.cases with
  | zero =>
    let F := cylinderReducedAcceleration P s n Q a u j
    let f := accelerationToCylinder s F
    let v := cylinderCompressedField P M s n Q a u (.inr (0,j))
    let e := v - f
    have hProj : cylinderCut n v = v :=
      (cylinderTimeBlock_inverse_projected n _ hM (cylinderBeforeDivision P M s n Q a u j)).1
    have hfAE := cylinder_ae_section (accelerationToCylinder_ae s F)
    have hf : modeSourceNorm 0 1 (fun l ξ => f (l,ξ)) < ∞ := by
      rw [modeSourceNorm_congr_ae hfAE]
      exact (modeSourceNorm_order_mono (Nat.zero_le s) 1 _).trans_lt (normL1_finite s F.val.1)
    have hv : modeSourceNorm 0 1 (fun l ξ => v (l,ξ)) < ∞ := by
      rw [← hProj]
      exact (cutPrice_finite 0 n v).1
    have hAE (l : ℤ) : (fun ξ => e (l,ξ)) =ᵐ[volume]
        ((fun l ξ => v (l,ξ)) + (fun l ξ => (-1 : ℂ) * f (l,ξ))) l := by
      filter_upwards [cylinder_ae_section (Lp.coeFn_sub v f) l] with ξ h
      simpa only [Pi.sub_apply,Pi.add_apply,neg_one_mul,sub_eq_add_neg,e] using h
    have he : modeSourceNorm 0 1 (fun l ξ => e (l,ξ)) < ∞ := by
      rw [modeSourceNorm_congr_ae hAE]
      apply (modeSourceNorm_add_le _ le_rfl _ _).trans_lt
      rw [modeSourceNorm_const_mul]
      exact ENNReal.add_lt_top.mpr ⟨hv,ENNReal.mul_lt_top enorm_lt_top hf⟩
    have hsum := evalMode_cylinderL2_add Q θ x he hf
    rw [show e + f = v from sub_add_cancel _ _,evalMode_congr_ae Q θ x hfAE,
      eval_cylinderReducedAcceleration P s n Q θ x a u j z w m ha hz hval hrate hderiv] at hsum
    change ‖(evalMode Q (fun l ξ => v (l,ξ)) θ x).re‖ ≤ _
    rw [hsum,Complex.add_re,Complex.ofReal_re]
    refine ((norm_add_le _ _).trans (add_le_add hdefect
      (norm_reducedAcceleration_le_of_prices c z j w m hK hV hprincipal hquadratic hrateSup hderivSup))).trans ?_
    rw [← add_assoc]
    exact le_max_right _ _
  | succ i =>
    let v := cylinderCutDerivative Q n i (u (.inr (0,j)))
    have hProj : cylinderCut n v = v := cylinderCut_cutDerivative Q n i _
    have he : evalMode Q (fun l ξ => v (l,ξ)) θ x = (m i 0 : ℂ) :=
      (by simpa only [hProj] using
        (evalMode_congr_ae Q θ x (cylinderCutToRate_density s n v)).symm.trans (hderiv i 0))
    change ‖(evalMode Q (fun l ξ => v (l,ξ)) θ x).re‖ ≤ _
    rw [he,Complex.ofReal_re]
    exact (hderivSup i 0).trans (le_max_left _ _)

end QG.Scalar.Geometry.AuxiliaryPrice
