import QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointFourier

/-! The half-power near-band estimate and the exact three-dimensional
low-frequency integration, with Gram correction on real coefficients. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped ComplexConjugate SchwartzMap

namespace QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel Boson Boson.Labels Canonical Canonical.StationSources
open private momentum_amplitude from QG.Scalar.Geometry.Flow.LabelHessianEnergy
open private momentumSlice_valid from QG.Boson.Labels

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

private def infraredBallWeight (r : ℝ) : Space3 → ℝ :=
  (ball (0 : Space3) r).indicator (fun k => ‖k‖⁻¹)

def grazingInfraredBallMass : ℝ :=
  ∫ k, infraredBallWeight 1 k

theorem grazingInfraredBallMass_nonneg : 0 ≤ grazingInfraredBallMass := by
  apply integral_nonneg
  exact Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr (norm_nonneg _))

private theorem infraredBallWeight_integrable (r : ℝ) :
    Integrable (infraredBallWeight r) := by
  unfold infraredBallWeight
  rw [integrable_indicator_iff measurableSet_ball]
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1) ?_ ?_
    (.of_forall fun k => ?_) (by fun_prop)
  · rw [finrank_euclideanSpace_fin]; decide
  · rw [finrank_euclideanSpace_fin]; norm_num
  · rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), Real.rpow_neg_one, one_mul]

private theorem infraredBallWeight_scale {r : ℝ} (hr : 0 < r) :
    (∫ k, infraredBallWeight r k) = r ^ 2 * grazingInfraredBallMass := by
  let f := infraredBallWeight r
  have he (k : Space3) : f k = r⁻¹ * infraredBallWeight 1 (r⁻¹ • k) := by
    have hnorm : ‖r⁻¹ • k‖ = r⁻¹ * ‖k‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    unfold f infraredBallWeight
    simp only [indicator, mem_ball_zero_iff, hnorm]
    have hh : r⁻¹ * ‖k‖ < 1 ↔ ‖k‖ < r := by
      rw [inv_mul_eq_div, div_lt_iff₀ hr, one_mul]
    simp only [hh]
    by_cases hk : ‖k‖ < r
    · simp only [hk, ↓reduceIte, mul_inv_rev, inv_inv]
      field_simp
    · simp [hk]
  change (∫ k, f k) = _
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg _ _ _
    (hR := inv_nonneg.mpr hr.le), finrank_euclideanSpace_fin, inv_pow, inv_inv, smul_eq_mul]
  dsimp only [grazingInfraredBallMass]
  field_simp

private theorem sq_integrable {f : Amp} (hf : Amplitude f) : Integrable (ScalarModel.sq f) := by
  unfold ScalarModel.sq
  exact integrable_finsetSum _ (fun i _ =>
    (memLp_two_iff_integrable_sq_norm (hf.1 i).aestronglyMeasurable).mp (hf.1 i))

private theorem integral_sq {f : Amp} (hf : Amplitude f) : (∫ k, ScalarModel.sq f k) = normAmp f ^ 2 := by
  have h : pairAmp f f = ((∫ k, ScalarModel.sq f k : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    refine .of_forall (fun k => ?_)
    simp only [ScalarModel.sq, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [pair_norm_sq hf, ← Complex.ofReal_pow] at h
  exact (Complex.ofReal_injective h).symm

private theorem sq_momentumWeight (f : Amp) (k : Space3) :
    ScalarModel.sq (weightedAmp f momentumWeight) k = ‖k‖⁻¹ * ScalarModel.sq f k := by
  unfold ScalarModel.sq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [weightedAmp, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    momentumWeight, positionWeight, inv_pow, Real.sq_sqrt (norm_nonneg k)]

/-- Above radius `r`, the negative half-power costs at most `1/√r`.
Inside the ball, the exact weighted volume is quadratic in `r`. -/
theorem grazingInfrared_split {f : Amp} (hf : Amplitude f)
    (hg : Amplitude (weightedAmp f momentumWeight)) {r A : ℝ}
    (hr : 0 < r) (h : ∀ k, ‖k‖ < r → ∀ i, ‖f k i‖ ≤ A) :
    normAmp (weightedAmp f momentumWeight) ^ 2 ≤
      r⁻¹ * normAmp f ^ 2 + ((Fintype.card Component : ℝ) * grazingInfraredBallMass) * r ^ 2 * A ^ 2 := by
  let m : ℝ := Fintype.card Component
  have hPoint (k : Space3) : ScalarModel.sq (weightedAmp f momentumWeight) k ≤
      r⁻¹ * ScalarModel.sq f k + (m * A ^ 2) * infraredBallWeight r k := by
    rw [sq_momentumWeight]
    have hs : 0 ≤ ScalarModel.sq f k := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    by_cases hk : ‖k‖ < r
    · have hsq : ScalarModel.sq f k ≤ m * A ^ 2 := by
        calc
          _ ≤ ∑ _ : Component, A ^ 2 :=
            Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h k hk i) 2)
          _ = _ := by simp [m, nsmul_eq_mul]
      rw [infraredBallWeight, indicator_of_mem (mem_ball_zero_iff.mpr hk), mul_comm (m * A ^ 2)]
      exact (mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (norm_nonneg k))).trans
        (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hr.le) hs))
    · rw [infraredBallWeight, indicator_of_notMem (fun hmem => hk (mem_ball_zero_iff.mp hmem)),
        mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (hr.trans_le (le_of_not_gt hk)) hr).2 (le_of_not_gt hk)) hs
  have hint := integral_mono (sq_integrable hg)
    (((sq_integrable hf).const_mul r⁻¹).add ((infraredBallWeight_integrable r).const_mul (m * A ^ 2))) hPoint
  simp only [Pi.add_apply] at hint
  rw [integral_add ((sq_integrable hf).const_mul r⁻¹)
    ((infraredBallWeight_integrable r).const_mul (m * A ^ 2)), integral_const_mul, integral_const_mul,
    integral_sq hf, integral_sq hg, infraredBallWeight_scale hr] at hint
  exact hint.trans_eq (by dsimp only [m]; ring)

variable {c : Constants} {x : Realized c} {w : Field x}

/-- Given the installed skew pairing, the pointwise bound on the low
ball supplies the joint inverse half-power estimate. `D` measures the
low-frequency pointwise price after multiplication by `K√K`. -/
theorem grazingInfrared_of_lowPointwise (E : BumpFrame w) {L K η D : ℝ}
    (hL : 0 < L) (hK : 0 < K) (hη : 0 < η)
    (axes : ∀ j, E.frame.q j = dilate L (E.q K j) ∧ E.frame.p j = dilate L (E.p K j))
    (low : ∀ a k, ‖k‖ < η * K → ∀ i,
      (K * Real.sqrt K) * ‖grazingTensorFourier E a k i‖ ≤ D * grazingSlotNorm a) :
    GrazingTensorInfrared E K
      (Real.sqrt (η⁻¹ + ((Fintype.card Component : ℝ) * grazingInfraredBallMass) * η ^ 2 * D ^ 2)) := by
  intro a
  let f := grazingTensorFourier E a
  let g := weightedAmp f momentumWeight
  let V := grazingSlotNorm a
  let U := (Fintype.card Component : ℝ) * grazingInfraredBallMass
  let A := D * V / (K * Real.sqrt K)
  have hKS : 0 < K * Real.sqrt K := mul_pos hK (Real.sqrt_pos.mpr hK)
  have hNorm : normAmp f = V := grazingTensorFourier_norm E hL hK axes a
  have hU : 0 ≤ U := mul_nonneg (by positivity) grazingInfraredBallMass_nonneg
  have hf : Amplitude f := momentum_amplitude (grazingTensorSlice E a)
  have hg : Amplitude g := momentumSlice_valid (grazingTensorSlice E a)
  have hb := grazingInfrared_split hf hg (mul_pos hη hK) (fun k hk i =>
    (le_div_iff₀ hKS).2 (by simpa only [mul_comm (K * Real.sqrt K)] using low a k hk i))
  change Real.sqrt K * normAmp g ≤ Real.sqrt (η⁻¹ + U * η ^ 2 * D ^ 2) * V
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow, mul_pow, Real.sq_sqrt hK.le, Real.sq_sqrt
    (add_nonneg (inv_nonneg.mpr hη.le) (mul_nonneg (mul_nonneg hU (sq_nonneg η)) (sq_nonneg D)))]
  rw [hNorm] at hb
  apply (mul_le_mul_of_nonneg_left hb hK.le).trans_eq
  change K * ((η * K)⁻¹ * V ^ 2 + U * (η * K) ^ 2 * A ^ 2) = _
  dsimp only [A]
  rw [div_pow, mul_pow K (Real.sqrt K), Real.sq_sqrt hK.le]
  field_simp
  simp only [V, grazingSlotNorm]

end QG.Scalar.Laboratory.NativePilotAdmission
