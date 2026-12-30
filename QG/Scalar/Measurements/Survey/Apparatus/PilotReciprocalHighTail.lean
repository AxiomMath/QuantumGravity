import QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalExterior

/-! Sum high-frequency column estimates on the original real bank and
transfer them through its Gram correction. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical SchwartzMap

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel Boson Boson.Labels Canonical Canonical.StationSources QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private rawTensorFourier_eq_sum from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredGram
open private sq_integrable integral_sq from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredSplit

set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem normSq_sum_real {I : Type} [Fintype I] (a : I → ℝ) (f : I → ℂ) :
    ‖∑ i, (a i : ℂ) * f i‖ ^ 2 ≤ grazingSlotNorm a ^ 2 * ∑ i, ‖f i‖ ^ 2 := by
  rw [grazingSlotNorm, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (a i))]
  have h : ‖∑ i, (a i : ℂ) * f i‖ ≤ ∑ i, |a i| * ‖f i‖ := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
      norm_sum_le Finset.univ (fun i => (a i : ℂ) * f i)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by
    simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => |a i|) (fun i => ‖f i‖))

private theorem xWeight_two_norm (f : Amp) (k : Space3) (i : Component) :
    ‖xWeight 2 f k i‖ = (1 + ‖k‖ ^ 2) * ‖f k i‖ := by
  simp only [xWeight, weightedAmp, Pi.smul_apply, norm_smul, bracket,
    Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖k‖ ^ 2),
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖k‖ ^ 2)]

private theorem bracket_sq_bound {K : ℝ} (hK : 1 ≤ K) (k : Space3) :
    1 + ‖k‖ ^ 2 ≤ K ^ 2 * (1 + ‖k‖ / K) ^ 2 := by
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hid : K * (1 + ‖k‖ / K) = K + ‖k‖ := by field_simp
  rw [← mul_pow, hid]
  nlinarith only [hK, norm_nonneg k, mul_nonneg hKpos.le (norm_nonneg k),
    mul_nonneg (sub_nonneg.mpr hK) (by linarith only [hK] : 0 ≤ K + 1)]

/-- The squared order-two Fourier norm over the exterior of the stated
radial cutoff, measured in Lebesgue volume in the unscaled tensor coordinates. -/
def GrazingTensorHighTail {c : Constants} {x : Realized c} {w : Field x}
    (E : BumpFrame w) (K radius D : ℝ) : Prop :=
  ∀ a, (∫ k in {k : Space3 | radius * K ≤ ‖k‖}, ScalarModel.sq
      (xWeight 2 (grazingTensorFourier E a)) k) ≤ (K ^ 2 * D * grazingSlotNorm a) ^ 2

theorem grazingRawTensorFourier_exterior {n : ℕ} (T : Fin n → TT) (a : Fin n → ℝ)
    {K A : ℝ} (hK : 1 ≤ K) {U : Set Space3}
    (columns : ∀ j i,
      IntegrableOn (fun k => ((1 + ‖k‖ / K)^2 * ‖fourierSlice (T j, 0) k i‖)^2) U ∧
      (∫ k in U, ((1 + ‖k‖ / K)^2 * ‖fourierSlice (T j, 0) k i‖)^2) ≤ A ^ 2) :
    (∫ k in U, ScalarModel.sq (xWeight 2 (rawTensorFourier T a)) k) ≤
      K ^ 4 * (grazingSlotNorm a ^ 2 * ((Fintype.card Component : ℝ) * ((n : ℝ) * A ^ 2))) := by
  let col (i : Component) (j : Fin n) (k : Space3) :=
    ((1 + ‖k‖ / K)^2 * ‖fourierSlice (T j, 0) k i‖)^2
  let s := K^4 * grazingSlotNorm a^2
  let major (k : Space3) := s * ∑ i : Component, ∑ j : Fin n, col i j k
  have hCols (i : Component) : IntegrableOn (fun k => ∑ j, col i j k) U :=
    integrable_finsetSum _ (fun j _ => (columns j i).1)
  have hMaj : IntegrableOn major U :=
    (integrable_finsetSum _ (fun i _ => hCols i)).const_mul s
  have hPoint (k : Space3) :
      ScalarModel.sq (xWeight 2 (rawTensorFourier T a)) k ≤ major k := by
    rw [ScalarModel.sq]
    change _ ≤ s * ∑ i : Component, ∑ j, col i j k
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [xWeight_two_norm]
    have he : rawTensorFourier T a k i = ∑ j, (a j : ℂ) * fourierSlice (T j, 0) k i := by
      rw [rawTensorFourier_eq_sum]
      simp only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul]
    calc
      _ ≤ (K ^ 2 * ((1 + ‖k‖ / K) ^ 2 * ‖rawTensorFourier T a k i‖)) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity) _ 2
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (bracket_sq_bound hK k) (norm_nonneg _)
      _ = K^4 * ((1 + ‖k‖ / K)^2)^2 * ‖rawTensorFourier T a k i‖^2 := by ring
      _ ≤ K^4 * ((1 + ‖k‖ / K)^2)^2 *
          (grazingSlotNorm a^2 * ∑ j, ‖fourierSlice (T j, 0) k i‖^2) :=
        mul_le_mul_of_nonneg_left (he ▸ normSq_sum_real a (fun j => fourierSlice (T j, 0) k i))
          (by positivity)
      _ = _ := by simp only [s, col, mul_pow, ← Finset.mul_sum]; ring
  calc
    _ ≤ ∫ k in U, major k := by
      apply integral_mono_of_nonneg (.of_forall fun k => ?_) hMaj (.of_forall hPoint)
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    _ = s * ∑ i : Component, ∑ j : Fin n, ∫ k in U, col i j k := by
      change (∫ k in U, s * ∑ i : Component, ∑ j, col i j k) = _
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => hCols i)]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum _ (fun j _ => (columns j i).1)
    _ ≤ s * ∑ _ : Component, ∑ _ : Fin n, A^2 := by
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (columns j i).2)
        (by dsimp [s]; positivity)
    _ = _ := by simp [s, nsmul_eq_mul]; ring

variable {c : Constants} {x : Realized c} {w : Field x}

/-- The exact installed Gram controls the bounded-frequency contribution;
the weighted tail supplies the remaining part of the ordinary norm. -/
theorem grazingTensorHigh_of_tail (E : BumpFrame w) {L K radius D : ℝ}
    (hL : 0 < L) (hK : 1 ≤ K)
    (axes : ∀ j, E.frame.q j = dilate L (E.q K j) ∧ E.frame.p j = dilate L (E.p K j))
    (tail : GrazingTensorHighTail E K radius D) :
    GrazingTensorHigh E K (Real.sqrt (Real.sqrt ((1 + radius ^ 2)^2 + D^2))) := by
  intro a
  let f := grazingTensorFourier E a
  let U : Set Space3 := {k | radius * K ≤ ‖k‖}
  let C := (1 + radius ^ 2) * K ^ 2
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hU : MeasurableSet U := isClosed_le continuous_const continuous_norm |>.measurableSet
  have hg : Amplitude (xWeight 2 f) := grazingTensorFourier_smooth E a 2
  have hf : Amplitude f := (amplitude_norm_of_X (show X 2 f from hg)).1
  have hNorm : normAmp f = grazingSlotNorm a := grazingTensorFourier_norm E hL hKpos axes a
  have hMajor (k : Space3) :
      ScalarModel.sq (xWeight 2 f) k ≤ C ^ 2 * ScalarModel.sq f k + U.indicator (ScalarModel.sq (xWeight 2 f)) k := by
    by_cases hk : k ∈ U
    · rw [indicator_of_mem hk]
      exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    · rw [indicator_of_notMem hk, add_zero, ScalarModel.sq, ScalarModel.sq, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [xWeight_two_norm, ← mul_pow]
      have hb : ‖k‖ ≤ radius * K := le_of_lt (lt_of_not_ge hk)
      have hC : 1 + ‖k‖ ^ 2 ≤ C := by
        have hSq := pow_le_pow_left₀ (norm_nonneg k) hb 2
        have hKsq := (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hK 2)
        dsimp only [C]
        rw [mul_pow] at hSq
        nlinarith only [hSq, hKsq]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hC (norm_nonneg _)) 2
  have hI := integral_mono (sq_integrable hg)
    (((sq_integrable hf).const_mul (C^2)).add ((sq_integrable hg).indicator hU)) hMajor
  simp only [Pi.add_apply] at hI
  rw [integral_add ((sq_integrable hf).const_mul (C^2)) ((sq_integrable hg).indicator hU),
    integral_const_mul, integral_indicator hU, integral_sq hg, integral_sq hf, hNorm] at hI
  rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
  have ha : 0 ≤ grazingSlotNorm a := Real.sqrt_nonneg _
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (1 + radius ^ 2)^2 + D^2)]
  calc
    _ ≤ C^2 * grazingSlotNorm a^2 + (K^2 * D * grazingSlotNorm a)^2 := by
      exact hI.trans (add_le_add_right (tail a) _)
    _ = _ := by dsimp [C]; ring

end QG.Scalar.Laboratory.NativePilotAdmission
