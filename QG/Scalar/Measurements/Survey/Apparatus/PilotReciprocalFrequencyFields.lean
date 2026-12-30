import QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalInverseTail

/-! Canonical frequency access of both real axes of the physical reciprocal frame. -/

noncomputable section

open MeasureTheory Set Metric
open scoped Classical

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel Boson Boson.Labels Canonical Canonical.StationSources
open private integral_sq sq_integrable from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredSplit
open private positionSlice_valid momentumSlice_valid from QG.Boson.Labels
open private normAmp_complex_smul normAmp_nonnegative from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointHamiltonian

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem amplitude_indicator {U : Set Space3} (hU : MeasurableSet U) {a : Amp}
    (ha : Amplitude a) : Amplitude (U.indicator a) := by
  refine ⟨fun i => ?_, ?_⟩
  · have e : (fun k => U.indicator a k i) = U.indicator (fun k => a k i) := by
      funext k
      by_cases hk : k ∈ U <;> simp [hk]
    rw [e]
    exact (ha.1 i).indicator hU.nullMeasurableSet
  · filter_upwards [ha.2] with k hk
    by_cases hi : k ∈ U
    · simpa only [indicator_of_mem hi] using hk
    · rw [indicator_of_notMem hi]
      exact screen_zero k

private theorem norm_indicator_sq {U : Set Space3} (hU : MeasurableSet U) {a : Amp}
    (ha : Amplitude a) : normAmp (U.indicator a)^2 = ∫ k in U, ScalarModel.sq a k := by
  rw [← integral_sq (amplitude_indicator hU ha), ← integral_indicator hU]
  apply integral_congr_ae
  exact ae_of_all _ fun k => by
    by_cases hk : k ∈ U <;> simp [hk, ScalarModel.sq]

private theorem indicator_const_smul {U : Set Space3} (a : Amp) (z : ℂ) :
    U.indicator (z • a) = z • U.indicator a := by
  funext k
  by_cases hk : k ∈ U <;> simp [hk]

private theorem sq_position_le_orderTwo (f : Amp) (k : Space3) :
    ScalarModel.sq (weightedAmp f positionWeight) k ≤ ScalarModel.sq (xWeight 2 f) k := by
  unfold ScalarModel.sq
  apply Finset.sum_le_sum
  intro i _
  have h : Real.sqrt ‖k‖ ≤ bracket k^2 := by
    rw [bracket, Real.sq_sqrt (by positivity)]
    nlinarith [Real.sq_sqrt (norm_nonneg k), sq_nonneg (‖k‖ - 1),
      sq_nonneg (Real.sqrt ‖k‖ - 1)]
  simpa only [xWeight, weightedAmp, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _), positionWeight] using
    pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt ‖k‖ * ‖f k i‖)
      (mul_le_mul_of_nonneg_right h (norm_nonneg _)) 2

variable {c : Constants} {x : Realized c} {w : Field x}

private theorem grazing_single_slice (E : BumpFrame w) (j : Fin E.n) :
    grazingTensorSlice E (Pi.single j 1) = (E.tensor j, 0) := by
  simp [grazingTensorSlice, Pi.single_apply, ite_smul]

/-- The same paired carrier set controls the two physical Fourier labels.
All quantities use the original momentum measure and exact field scale. -/
theorem grazingFrequencyTail_of_weighted (E : BumpFrame w) (κ : Space3)
    {K radius Dq Dp : ℝ} (hK : 1 ≤ K) (hq : 0 ≤ Dq) (hp : 0 ≤ Dp)
    (high : GrazingTensorPairedTail E K κ radius (Dq / K^2))
    (low : GrazingTensorPairedInverseTail E K κ radius Dp) (j : Fin E.n) :
    let F := ‖fieldScale c.hbar‖ * Real.sqrt c.hbar
    frequencyTail (F * Dq) (pairedCarriers κ radius) (E.q K j) ∧
      frequencyTail (F * Dp) (pairedCarriers κ radius) (E.p K j) := by
  let a : Fin E.n → ℝ := Pi.single j 1
  let f := grazingTensorFourier E a
  let U := (pairedCarriers κ radius)ᶜ
  let qf := weightedAmp f positionWeight
  let pf := weightedAmp f momentumWeight
  have hU : MeasurableSet U := (measurableSet_ball.union measurableSet_ball).compl
  have ha : grazingSlotNorm a = 1 := by
    simp [grazingSlotNorm, a, Pi.single_apply, ite_pow]
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hqf : Amplitude qf := positionSlice_valid (grazingTensorSlice E a)
  have hpf : Amplitude pf := momentumSlice_valid (grazingTensorSlice E a)
  have hqtail : normAmp (U.indicator qf) ≤ Dq := by
    have h := high a
    rw [ha, mul_one, mul_div_cancel₀ _ (pow_ne_zero _ hK₀.ne')] at h
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hq
    rw [norm_indicator_sq hU hqf]
    exact (integral_mono (sq_integrable hqf).restrict
      (sq_integrable (grazingTensorFourier_smooth E a 2)).restrict
      (sq_position_le_orderTwo f)).trans h
  have hptail : Real.sqrt K * normAmp (U.indicator pf) ≤ Dp := by
    have h := low a
    rw [ha, mul_one] at h
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hp
    rw [mul_pow, Real.sq_sqrt hK₀.le, norm_indicator_sq hU hpf]
    exact h
  have hf : f = fourierSlice (E.tensor j, 0) := by
    rw [show f = fourierSlice (grazingTensorSlice E a) from rfl, grazing_single_slice]
  have hz (d : Space3 → ℝ) : weightedSlice d (0 : Slice) = 0 := by
    funext k i
    simp [weightedSlice, fourierSlice_zero]
  have hqRep : E.q K j = (fieldScale c.hbar * (Real.sqrt (c.hbar / K) : ℂ)) • qf := by
    rw [BumpFrame.q, amplitude_eq_weighted c.quantum, show qf = weightedAmp f positionWeight from rfl, hf]
    simp only [hz, smul_zero, add_zero, ← Complex.coe_smul, smul_smul]
    rw [mul_comm]
    rfl
  have hpRep : E.p K j = (fieldScale c.hbar * (Real.sqrt (c.hbar * K) : ℂ) * Complex.I) • pf := by
    rw [BumpFrame.p, amplitude_eq_weighted c.quantum, show pf = weightedAmp f momentumWeight from rfl, hf]
    simp only [hz, zero_add, ← Complex.coe_smul, smul_smul]
    rw [show (Real.sqrt (c.hbar * K) : ℂ) * (fieldScale c.hbar * Complex.I) =
      fieldScale c.hbar * (Real.sqrt (c.hbar * K) : ℂ) * Complex.I by ring]
    rfl
  rw [hqRep, hpRep]
  refine ⟨⟨amplitude_indicator hU (amplitude_smul _ hqf), ?_⟩,
    ⟨amplitude_indicator hU (amplitude_smul _ hpf), ?_⟩⟩
  · change normAmp (U.indicator (_ • qf)) ≤ _
    rw [indicator_const_smul, normAmp_complex_smul (amplitude_indicator hU hqf),
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
    have hqnorm : Real.sqrt (c.hbar / K) ≤ Real.sqrt c.hbar :=
      Real.sqrt_le_sqrt (div_le_self c.quantum.le hK)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (mul_le_mul hqnorm hqtail (normAmp_nonnegative _) (Real.sqrt_nonneg _))
      (norm_nonneg (fieldScale c.hbar))
  · change normAmp (U.indicator (_ • pf)) ≤ _
    rw [indicator_const_smul, normAmp_complex_smul (amplitude_indicator hU hpf),
      norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul c.quantum.le]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hptail
      (mul_nonneg (norm_nonneg (fieldScale c.hbar)) (Real.sqrt_nonneg c.hbar))

/-- Absorb the carrier power in the ordinary displacement tail before
reading the position quadrature at the published pilot scale. -/
theorem grazingPairedTail_normalized (E : BumpFrame w) (κ : Space3) (m : ℕ)
    {K d radius Q D : ℝ} (hK : 0 < K) (hd : 0 < d) (hD : 0 ≤ D)
    (fee : d⁻¹ ≤ Q * (K * d ^ 2)^4)
    (high : GrazingTensorPairedTail E K κ radius (D / (K * d ^ 2)^(m+18))) :
    GrazingTensorPairedTail E K κ radius ((Q^4 * D / (K * d ^ 2)^m) / K^2) := by
  intro a
  let P := K * d^2
  have hP : 0 < P := by dsimp [P]; positivity
  have hKbound : K^2 ≤ Q^4 * P^18 := by
    calc
      _ = P^2 * (d⁻¹)^4 := by dsimp [P]; field_simp
      _ ≤ P^2 * (Q * P^4)^4 := by gcongr
      _ = _ := by ring
  have bound : K^2 * (D / P^(m+18)) ≤ Q^4 * D / P^m := by
    calc
      _ ≤ Q^4 * P^18 * (D / P^(m+18)) := by gcongr
      _ = _ := by rw [pow_add]; field_simp
  apply (high a).trans
  apply pow_le_pow_left₀ (mul_nonneg (mul_nonneg (sq_nonneg K) (div_nonneg hD (pow_nonneg hP.le _))) (Real.sqrt_nonneg _))
  rw [mul_div_cancel₀ _ (pow_ne_zero _ hK.ne')]
  exact mul_le_mul_of_nonneg_right bound (Real.sqrt_nonneg _)

end QG.Scalar.Laboratory.NativePilotAdmission
