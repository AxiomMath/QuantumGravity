import QG.Scalar.Laboratory.Communication.WorkingSpace.RowDifferenceRules
import QG.Scalar.Laboratory.Communication.WorkingSpace.MeterLinePrice
import QG.Scalar.Laboratory.Communication.WorkingSpace.LevelIntegralPrice

/-! Comparing the ordered joint characters using the right-hand graph prices. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson

set_option autoImplicit false

private theorem meterStoneList_difference {H : Hilbert} {E : Spectrum H} {U : Unitary H H}
    {m : ℕ} {p δ : ℝ} (hp : 1 ≤ p) (hδ : 0 ≤ δ) {ι : Type}
    (R Q : ι → Unitary H H) (hQ : ∀ i, RowPrice E m m p (unitaryOp (Q i)))
    (hD : ∀ i, RowDifference E U m (δ * p) (unitaryOp (R i)) (unitaryOp (Q i))) (l : List ι) :
    RowPrice E m m (p ^ l.length) (l.map fun i => unitaryOp (Q i)).prod ∧
      RowDifference E U m ((l.length : ℝ) * δ * p ^ l.length)
        (l.map fun i => unitaryOp (R i)).prod (l.map fun i => unitaryOp (Q i)).prod := by
  induction l with
  | nil =>
    simp only [List.length_nil, List.map_nil, List.prod_nil, pow_zero, Nat.cast_zero, zero_mul]
    exact ⟨fun {v b} hv => by simpa only [one_apply_eq_self, one_mul] using hv,
      fun {v b} _ => by simp only [one_apply_eq_self, sub_self, norm_zero, zero_mul, le_rfl]⟩
  | cons i l ih =>
    obtain ⟨hPrice, hDiff⟩ := ih
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    refine ⟨?_, ?_⟩
    · rw [pow_succ, mul_comm]
      exact (hQ i).mul hPrice
    · have hLeft : ‖unitaryOp (R i)‖ ≤ 1 := (R i).toLinearIsometry.norm_toContinuousLinearMap_le
      apply (RowDifference.mul hLeft hPrice (hD i) hDiff).mono_const
      rw [one_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      calc
        _ ≤ (l.length : ℝ) * δ * (p ^ l.length * p) + (δ * p) * p ^ l.length :=
          add_le_add (mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hp) _) hp)
            (mul_nonneg (Nat.cast_nonneg _) hδ)) le_rfl
        _ = _ := by ring

/-- The joint character comparison is linear in the single-axis defect.
Its frequency weight has degree `10 * d`, as for the right character price. -/
theorem meterCharacter_line_difference {H : Hilbert} (E : Spectrum H) (U : Unitary H H)
    (m d : ℕ) {C δ : ℝ} (hC : 1 ≤ C) (hδ : 0 ≤ δ)
    (M N : Spectral H Values) (P Q : Fin 10 → Spectrum H)
    (hM : ∀ i s, MeasurableSet s → M.P {y | y i ∈ s} = (P i).P s)
    (hN : ∀ i s, MeasurableSet s → N.P {y | y i ∈ s} = (Q i).P s)
    (V W : Fin 10 → ℝ → Unitary H H) (hV : ∀ i, Stone (P i) (V i)) (hW : ∀ i, Stone (Q i) (W i))
    (hPrice : ∀ i a, RowPrice E m m (C * (1 + |a|) ^ d) (unitaryOp (W i a)))
    (hDiff : ∀ i a, RowDifference E U m (δ * (1 + |a|) ^ d) (unitaryOp (V i a)) (unitaryOp (W i a)))
    (ξ : MeterFourierSpace) :
    RowDifference E U m (10 * δ * (C ^ 10 * meterLineWeight d ξ))
      (M.bounded (gaussChar (meterFrequency ξ))) (N.bounded (gaussChar (meterFrequency ξ))) := by
  let p := C * ((1 + 2 * Real.pi) * (1 + ‖ξ‖)) ^ d
  let t (i : Fin 10) := -(meterFrequency ξ i)
  have hp : 1 ≤ p := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀
    (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (norm_nonneg ξ))))
  have hWeight (i : Fin 10) : (1 + |t i|) ^ d ≤ ((1 + 2 * Real.pi) * (1 + ‖ξ‖)) ^ d := by
    apply pow_le_pow_left₀ (by positivity)
    change 1 + |-(meterFrequency ξ i)| ≤ _
    rw [abs_neg]
    have h := meterFrequency_coordinate_le ξ i
    nlinarith only [h, norm_nonneg ξ, Real.pi_pos]
  have hQ (i : Fin 10) : RowPrice E m m p (unitaryOp (W i (t i))) :=
    (hPrice i (t i)).mono_const (mul_le_mul_of_nonneg_left (hWeight i) (zero_le_one.trans hC))
  have hD (i : Fin 10) : RowDifference E U m (δ * p) (unitaryOp (V i (t i))) (unitaryOp (W i (t i))) :=
    (hDiff i (t i)).mono_const (mul_le_mul_of_nonneg_left
      ((hWeight i).trans (le_mul_of_one_le_left (by positivity) hC)) hδ)
  have h := (meterStoneList_difference hp hδ (fun i => V i (t i)) (fun i => W i (t i)) hQ hD
    (List.ofFn fun i : Fin 10 => i)).2
  have hPow : p ^ 10 = C ^ 10 * meterLineWeight d ξ := by
    simp only [p, meterLineWeight, mul_pow, ← pow_mul, Nat.mul_comm d 10]
  rw [meterBoundedChar_ordered_stone M P hM V hV, meterBoundedChar_ordered_stone N Q hN W hW]
  simpa only [List.length_ofFn, Nat.cast_ofNat, hPow, List.map_ofFn, Function.comp_def, t] using h

end QG.Scalar.Measurements.Laboratory
