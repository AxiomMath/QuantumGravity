import QG.Scalar.Laboratory.Communication.WorkingSpace.MeterDifference
import QG.Scalar.Laboratory.Communication.WorkingSpace.MeterTrigPrice

/-! Uniform comparison of the two opening symbols on a common input graph. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson QG.Scalar.Laboratory

set_option autoImplicit false

/-- Integrating the character difference against a translated profile costs
its untranslated polynomial Fourier moment. -/
theorem meterFourier_rowDifference {H : Hilbert} (E : Spectrum H) (U : Unitary H H)
    (m d : ℕ) {C δ : ℝ} (hC : 1 ≤ C) (hδ : 0 ≤ δ)
    (M N : Spectral H Values) (P Q : Fin 10 → Spectrum H)
    (hM : ∀ i s, MeasurableSet s → M.P {y | y i ∈ s} = (P i).P s)
    (hN : ∀ i s, MeasurableSet s → N.P {y | y i ∈ s} = (Q i).P s)
    (V W : Fin 10 → ℝ → Unitary H H) (hV : ∀ i, Stone (P i) (V i)) (hW : ∀ i, Stone (Q i) (W i))
    (hPrice : ∀ i a, RowPrice E m m (C * (1 + |a|) ^ d) (unitaryOp (W i a)))
    (hDiff : ∀ i a, RowDifference E U m (δ * (1 + |a|) ^ d) (unitaryOp (V i a)) (unitaryOp (W i a)))
    (f : SchwartzMap MeterFourierSpace ℂ) (z : Values) (T S : Op H)
    (hT : ∀ v, T v = ∫ ξ : MeterFourierSpace,
      meterFourierCoeff f z ξ • M.bounded (gaussChar (meterFrequency ξ)) v)
    (hS : ∀ v, S v = ∫ ξ : MeterFourierSpace,
      meterFourierCoeff f z ξ • N.bounded (gaussChar (meterFrequency ξ)) v) :
    RowDifference E U m ((10 * meterFourierPrice f d) * C ^ 10 * δ) T S := by
  obtain ⟨hMoment, hMomentEq⟩ := meterFourierCoeff_weighted f z (10 * d)
  let K := 10 * δ * (C ^ 10 * (1 + 2 * Real.pi) ^ (10 * d))
  have hIntegrand (ξ : MeterFourierSpace) :
      ‖meterFourierCoeff f z ξ‖ * (10 * δ * (C ^ 10 * meterLineWeight d ξ)) =
        K * ((1 + ‖ξ‖) ^ (10 * d) * ‖meterFourierCoeff f z ξ‖) := by
    unfold K meterLineWeight
    ring
  have hCoeff := meterFourierCoeff_integrable f z
  have hTransfer := RowDifference.integral (E := E) (U := U) (n := m) volume
    (meterFourierCoeff f z) (fun ξ => M.bounded (gaussChar (meterFrequency ξ)))
    (fun ξ => N.bounded (gaussChar (meterFrequency ξ))) T S
    (fun ξ => 10 * δ * (C ^ 10 * meterLineWeight d ξ)) hT hS
    (meterFourier_integrable M hCoeff) (meterFourier_integrable N hCoeff)
    (by simpa only [hIntegrand] using hMoment.const_mul K)
    (Eventually.of_forall (meterCharacter_line_difference E U m d hC hδ M N P Q hM hN V W hV hW hPrice hDiff))
  simp_rw [hIntegrand] at hTransfer
  rw [integral_const_mul, hMomentEq] at hTransfer
  convert hTransfer using 1
  unfold K meterFourierPrice
  ring

/-- For each programme size and degree, the same defect constant works
at all dates, tags and scales for both bounded opening symbols. -/
theorem labOpeningAngle_uniform_rowDifference (n d : ℕ) (hn : 0 < n) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ {H : Hilbert} (E : Spectrum H) (U : Unitary H H) (m : ℕ)
      (C δ : ℝ), 1 ≤ C → 0 ≤ δ → ∀ (M N : Spectral H Values) (P Q : Fin 10 → Spectrum H),
      (∀ i s, MeasurableSet s → M.P {y | y i ∈ s} = (P i).P s) →
      (∀ i s, MeasurableSet s → N.P {y | y i ∈ s} = (Q i).P s) →
      ∀ (V W : Fin 10 → ℝ → Unitary H H), (∀ i, Stone (P i) (V i)) → (∀ i, Stone (Q i) (W i)) →
      (∀ i a, RowPrice E m m (C * (1 + |a|) ^ d) (unitaryOp (W i a))) →
      (∀ i a, RowDifference E U m (δ * (1 + |a|) ^ d) (unitaryOp (V i a)) (unitaryOp (W i a))) →
      ∀ (s : ℝ) (tag : ℤ) (t : ℝ),
        RowDifference E U m (G * C ^ 10 * δ)
          (M.bounded (labOpeningAngleSin n s tag t)) (N.bounded (labOpeningAngleSin n s tag t)) ∧
        RowDifference E U m (G * C ^ 10 * δ)
          (M.bounded (labOpeningAngleCos n s tag t)) (N.bounded (labOpeningAngleCos n s tag t)) := by
  let A := meterFourierPrice (meterSinBump n hn) d
  let B := meterFourierPrice (meterCosBump n hn) d
  let G := 1 + 10 * max A B
  have hMax : 0 ≤ max A B := (meterFourierPrice_nonneg (meterSinBump n hn) d).trans (le_max_left A B)
  refine ⟨G, le_add_of_nonneg_right (mul_nonneg (by norm_num) hMax), ?_⟩
  intro H E U m C δ hC hδ M N P Q hM hN V W hV hW hPrice hDiff s tag t
  have hCap {A' : ℝ} (hA' : A' ≤ max A B) : (10 * A') * C ^ 10 * δ ≤ G * C ^ 10 * δ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hA' (by norm_num)).trans (le_add_of_nonneg_left zero_le_one))
      (pow_nonneg (zero_le_one.trans hC) _)) hδ
  have hCompare := meterFourier_rowDifference E U m d hC hδ M N P Q hM hN V W hV hW hPrice hDiff
  have hSin : RowDifference E U m ((10 * A) * C ^ 10 * δ)
      (M.bounded (labOpeningAngleSin n s tag t)) (N.bounded (labOpeningAngleSin n s tag t)) :=
    hCompare (meterSinBump n hn) (meterCenter n s tag t) _ _
      (labOpeningAngleSin_bounded_fourier M hn s tag t) (labOpeningAngleSin_bounded_fourier N hn s tag t)
  have hCosSub : RowDifference E U m ((10 * B) * C ^ 10 * δ)
      (M.bounded (labOpeningAngleCos n s tag t) - 1) (N.bounded (labOpeningAngleCos n s tag t) - 1) :=
    hCompare (meterCosBump n hn) (meterCenter n s tag t) _ _
      (fun v => by simpa only [sub_apply, one_apply_eq_self] using labOpeningAngleCos_sub_one_bounded_fourier M hn s tag t v)
      (fun v => by simpa only [sub_apply, one_apply_eq_self] using labOpeningAngleCos_sub_one_bounded_fourier N hn s tag t v)
  refine ⟨hSin.mono_const (hCap (le_max_left A B)), ?_⟩
  intro v b hv
  simpa only [sub_apply, one_apply_eq_self, map_sub, sub_sub_sub_cancel_right] using
    hCosSub.mono_const (hCap (le_max_right A B)) hv

end QG.Scalar.Measurements.Laboratory
