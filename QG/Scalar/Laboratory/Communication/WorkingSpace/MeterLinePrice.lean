import QG.Scalar.Laboratory.Communication.WorkingSpace.MeterCharacters
import QG.Scalar.Laboratory.Communication.WorkingSpace.RowOrders

/-! The ordered product of the ten Stone lines preserves the spectral
graph order with a uniform polynomial frequency cost. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson

set_option autoImplicit false

/-- A common polynomial weight for the ten frequencies in the
fixed Euclidean parameterization. -/
def meterLineWeight (d : ℕ) (ξ : MeterFourierSpace) : ℝ :=
  (1 + 2 * Real.pi) ^ (10 * d) * (1 + ‖ξ‖) ^ (10 * d)

private theorem meterList_rowPrice {H : Hilbert} {E : Spectrum H} {m : ℕ} (hE : E.nonnegative)
    (p : ℝ) (l : List (Op H)) (h : ∀ R ∈ l, RowPrice E m m p R) :
    RowPrice E m m (p ^ l.length) l.prod := by
  induction l with
  | nil =>
    simpa only [List.length_nil, pow_zero, List.prod_nil] using
      (RowPrice.one (A := 1) hE (le_refl m) le_rfl)
  | cons R l ih =>
    have hR := h R List.mem_cons_self
    have hl := ih fun Q hQ => h Q (List.mem_cons_of_mem R hQ)
    rw [List.length_cons, pow_succ, mul_comm, List.prod_cons]
    exact hR.mul hl

/-- The ten native axis prices multiply at fixed graph order. The
constant (C) occurs once per line. -/
theorem meterCharacter_line_price {H : Hilbert}
    (E : Spectrum H) (hE : E.nonnegative) (m d : ℕ) {C : ℝ} (hC : 1 ≤ C)
    (M : Spectral H Values) (Q : Fin 10 → Spectrum H)
    (hAxes : ∀ i s, MeasurableSet s → M.P {y | y i ∈ s} = (Q i).P s)
    (U : Fin 10 → ℝ → Unitary H H) (hStone : ∀ i, Stone (Q i) (U i))
    (hLine : ∀ i a, RowPrice E m m (C * (1 + |a|) ^ d) (unitaryOp (U i a)))
    (ξ : MeterFourierSpace) :
    RowPrice E m m (C ^ 10 * meterLineWeight d ξ) (M.bounded (gaussChar (meterFrequency ξ))) := by
  let l := List.ofFn fun i : Fin 10 => unitaryOp (U i (-(meterFrequency ξ i)))
  let p := C * ((1 + 2 * Real.pi) * (1 + ‖ξ‖)) ^ d
  have hL (R : Op H) (hR : R ∈ l) : RowPrice E m m p R := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hR
    have hFreq : 1 + |-(meterFrequency ξ i)| ≤ (1 + 2 * Real.pi) * (1 + ‖ξ‖) := by
      rw [abs_neg]
      have h := meterFrequency_coordinate_le ξ i
      nlinarith only [h, norm_nonneg ξ, Real.pi_pos]
    have hConst : C * (1 + |-(meterFrequency ξ i)|) ^ d ≤ p :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hFreq d) (zero_le_one.trans hC)
    intro v b hv
    obtain ⟨y, hy, hY⟩ := hLine i (-(meterFrequency ξ i)) hv
    obtain ⟨u, _, hu⟩ := hv
    exact ⟨y, hy, hY.trans (mul_le_mul_of_nonneg_right hConst ((norm_nonneg u).trans hu))⟩
  have hProd := meterList_rowPrice hE p l hL
  have hPow : p ^ l.length = C ^ 10 * meterLineWeight d ξ := by
    simp only [l, List.length_ofFn, p, meterLineWeight, mul_pow, ← pow_mul, Nat.mul_comm d 10]
  rw [hPow] at hProd
  rw [meterBoundedChar_ordered_stone M Q hAxes U hStone]
  exact hProd

end QG.Scalar.Measurements.Laboratory
