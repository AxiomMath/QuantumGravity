import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergy

/-! Summation of degree-weighted estimates for angular columns. -/

noncomputable section

open QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

open private summable_inverse_degree_four from QG.Scalar.Measurements.NullFaces.Flux.FaceEnergy

set_option autoImplicit false

/-- Separating the scale decay from the degree decay gives a summable
degree-four bound over all modes. -/
theorem stationAngularDegreeSum (q r : ℕ) :
    ∃ K ≥ (0:ℝ), ∀ {N C : ℝ}, 1 ≤ N → 0 ≤ C → ∀ f : ModeIndex → ℝ,
      (∀ j, (N+j.degree)^(q+r+2) * |f j| ≤ C) →
      Summable (fun j => ((j.degree:ℝ)+1)^q * (f j)^2) ∧
        (∑' j, ((j.degree:ℝ)+1)^q * (f j)^2) ≤ K * (C/N^r)^2 := by
  let weight (j : ModeIndex) := (((j.degree:ℝ)+1)^4)⁻¹
  let K := ∑' j, weight j
  have hWeight : Summable weight := summable_inverse_degree_four
  have hNonneg (j : ModeIndex) : 0 ≤ weight j := by
    unfold weight
    positivity
  refine ⟨K, tsum_nonneg hNonneg, ?_⟩
  intro N C hN _ f hDecay
  have hNPos : 0 < N := zero_lt_one.trans_le hN
  let B := C / N^r
  have hPoint (j : ModeIndex) : ((j.degree:ℝ)+1)^q * (f j)^2 ≤ B^2 * weight j := by
    let x := (j.degree:ℝ)+1
    let y := N + (j.degree:ℝ)
    have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hxPos : 0 < x := zero_lt_one.trans_le hx
    have hxy : x ≤ y := by
      dsimp only [x, y]
      linarith only [hN]
    have hNy : N ≤ y := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hPowers : N^r * x^(q+2) ≤ y^(q+r+2) := by
      calc
        _ ≤ y^r * x^(q+2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hNPos.le hNy _) (pow_nonneg hxPos.le _)
        _ ≤ y^r * y^(q+2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hxPos.le hxy _) (pow_nonneg (hNPos.le.trans hNy) _)
        _ = _ := by rw [← pow_add, show r+(q+2) = q+r+2 by omega]
    have hf : |f j| ≤ B / x^(q+2) := by
      dsimp only [B]
      rw [div_div, le_div_iff₀ (mul_pos (pow_pos hNPos _) (pow_pos hxPos _))]
      calc
        _ = (N^r * x^(q+2)) * |f j| := mul_comm _ _
        _ ≤ y^(q+r+2) * |f j| := mul_le_mul_of_nonneg_right hPowers (abs_nonneg _)
        _ ≤ C := hDecay j
    have hCancel : x^q * (B / x^(q+2))^2 = (B^2 / x^4) / x^q := by
      rw [pow_add, pow_succ, pow_succ]
      field_simp [hxPos.ne']
    change x^q * (f j)^2 ≤ B^2 * (x^4)⁻¹
    calc
      _ = x^q * |f j|^2 := by rw [sq_abs]
      _ ≤ x^q * (B / x^(q+2))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hf 2) (pow_nonneg hxPos.le _)
      _ = (B^2 / x^4) / x^q := hCancel
      _ ≤ B^2 / x^4 := div_le_self (by positivity) (one_le_pow₀ hx)
      _ = _ := div_eq_mul_inv _ _
  have hMajorant := hWeight.mul_left (B^2)
  have hSum := Summable.of_nonneg_of_le (fun _ => by positivity) hPoint hMajorant
  refine ⟨hSum, ?_⟩
  calc
    _ ≤ ∑' j, B^2 * weight j := hSum.tsum_le_tsum hPoint hMajorant
    _ = K * B^2 := by rw [tsum_mul_left, mul_comm]


end QG.Scalar.Measurements.Stations
