import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesPropagation

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations Filter MeasureTheory
open scoped ContDiff SchwartzMap

set_option autoImplicit false

local notation "Phase" => Space3 × Space3

open private faceFlatComplexFourier_eq_grazing
  from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingFourier

theorem flight_frame_operator_sum {l K : ℝ} (hl : 1 ≤ l) (hK : 1 ≤ K)
    (g : Component → 𝓢(Space3, ℂ)) (F : Phase → ℂ)
    (G : Component → Component → Phase → ℂ) (a : Component) (X : Space3)
    (h : ∀ b : Component, ∀ H ∈ ({F,G a b} : Set (Phase → ℂ)),
      let R := fun z : Space3 => H (l⁻¹ • (X,z))
      let A := faceFlatComplexFourier (SchwartzMap.smulLeftCLM ℂ R (faceFlatComplexFourier (g b))) (-X)
      R.HasTemperateGrowth ∧ (1+‖X‖)^3 * ‖A - H 0 * g b X‖ ≤ K * l⁻¹ ∧
        (1+‖X‖)^3 * ‖A‖ ≤ K) :
    (1+‖X‖)^3 * ‖pilotGrazingEnvelopeAction l F G g a X - ((l:ℂ)^2 * F 0) * g a X‖ ≤
      ((1+(Fintype.card Component:ℝ))*K)*l := by
  let R (H : Phase → ℂ) (z : Space3) := H (l⁻¹ • (X,z))
  let A (b : Component) (H : Phase → ℂ) :=
    faceFlatComplexFourier (SchwartzMap.smulLeftCLM ℂ (R H) (faceFlatComplexFourier (g b))) (-X)
  let w : ℝ := (1+‖X‖)^3
  let c : ℂ := (l:ℂ)^2
  have hF (b : Component) := h b F (by simp)
  have hG (b : Component) := h b (G a b) (by simp)
  have hRow (b : Component) :
      faceFlatComplexFourier (SchwartzMap.smulLeftCLM ℂ
        (fun z => pilotGrazingScaledSymbol l 2 (if a = b then F else 0) (X,z) +
          pilotGrazingScaledSymbol l 0 (G a b) (X,z)) (faceFlatComplexFourier (g b))) (-X) =
      (if a = b then c * A b F else 0) + A b (G a b) := by
    have hSymbol : (fun z => pilotGrazingScaledSymbol l 2 (if a = b then F else 0) (X,z) +
        pilotGrazingScaledSymbol l 0 (G a b) (X,z)) =
        (if a = b then c • R F else 0) + R (G a b) := by
      funext z
      by_cases hab : a = b <;>
        simp [hab, pilotGrazingScaledSymbol, R, c, Complex.real_smul]
    rw [hSymbol]
    by_cases hab : a = b
    · have hFT : (R F).HasTemperateGrowth := (hF a).1
      have hGT : (R (G a b)).HasTemperateGrowth := (hG b).1
      have hcFT : (c • R F).HasTemperateGrowth :=
        (Function.HasTemperateGrowth.const c).smul hFT
      rw [ite_eq_left hab, ite_eq_left hab, SchwartzMap.smulLeftCLM_add hcFT hGT,
        SchwartzMap.smulLeftCLM_smul hFT]
      simp only [A, faceFlatComplexFourier_eq_grazing, map_add, map_smul, add_apply,
        smul_apply, smul_eq_mul]
    · simp only [ite_eq_right hab, zero_add, A]
  have hAction : pilotGrazingEnvelopeAction l F G g a X = c * A a F + ∑ b, A b (G a b) := by
    simp only [pilotGrazingEnvelopeAction, hRow, Finset.sum_add_distrib]
    simp
  have hlPos : 0 < l := zero_lt_one.trans_le hl
  have hPrincipalBound : w * ‖c * (A a F - F 0 * g a X)‖ ≤ K*l := by
    have hc : ‖c‖ = l^2 := by
      simp [c, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlPos]
    rw [norm_mul, hc]
    calc
      _ = (w * ‖A a F - F 0 * g a X‖) * l^2 := by ring
      _ ≤ (K * l⁻¹) * l^2 := mul_le_mul_of_nonneg_right (hF a).2.1 (sq_nonneg l)
      _ = K*l := by field_simp
  have hLowerBound : w * ‖∑ b, A b (G a b)‖ ≤ (Fintype.card Component:ℝ)*K := calc
    _ ≤ w * ∑ b, ‖A b (G a b)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by dsimp [w]; positivity)
    _ = ∑ b, w * ‖A b (G a b)‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ _b : Component, K := Finset.sum_le_sum fun b _ => (hG b).2.2
    _ = _ := by simp
  change w * ‖pilotGrazingEnvelopeAction l F G g a X - (c * F 0) * g a X‖ ≤ _
  rw [hAction, add_sub_right_comm, mul_assoc, ← mul_sub]
  calc
    _ ≤ w * ‖c * (A a F - F 0 * g a X)‖ + w * ‖∑ b, A b (G a b)‖ := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by dsimp [w]; positivity)
    _ ≤ K*l + (Fintype.card Component:ℝ)*K := add_le_add hPrincipalBound hLowerBound
    _ ≤ K*l + ((Fintype.card Component:ℝ)*K)*l := by
      apply add_le_add_right
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hl
        (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hK) :
          0 ≤ (Fintype.card Component:ℝ)*K)
    _ = _ := by ring

end QG.Scalar.Fields
