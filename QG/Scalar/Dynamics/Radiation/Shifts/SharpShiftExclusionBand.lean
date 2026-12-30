import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftExclusion

/-! Principal and width guard exclusions for the widened first-type support. -/

noncomputable section

open Filter Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open private responseBand_outside_nonneg from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftExclusion

variable {c : Constants}

private theorem shifted_band_power_gaps (c : Constants) {C α β ρ θ η : ℝ} (hC : 1 ≤ C)
    (hρ₁ : ρ < 1) (hθ : 0 < θ) (hρθ : ρ < θ/2)
    (hβ : θ/2 < β) (hα : α+(7/4)*ρ+η < 1/4) :
    ∀ᶠ d : ℝ in atTop, ∀ {n : ℕ} (k : Shell n) {I : Set ℝ},
      let D := Body.energy c k
      I ⊆ Icc (d^(-α)/C) (C*d^(-β)) → d^(1-ρ)/C ≤ D → D ≤ C*d^(1+ρ) →
      (responseBandSums c I k).1 ≤ C*d^(1-θ) →
      D^(3/4 : ℝ)*d^η < Guard.B c k ∧ d^(θ/2)*Guard.B c k ≤ D/2 ∧
      ∀ j, d^(θ/2)*frequency c (k j) ≤ D/4 := by
  let κ := (64/65 : ℝ)^32/2
  let A := κ/(2*C^2)
  have hC₀ := zero_lt_one.trans_le hC
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hA : 0 < A := by dsimp only [A]; positivity
  have hEta : 0 < (1-ρ-α)-((1+ρ)*(3/4)+η) := by linarith
  have hOut : 0 < (θ-ρ)-θ/2 := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hρ₁)).eventually_ge_atTop C,
    (tendsto_rpow_atTop hOut).eventually_ge_atTop (4*C^2),
    (tendsto_rpow_atTop (sub_pos.mpr hβ)).eventually_ge_atTop (4*C),
    (tendsto_rpow_atTop hEta).eventually_gt_atTop (C^(3/4 : ℝ)/A)]
    with d hd hDOne hOutside hMain hAbsorb
  intro n k I D hI hDlo hDhi hRest
  let O := (responseBandSums c I k).1
  let H := C*d^(-β)
  have hd₀ := zero_lt_one.trans_le hd
  have hD₁ : 1 ≤ D := ((le_div_iff₀ hC₀).mpr (by simpa only [one_mul] using hDOne)).trans hDlo
  have hR₁ : 1 ≤ d^(θ/2) := Real.one_le_rpow hd (half_pos hθ).le
  have hH₀ : 0 ≤ H := by dsimp only [H]; positivity
  have hMainMargin : d^(θ/2)*H ≤ 1/4 := by
    have hPow : 4*C*d^(-(β-θ/2)) ≤ 1 := by
      rw [Real.rpow_neg hd₀.le, ← div_eq_mul_inv]
      exact (div_le_one (by positivity)).mpr hMain
    calc
      d^(θ/2)*H = C*d^( -(β-θ/2)) := by
        dsimp only [H]
        rw [mul_left_comm, ← Real.rpow_add hd₀, show θ/2 + -β = -(β-θ/2) by ring]
      _ ≤ 1/4 := by linarith only [hPow]
  have hH : H ≤ 1 := ((le_mul_of_one_le_left hH₀ hR₁).trans hMainMargin).trans (by norm_num)
  have hOutsideMargin : d^(θ/2)*O ≤ D/4 := by
    have hProduct : (4*C^2)*d^(θ/2+(1-θ)) ≤ d^(1-ρ) := by
      calc
        _ ≤ d^((θ-ρ)-θ/2)*d^(θ/2+(1-θ)) := mul_le_mul_of_nonneg_right hOutside (by positivity)
        _ = _ := by rw [← Real.rpow_add hd₀]; congr 1; ring
    have hDiv : (4*C^2)*d^(θ/2+(1-θ))/(4*C) ≤ d^(1-ρ)/(4*C) :=
      div_le_div_of_nonneg_right hProduct (by positivity)
    calc
      d^(θ/2)*O ≤ d^(θ/2)*(C*d^(1-θ)) := mul_le_mul_of_nonneg_left hRest (by positivity)
      _ = (4*C^2)*d^(θ/2+(1-θ))/(4*C) := by rw [Real.rpow_add hd₀]; field_simp
      _ ≤ d^(1-ρ)/(4*C) := hDiv
      _ = (d^(1-ρ)/C)/4 := by ring
      _ ≤ D/4 := div_le_div_of_nonneg_right hDlo (by norm_num)
  have hO₀ := responseBand_outside_nonneg c (I := I) k
  have hSmallO := (le_mul_of_one_le_left hO₀ hR₁).trans hOutsideMargin
  obtain ⟨hSqLo, hSqHi, hLo, hHi, hSingle⟩ := shifted_band_rounded_cost c hH₀ hH hI k
  have hLow : A*d^(1-ρ-α) ≤ Guard.B c k := by
    calc
      A*d^(1-ρ-α) = κ*((d^(-α)/C)*(d^(1-ρ)/C/2)) := by
        rw [show 1-ρ-α = -α+(1-ρ) by ring, Real.rpow_add hd₀]
        dsimp only [A]
        field_simp
      _ ≤ κ*((d^(-α)/C)*(D-O)) := by gcongr; linarith
      _ ≤ _ := (mul_le_mul_of_nonneg_left hSqLo hκ.le).trans hLo
  have hUpper : d^(θ/2)*Guard.B c k ≤ D/2 := by
    calc
      _ ≤ d^(θ/2)*(H*D+O) := mul_le_mul_of_nonneg_left (hHi.trans (add_le_add hSqHi le_rfl)) (by positivity)
      _ = (d^(θ/2)*H)*D+d^(θ/2)*O := by ring
      _ ≤ (1/4)*D+D/4 := add_le_add (mul_le_mul_of_nonneg_right hMainMargin (zero_le_one.trans hD₁))
        hOutsideMargin
      _ = _ := by ring
  refine ⟨?_, hUpper, fun j => ?_⟩
  · have hDPow := Real.rpow_le_rpow (zero_le_one.trans hD₁) hDhi (by norm_num : 0 ≤ (3/4 : ℝ))
    have hCoeff : C^(3/4 : ℝ) < A*d^((1-ρ-α)-((1+ρ)*(3/4)+η)) := by
      simpa only [mul_comm] using (div_lt_iff₀ hA).mp hAbsorb
    calc
      D^(3/4 : ℝ)*d^η ≤ (C*d^(1+ρ))^(3/4 : ℝ)*d^η := mul_le_mul_of_nonneg_right hDPow (by positivity)
      _ = C^(3/4 : ℝ)*d^((1+ρ)*(3/4)+η) := by
        rw [Real.mul_rpow hC₀.le (by positivity), ← Real.rpow_mul hd₀.le, mul_assoc, ← Real.rpow_add hd₀]
      _ < (A*d^((1-ρ-α)-((1+ρ)*(3/4)+η)))*d^((1+ρ)*(3/4)+η) :=
        mul_lt_mul_of_pos_right hCoeff (by positivity)
      _ = A*d^(1-ρ-α) := by rw [mul_assoc, ← Real.rpow_add hd₀, sub_add_cancel]
      _ ≤ _ := hLow
  · have hMain' : d^(θ/2)*H ≤ D/4 := hMainMargin.trans (by linarith)
    exact (mul_le_mul_of_nonneg_left (hSingle j) (by positivity)).trans (by
      rw [mul_max_of_nonneg _ _ (by positivity)]
      exact max_le hMain' hOutsideMargin)

/-- The widened filling band has strict lower and upper guard power gaps.
The frequency envelope also allows the `0.002` loss at each endpoint of
the original central band. Every leg is smaller than the total by a power. -/
theorem shifted_filling_guard_bounds (c : Constants) {C ρ θ : ℝ} (hC : 1 ≤ C)
    (hρθ : ρ < θ/10) (hθ : 0 < θ) (hθ' : θ < 1/10000) :
    ∀ᶠ d : ℝ in atTop, ∀ {n : ℕ} (k : Shell n) {I : Set ℝ},
      let D := Body.energy c k
      I ⊆ Icc (d^(-(247/1000 : ℝ))/C) (C*d^(-(143/1000 : ℝ))) →
      d^(1-ρ)/C ≤ D → D ≤ C*d^(1+ρ) → (responseBandSums c I k).1 ≤ C*d^(1-θ) →
      D^(3/4 : ℝ)*d^(1/500 : ℝ) < Guard.B c k ∧ d^(θ/2)*Guard.B c k ≤ D/2 ∧
      ∀ j, d^(θ/2)*frequency c (k j) ≤ D/4 :=
  shifted_band_power_gaps c hC (by linarith) hθ (by linarith) (by linarith) (by linarith)

end QG.Scalar.Dynamics.Radiation
