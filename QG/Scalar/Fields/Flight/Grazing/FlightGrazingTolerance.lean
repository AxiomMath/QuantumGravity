import QG.Scalar.Fields.Flight.Grazing.FlightGrazingInterpolation

/-! Uniform error allowance after the reciprocal energy interpolation
at carrier κ. The tolerance precedes the carrier and the date. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

theorem flight_grazing_tolerance (c : Constants) {K M η : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hη : 0 < η) :
    ∃ e ∈ Set.Ioc (0:ℝ) (min η 1), K*e+e ≤ η ∧
    ∀ {κ : ℝ}, 0 < κ →
    let l := Real.sqrt κ
    ∀ {x y z : ℝ}, 0 ≤ x → x ≤ K*(e*l)+e*l → y ≤ K*(M*l^3) → z ≤ (2*M)^2*(M*l) →
      (κ*c.hbar)⁻¹ * x * (κ⁻¹ * y + z) ≤ η^2 := by
  let C := c.hbar⁻¹ * (K+1) * (K*M+(2*M)^2*M)
  have hq := c.quantum
  have hC : 0 ≤ C := by unfold C; positivity
  let e := min (min η 1) (min (η / (K+1)) (η^2 / (C+1)))
  have he := (show 0 < e by unfold e; positivity)
  refine ⟨e,⟨he,min_le_left ..⟩,?_,?_⟩
  · rw [← add_one_mul]
    exact (le_div_iff₀' (by positivity : 0 < K+1)).mp ((min_le_right ..).trans (min_le_left ..))
  intro κ hκ l x y z hx hx' hy hz
  have hl : 0 < l := Real.sqrt_pos.mpr hκ
  have hl₂ : l^2 = κ := Real.sq_sqrt hκ.le
  have hCe : C*e ≤ η^2 := by
    refine le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he.le) ?_
    exact (le_div_iff₀' (by positivity : 0 < C+1)).mp ((min_le_right ..).trans (min_le_right ..))
  calc
    _ ≤ (κ*c.hbar)⁻¹ * x * (κ⁻¹ * (K*(M*l^3)) + (2*M)^2*(M*l)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hy (by positivity)) hz)
        (by positivity)
    _ ≤ (κ*c.hbar)⁻¹ * (K*(e*l)+e*l) * (κ⁻¹ * (K*(M*l^3)) + (2*M)^2*(M*l)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx' (by positivity)) (by positivity)
    _ = C*e := by
      rw [← hl₂]
      unfold C
      field_simp
    _ ≤ _ := hCe

end QG.Scalar.Fields
