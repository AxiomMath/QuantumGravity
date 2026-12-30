import QG.Scalar.Measurements.Stations.Cells.StationCellTraceEnergy

/-! Per-mode trace cost for a variation and its reference profile. -/

noncomputable section

open MeasureTheory QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The squared trace and derivative bounds give a common cost with
the fourth power of the degree at scale `N`. -/
theorem stationVary_cost {C H A₀ A₁ K : ℝ} (hC : 0 ≤ C) (hH : 0 ≤ H) :
    ∃ L > (0:ℝ), ∀ {N D q : ℝ}, 1 ≤ N → 0 ≤ q →
    ∀ (f g : Profile) (m : ModeIndex),
      Integrable (fun x => (f m x)^2) → (∫ x, (f m x)^2) ≤ C*N*D^2*q →
      Integrable (fun x => (deriv (f m) x)^2) → (∫ x, (deriv (f m) x)^2) ≤ C*N^3*D^2*q →
      Integrable (fun x => (g m x)^2) → (∫ x, (g m x)^2) ≤ H/N * A₀^2 * q →
      Integrable (fun x => (deriv (g m) x)^2) →
      (∫ x, (deriv (g m) x)^2) ≤ H/N * (A₁*N)^2 * q →
      stationCellTraceEnergy f m + (1+(m.degree:ℝ))^2 * (K*D)^2 * stationCellTraceEnergy g m ≤
        L*N^3*D^2*(1+(m.degree:ℝ)/N)^4*q := by
  let B := 2*C + H*K^2*(A₀^2+A₁^2)
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  refine ⟨B+1, by linarith only [hB], ?_⟩
  intro N D q hN hq f g m hf₀ hfVal hf₁ hfDeriv hg₀ hgVal hg₁ hgDeriv
  have hNPos : 0 < N := zero_lt_one.trans_le hN
  let a : ℝ := 1 + (m.degree:ℝ)
  let z : ℝ := 1 + (m.degree:ℝ)/N
  let R := N^3*D^2*z^4*q
  have hDegree : a ≤ N*z := by
    dsimp [a, z]
    rw [mul_add, mul_one, mul_div_cancel₀ _ hNPos.ne']
    exact add_le_add hN le_rfl
  have hSquare : a^2 ≤ N^2*z^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by dsimp [a]; positivity) hDegree 2
  have hz : 1 ≤ z := le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hNPos.le)
  have hz₂ : 1 ≤ z^2 := one_le_pow₀ hz
  have hz₄ : z^2 ≤ z^4 := pow_le_pow_right₀ hz (by decide)
  have hEnergy (F : Profile) (h₀ : Integrable (fun x => (F m x)^2))
      (h₁ : Integrable (fun x => (deriv (F m) x)^2)) :
      stationCellTraceEnergy F m =
        (∫ x, (deriv (F m) x)^2) + a^2*(∫ x, (F m x)^2) := by
    rw [stationCellTraceEnergy, integral_add h₁ (h₀.const_mul _), integral_const_mul]
  have hfBound : stationCellTraceEnergy f m ≤ (2*C)*R := by
    rw [hEnergy f hf₀ hf₁]
    calc
      _ ≤ C*N^3*D^2*q + (N^2*z^2)*(C*N*D^2*q) :=
        add_le_add hfDeriv
          ((mul_le_mul_of_nonneg_left hfVal (sq_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hSquare (by positivity)))
      _ = (C*N^3*D^2*q)*(1+z^2) := by ring
      _ ≤ (C*N^3*D^2*q)*(2*z^4) :=
        mul_le_mul_of_nonneg_left (by linarith only [hz₂, hz₄]) (by positivity)
      _ = _ := by dsimp [R]; ring
  have hgBound : stationCellTraceEnergy g m ≤ H*N*(A₀^2+A₁^2)*z^2*q := by
    rw [hEnergy g hg₀ hg₁]
    calc
      _ ≤ H/N*(A₁*N)^2*q + (N^2*z^2)*(H/N*A₀^2*q) :=
        add_le_add hgDeriv
          ((mul_le_mul_of_nonneg_left hgVal (sq_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hSquare (by positivity)))
      _ = H*N*A₁^2*q + H*N*A₀^2*z^2*q := by field_simp
      _ ≤ (H*N*A₁^2*q)*z^2 + H*N*A₀^2*z^2*q := by
        refine add_le_add ?_ le_rfl
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hz₂ (show 0 ≤ H*N*A₁^2*q by positivity)
      _ = _ := by ring
  have hgWeighted : a^2*(K*D)^2*stationCellTraceEnergy g m ≤
      (H*K^2*(A₀^2+A₁^2))*R := by
    calc
      _ ≤ a^2*(K*D)^2*(H*N*(A₀^2+A₁^2)*z^2*q) :=
        mul_le_mul_of_nonneg_left hgBound (by positivity)
      _ ≤ (N^2*z^2)*(K*D)^2*(H*N*(A₀^2+A₁^2)*z^2*q) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hSquare (sq_nonneg _)) (by positivity)
      _ = _ := by dsimp [R]; ring
  change stationCellTraceEnergy f m + a^2*(K*D)^2*stationCellTraceEnergy g m ≤ _
  calc
    _ ≤ (2*C)*R + (H*K^2*(A₀^2+A₁^2))*R := add_le_add hfBound hgWeighted
    _ = B*R := by rw [← add_mul]
    _ ≤ (B+1)*R := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by dsimp [R]; positivity)
    _ = _ := by dsimp [R, z]; ring

end QG.Scalar.Measurements.Stations
