import QG.ScalarModel.NullProfiles

/-! The whole-line trace energy of the joined jets. -/

open MeasureTheory QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Squared radial derivative and degree-weighted squared trace of one mode. -/
noncomputable def stationCellTraceEnergy (F : Profile) (m : ModeIndex) : ℝ :=
  ∫ x, (deriv (F m) x)^2 + (1+(m.degree:ℝ))^2 * (F m x)^2

theorem stationCellTraceEnergy_eq (F : Profile) (m : ModeIndex) (q : ℕ)
    (hi : ∀ l : ℕ, Integrable (fun x => (iteratedDeriv l (F m) x)^2)) :
    (1+(m.degree:ℝ))^(2*q) * stationCellTraceEnergy F m =
      (1+(m.degree:ℝ))^(2*(q+1)) * (∫ x, (iteratedDeriv 0 (F m) x)^2) +
      (1+(m.degree:ℝ))^(2*q) * (∫ x, (iteratedDeriv 1 (F m) x)^2) := by
  have hValue := hi 0
  have hDeriv := hi 1
  rw [iteratedDeriv_zero] at hValue
  rw [iteratedDeriv_one] at hDeriv
  rw [stationCellTraceEnergy,iteratedDeriv_zero,iteratedDeriv_one,integral_add hDeriv
    (hValue.const_mul _),integral_const_mul,show 2*(q+1) = 2*q+2 by omega,pow_add]
  ring

theorem stationCellTraceEnergy_bound (F : Profile) (j q : ℕ)
    {N Q A B : ℝ} (hN : 0 < N)
    (hi : ∀ m, ∀ l : ℕ, Integrable (fun x => (iteratedDeriv l (F m) x)^2))
    (h₀ : let f := fun m : ModeIndex => (1+(m.degree:ℝ))^(2*(q+1)) *
      ∫ x, (iteratedDeriv 0 (F m) x)^2
      Summable f ∧ (∑' m, f m) ≤ A * (N^(2*(j+0+(q+1)))/N) * Q)
    (h₁ : let f := fun m : ModeIndex => (1+(m.degree:ℝ))^(2*q) *
      ∫ x, (iteratedDeriv 1 (F m) x)^2
      Summable f ∧ (∑' m, f m) ≤ B * (N^(2*(j+1+q))/N) * Q) :
    let f := fun m : ModeIndex => (1+(m.degree:ℝ))^(2*q) * stationCellTraceEnergy F m
    Summable f ∧ (∑' m, f m) ≤ (A+B) * N^(2*(j+q)+1) * Q := by
  intro f
  let f₀ (m : ModeIndex) := (1+(m.degree:ℝ))^(2*(q+1)) * ∫ x, (F m x)^2
  let f₁ (m : ModeIndex) := (1+(m.degree:ℝ))^(2*q) * ∫ x, (deriv (F m) x)^2
  simp only [iteratedDeriv_zero] at h₀
  simp only [iteratedDeriv_one] at h₁
  change Summable f₀ ∧ _ at h₀
  change Summable f₁ ∧ _ at h₁
  have hf : f = fun m => f₀ m + f₁ m := by
    funext m
    simpa only [iteratedDeriv_zero,iteratedDeriv_one] using stationCellTraceEnergy_eq F m q (hi m)
  rw [hf]
  refine ⟨h₀.1.add h₁.1, ?_⟩
  rw [h₀.1.tsum_add h₁.1]
  have hScale : N^(2*(j+q)+2)/N = N^(2*(j+q)+1) := by
    rw [pow_succ N (2*(j+q)+1), mul_div_cancel_right₀ _ hN.ne']
  have hBound := add_le_add h₀.2 h₁.2
  rw [show 2*(j+0+(q+1)) = 2*(j+q)+2 by omega,
    show 2*(j+1+q) = 2*(j+q)+2 by omega, hScale,
    ← add_mul, ← add_mul] at hBound
  exact hBound


end QG.Scalar.Measurements.Stations
