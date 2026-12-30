import QG.Scalar.Measurements.Survey.Estimation.PilotRiskRates

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter
open scoped Topology

set_option autoImplicit false

private theorem stationReaderError_absorb (A : ℝ) {α β : ℝ} (h : β < α) :
    ∀ᶠ N : ℕ in atTop, A * pilotDecay N α ≤ pilotDecay N β := by
  have hLimit : Tendsto (fun N : ℕ => pilotDecay N (α-β)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp tendsto_natCast_atTop_atTop
  have hProduct : Tendsto (fun N : ℕ => A * pilotDecay N (α-β)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hLimit.const_mul A
  filter_upwards [eventually_gt_atTop (0:ℕ), hProduct.eventually_le_const (by norm_num : (0:ℝ) < 1)]
    with N hN hSmall
  calc
    A * pilotDecay N α = (A * pilotDecay N (α-β)) * pilotDecay N β := by
      rw [mul_assoc, pilotDecay_mul hN, sub_add_cancel]
    _ ≤ 1 * pilotDecay N β := mul_le_mul_of_nonneg_right hSmall (pilotDecay_pos hN β).le
    _ = _ := one_mul _

/-- The installed-axis and geometry errors on a good record fit the
displacement budget and the velocity comparison on the common test window. -/
theorem stationReaderError {b K R H Γ M : ℝ} (hb : 0 < b) (hK : 1 ≤ K) (hR : 0 ≤ R)
    (hH : 0 ≤ H) (hΓ : 0 < Γ) (hM : 1 ≤ M) :
    ∀ᶠ N : ℕ in atTop, ∀ {x : ℝ}, 0 ≤ x → x ≤ pilotDecay N (31/8) →
    let ω := (N:ℝ)/b
    let a := b/(N:ℝ)^2
    let δ := pilotDecay N (11/4)
    let ν := pilotDecay N (3/2)
    let e := Γ*(N:ℝ)^3*(K*pilotDecay N 6)
    let d := H*(1+ω)*x
    e + R*N*x ≤ δ ∧
      (e + R*N*x + e ≤ M*ν) ∧
      d ≤ M*ν ∧ d + 2*M*(ω*a)^3 ≤ M*(ω*a)*ν := by
  let A := Γ*K
  let B := H*(1+b⁻¹)
  filter_upwards [eventually_gt_atTop (0:ℕ),
    stationReaderError_absorb (2*A+R) (α := 23/8) (β := 11/4) (by norm_num),
    stationReaderError_absorb (B+2*M) (α := 23/8) (β := 5/2) (by norm_num)]
    with N hN hPositionTail hVelocityTail
  intro x hx₀ hx ω a δ ν e d
  have hN₀ : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hN₁ : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hA : 0 ≤ A := mul_nonneg hΓ.le (zero_le_one.trans hK)
  have hB : 0 ≤ B := mul_nonneg hH (by positivity)
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hGrowth : pilotDecay N (-1) = (N:ℝ) := by norm_num [pilotDecay]
  have hCube : (N:ℝ)^3 = pilotDecay N (-3) := by
    rw [← hGrowth, pilotDecay_pow]
    norm_num
  have hRate := pilotDecay_antitone hN (α := 23/8) (β := 3) (by norm_num)
  have hError : e ≤ A * pilotDecay N (23/8) := calc
    e = A * ((N:ℝ)^3 * pilotDecay N 6) := by dsimp only [e, A]; ring
    _ = A * pilotDecay N 3 := by rw [hCube, pilotDecay_mul hN]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hRate hA
  have hFit : (N:ℝ)*x ≤ pilotDecay N (23/8) := calc
    _ ≤ (N:ℝ) * pilotDecay N (31/8) := mul_le_mul_of_nonneg_left hx hN₀.le
    _ = _ := by rw [← hGrowth, pilotDecay_mul hN]; norm_num
  have hPosition : e + R*N*x + e ≤ δ := calc
    _ = e + R*((N:ℝ)*x) + e := by ring
    _ ≤ A*pilotDecay N (23/8) + R*pilotDecay N (23/8) + A*pilotDecay N (23/8) :=
      add_le_add (add_le_add hError (mul_le_mul_of_nonneg_left hFit hR)) hError
    _ = (2*A+R)*pilotDecay N (23/8) := by ring
    _ ≤ δ := hPositionTail
  have hFrequency : 1+ω ≤ (1+b⁻¹)*(N:ℝ) := calc
    1+ω ≤ (N:ℝ)+ω := add_le_add hN₁ le_rfl
    _ = _ := by dsimp only [ω]; rw [div_eq_mul_inv]; ring
  have hDisplacement : d ≤ B * pilotDecay N (23/8) := calc
    d ≤ (H*((1+b⁻¹)*(N:ℝ)))*x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFrequency hH)
        hx₀
    _ = B*((N:ℝ)*x) := by dsimp only [B]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hFit hB
  have hUnit : ω*a = pilotDecay N 1 := calc
    _ = (N:ℝ)⁻¹ := by dsimp only [ω, a]; field_simp [hb.ne', hN₀.ne']
    _ = _ := by simp [pilotDecay, Real.rpow_neg hN₀.le]
  have hRemainder : (ω*a)^3 ≤ pilotDecay N (23/8) := by
    rw [hUnit, pilotDecay_pow]
    simpa using hRate
  have hVelocity : d+2*M*(ω*a)^3 ≤ M*(ω*a)*ν := calc
    _ ≤ B*pilotDecay N (23/8) + 2*M*pilotDecay N (23/8) :=
      add_le_add hDisplacement (mul_le_mul_of_nonneg_left hRemainder (by positivity))
    _ = (B+2*M)*pilotDecay N (23/8) := by ring
    _ ≤ pilotDecay N (5/2) := hVelocityTail
    _ ≤ M*pilotDecay N (5/2) := le_mul_of_one_le_left (pilotDecay_pos hN _).le hM
    _ = _ := by dsimp only [ν]; rw [hUnit, mul_assoc, pilotDecay_mul hN]; norm_num
  have he : 0 ≤ e := by dsimp only [e]; positivity [pilotDecay_pos hN 6, zero_le_one.trans hK]
  have hδν : δ ≤ ν := pilotDecay_antitone hN (by norm_num)
  have hν : 0 ≤ ν := (pilotDecay_pos hN _).le
  have hωa : 0 ≤ ω*a := hUnit.symm ▸ (pilotDecay_pos hN 1).le
  have hωa₁ : ω*a ≤ 1 := by
    rw [hUnit]
    simpa [pilotDecay] using (pilotDecay_antitone hN (α := 0) (β := 1) (by norm_num))
  refine ⟨(le_add_of_nonneg_right he).trans hPosition,
    hPosition.trans (hδν.trans (le_mul_of_one_le_left hν hM)), ?_, hVelocity⟩
  calc
    d ≤ d+2*M*(ω*a)^3 := le_add_of_nonneg_right (by positivity)
    _ ≤ M*(ω*a)*ν := hVelocity
    _ ≤ M*ν := by
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM₀ hωa₁) hν

end QG.Scalar.Measurements.Stations
