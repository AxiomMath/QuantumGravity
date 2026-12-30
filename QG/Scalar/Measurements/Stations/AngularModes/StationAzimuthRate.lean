import QG.Scalar.Measurements.Stations.AngularModes.StationAngularAzimuth
import QG.Scalar.Measurements.Survey.Rim.PilotRimUniformBound

/-! A single rapid azimuthal error for all station scales and signed carriers. -/

namespace QG.Scalar.Measurements.Stations

open Filter QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open scoped ContDiff

set_option autoImplicit false

private theorem stationBandCount_sq_le {N : ℕ} (hN : 2 ≤ N) (k : Scale N) :
    (k.s : ℝ)^2 ≤ 8*(N : ℝ) := by
  let x := 2 + (N : ℝ)
  have hx : 0 < x := by dsimp [x]; positivity
  have hSqrt : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hLog : Real.log x = 2 * Real.log (Real.sqrt x) := calc
    _ = Real.log ((Real.sqrt x)^2) := congrArg Real.log (Real.sq_sqrt hx.le).symm
    _ = _ := by rw [Real.log_pow]; norm_num
  have hBand : (k.s : ℝ) ≤ 2 * Real.sqrt x := by
    have hk : (k.s : ℝ) ≤ Real.log x := k.usable.2.1
    linarith only [hk, hLog, Real.log_le_sub_one_of_pos hSqrt]
  have hSquare := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) k.s) hBand 2
  rw [mul_pow, Real.sq_sqrt hx.le] at hSquare
  have hNReal : (2 : ℝ) ≤ N := by exact_mod_cast hN
  dsimp only [x] at hSquare
  linarith only [hSquare, hNReal]

/-- The azimuthal tail admits one positive rapid bound independent of the
chosen scale data, band, carrier and phase. -/
theorem stationAzimuthRate {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {D : ℝ} (hD : 0 < D) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ rapid atTop (fun n : ℕ => (n:ℝ)) ε ∧
      ∀ᶠ N : ℕ in atTop, ∀ (k : Scale N) (i : Fin k.s) (u μ m : ℝ), 0 ≤ μ →
        |μ/N - stationBandCentre u D i| ≤ D/(4*k.s) → m/N ∉ stationBandWindow u D i →
        ∀ φ : ℝ, ‖transform1 (fun y => χ y * Real.cos (μ*y+φ)) m‖ ≤ ε N := by
  let good (N : ℕ) (a : ℝ) : Prop :=
    ∀ (k : Scale N) (i : Fin k.s) (u μ m : ℝ), 0 ≤ μ →
      |μ/N - stationBandCentre u D i| ≤ D/(4*k.s) → m/N ∉ stationBandWindow u D i →
      ∀ φ : ℝ, ‖transform1 (fun y => χ y * Real.cos (μ*y+φ)) m‖ ≤ a
  refine pilotRim_choose_rapid_bound good ?_ ?_
  · intro N a b ha hab k i u μ m hμ hCarrier hOutside φ
    exact (ha k i u μ m hμ hCarrier hOutside φ).trans hab
  · intro r
    obtain ⟨C, hC, hDecay⟩ := stationAngularAzimuth hχ hc (2*r)
    let K := (8/D)^2 * 8
    have hK : 0 ≤ K := mul_nonneg (sq_nonneg _) (by norm_num)
    refine ⟨C*K^r, mul_nonneg hC.le (pow_nonneg hK _), ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    intro k i u μ m hμ hCarrier hOutside φ
    have hNPos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hBase : (8*(k.s : ℝ)/(D*N))^2 ≤ K/N := calc
      _ = (8/D)^2 * ((k.s : ℝ)^2/(N : ℝ)^2) := by
        rw [mul_div_mul_comm, mul_pow, div_pow (k.s : ℝ) (N : ℝ)]
      _ ≤ (8/D)^2 * ((8*(N : ℝ))/(N : ℝ)^2) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (stationBandCount_sq_le hN k) (sq_nonneg _))
          (sq_nonneg _)
      _ = K/N := by
        dsimp only [K]
        rw [pow_two (N : ℝ), mul_div_mul_right _ _ hNPos.ne', mul_div_assoc]
    have hPower : (8*(k.s : ℝ)/(D*N))^(2*r) ≤ K^r/(N : ℝ)^r := by
      rw [pow_mul, ← div_pow]
      exact pow_le_pow_left₀ (sq_nonneg _) hBase r
    calc
      _ ≤ C * (8*(k.s : ℝ)/(D*N))^(2*r) :=
        hDecay i hD hNPos hμ hCarrier hOutside φ
      _ ≤ C * (K^r/(N : ℝ)^r) := mul_le_mul_of_nonneg_left hPower hC.le
      _ = _ := by rw [mul_div_assoc]


end QG.Scalar.Measurements.Stations
