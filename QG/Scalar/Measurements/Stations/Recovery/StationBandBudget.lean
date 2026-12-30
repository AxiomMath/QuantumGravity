import QG.Scalar.Measurements.Stations.Recovery.StationFrameCorrect
import QG.Scalar.Measurements.Stations.Pulses.StationSkewCorrectAxes
import QG.Scalar.Measurements.Survey.Rim.PilotRimUniformBound

/-! A uniform rapid budget for the finite-dimensional band frame correction. -/

noncomputable section

open Filter QG.ScalarModel QG.Canonical.StationFlags QG.Canonical.StationSources
open scoped Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationBandBudget (C : ℝ) (hC : 0 < C) (m : ℕ)
    {η : ℕ → ℝ} (hη : ∀ N, 0 < η N)
    (hr : rapid atTop (fun N : ℕ => (N:ℝ)) η) :
    ∃ ε : ℕ → ℝ, (∀ N, 0 < ε N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) ε ∧
      ∀ᶠ N : ℕ in atTop, ∀ (ι : Type) [Fintype ι] (M : ℝ),
        0 ≤ M → M ≤ C * (N:ℝ)^m →
        (Fintype.card (AxisIndex ι):ℝ) ≤ C * (N:ℝ)^m →
        StationFrameCorrectionBounds ι M (η N) (ε N) := by
  let scale (N : ℕ) := (C+1)*(N:ℝ)^m
  let budget (N : ℕ) := 32*(scale N)^5*η N
  have hRates (r : ℕ) : ∃ L ≥ 0, ∀ᶠ N : ℕ in atTop, budget N ≤ L/(N:ℝ)^r := by
    let q := 5*m
    let A := 32*(C+1)^5
    have hA : 0 ≤ A := by dsimp only [A]; positivity
    obtain ⟨L, hL, hDecay⟩ := hr ((r:ℝ)+(q:ℝ)+1) (by positivity)
    refine ⟨A*L, mul_nonneg hA hL.le, ?_⟩
    filter_upwards [hDecay, eventually_ge_atTop (1 : ℕ)] with N hDecayN hN
    have hOne : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hN
    have hPos := zero_lt_one.trans_le hOne
    rw [abs_of_pos (hη N), abs_of_nonneg (Real.rpow_nonneg hPos.le _)] at hDecayN
    have hPow : (N:ℝ)^q * (N:ℝ)^(-((r:ℝ)+(q:ℝ)+1)) ≤ ((N:ℝ)^r)⁻¹ := by
      rw [← Real.rpow_natCast (N:ℝ) q, ← Real.rpow_add hPos,
        ← Real.rpow_natCast (N:ℝ) r, ← Real.rpow_neg hPos.le]
      exact Real.rpow_le_rpow_of_exponent_le hOne (by linarith)
    have hBudget : budget N = A * (N:ℝ)^q * η N := by
      dsimp only [budget, scale, A, q]
      rw [mul_pow, ← pow_mul, mul_comm m 5]
      ring
    rw [hBudget]
    calc
      _ ≤ A * (N:ℝ)^q * (L * (N:ℝ)^(-((r:ℝ)+(q:ℝ)+1))) :=
        mul_le_mul_of_nonneg_left hDecayN (mul_nonneg hA (pow_nonneg hPos.le _))
      _ = (A*L)*((N:ℝ)^q * (N:ℝ)^(-((r:ℝ)+(q:ℝ)+1))) := by ring
      _ ≤ (A*L)/(N:ℝ)^r := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hPow (mul_nonneg hA hL.le)
  obtain ⟨ε, hε, hRapid, hBudget⟩ :=
    pilotRim_choose_rapid_bound (fun N y => budget N ≤ y) (fun h hle => h.trans hle) hRates
  refine ⟨ε, hε, hRapid, ?_⟩
  obtain ⟨L, _, hRate⟩ := hRapid 1 zero_lt_one
  have hLarge : ∀ᶠ N : ℕ in atTop, max 1 L ≤ (N:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hBudget, hRate, hLarge] with N hBudgetN hRateN hLargeN
  have hN : (1:ℝ) ≤ N := (le_max_left _ _).trans hLargeN
  have hN₀ := zero_lt_one.trans_le hN
  have hεOne : ε N ≤ 1 := by
    rw [abs_of_pos (hε N), Real.rpow_neg_one, abs_of_nonneg (inv_nonneg.mpr hN₀.le)] at hRateN
    have hDiv := (div_le_one hN₀).mpr ((le_max_right 1 L).trans hLargeN)
    exact hRateN.trans (by simpa only [div_eq_mul_inv] using hDiv)
  let x := scale N
  have hNpow : 1 ≤ (N:ℝ)^m := one_le_pow₀ hN
  have hx : 1 ≤ x := le_trans hNpow
    (le_mul_of_one_le_left (zero_le_one.trans hNpow) (by linarith only [hC]))
  have hx₀ := zero_le_one.trans hx
  have hη₀ := (hη N).le
  have hηBudget : η N ≤ budget N :=
    le_mul_of_one_le_left hη₀ (by
      have hPow : 1 ≤ x^5 := one_le_pow₀ hx
      change 1 ≤ 32*x^5
      linarith only [hPow])
  have hηOne := (hηBudget.trans hBudgetN).trans hεOne
  have hAdd {R : ℝ} (hR : R ≤ C * (N:ℝ)^m) : R + 1 ≤ x :=
    (add_le_add hR hNpow).trans_eq (by dsimp only [x, scale]; ring)
  intro ι _ M hM hMNorm hCard
  let P := 1 + ‖canonicalSkew ι‖
  let n : ℝ := Fintype.card (AxisIndex ι)
  let d := n * stationPrefixPerturbedSkew M (η N)
  let ρ := P*d
  have hP : P ≤ x := by
    rw [show P = ‖canonicalSkew ι‖ + 1 by dsimp only [P]; ring]
    exact hAdd ((stationCanonicalSkew_frobenius_le ι).trans hCard)
  have hP₁ : 1 ≤ P := le_add_of_nonneg_right (norm_nonneg _)
  have hP₀ := zero_le_one.trans hP₁
  have hn : n ≤ x := (le_add_of_nonneg_right zero_le_one).trans (hAdd hCard)
  have hMη : M + η N ≤ x := (add_le_add le_rfl hηOne).trans (hAdd hMNorm)
  have hSkew₀ : 0 ≤ stationPrefixPerturbedSkew M (η N) := by
    dsimp only [stationPrefixPerturbedSkew]
    positivity
  have hd₀ : 0 ≤ d := mul_nonneg (Nat.cast_nonneg _) hSkew₀
  have hd : d ≤ 4*x^2*η N := by
    have hSkew : stationPrefixPerturbedSkew M (η N) ≤ 2*η N*(2*x) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [hMη, hη₀]
    calc
      _ ≤ x*(2*η N*(2*x)) := mul_le_mul hn hSkew hSkew₀ hx₀
      _ = _ := by ring
  have hρ : ρ ≤ 4*x^3*η N := by
    calc
      _ ≤ x*(4*x^2*η N) := mul_le_mul hP hd hd₀ hx₀
      _ = _ := by ring
  have hSmall : 8*P^3*d ≤ budget N := by
    calc
      _ ≤ 8*x^3*(4*x^2*η N) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP₀ hP 3) (by norm_num))
          hd hd₀ (by positivity)
      _ = _ := by change _ = 32*x^5*η N; ring
  have hρBudget : ρ ≤ budget N := by
    have hP2 : 1 ≤ P^2 := one_le_pow₀ hP₁
    have hP3 : P ≤ 8*P^3 := by
      have hp := le_mul_of_one_le_left hP₀ hP2
      nlinarith only [hp, pow_nonneg hP₀ 3]
    exact (mul_le_mul_of_nonneg_right hP3 hd₀).trans hSmall
  have hError : η N + n*(M+η N)*ρ ≤ budget N := by
    calc
      _ ≤ η N + x*x*(4*x^3*η N) :=
        add_le_add le_rfl (mul_le_mul
          (mul_le_mul hn hMη (add_nonneg hM hη₀) hx₀)
          hρ (mul_nonneg hP₀ hd₀) (mul_nonneg hx₀ hx₀))
      _ ≤ budget N := by
        change η N + x*x*(4*x^3*η N) ≤ 32*x^5*η N
        have hPow : 1 ≤ x^5 := one_le_pow₀ hx
        have hFactor := le_mul_of_one_le_left hη₀ hPow
        nlinarith only [hFactor, mul_nonneg (pow_nonneg hx₀ 5) hη₀]
  exact ⟨hSmall.trans (hBudgetN.trans hεOne), hρBudget.trans hBudgetN, hError.trans hBudgetN⟩

end QG.Scalar.Measurements.Stations
