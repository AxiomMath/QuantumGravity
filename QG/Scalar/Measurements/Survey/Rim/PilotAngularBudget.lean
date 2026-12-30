import QG.Scalar.Measurements.Survey.Rim.PilotRimUniformBound
import QG.Canonical.PilotSettings

/-! A rapid angular budget uniform over the six installed pilot arms. -/

noncomputable section

open Filter QG.ScalarModel QG.Canonical.PilotSettings

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem pilotAngularBudget (D : Design) {K C : ℝ} (hK : 1 ≤ K) (hC : 0 < C)
    {ε : ℕ → ℝ} (hε : ∀ N, 0 < ε N)
    (hr : rapid atTop (fun N : ℕ => (N:ℝ)) ε) :
    ∃ η : ℕ → ℝ, (∀ N, 0 < η N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) η ∧
      ∀ N, K * ε N ≤ η N ∧ ∀ (i : Fin 6) (n : ℕ) (v : ℝ), 0 ≤ v →
        (n:ℝ) ≤ C*(N:ℝ)^(3/4:ℝ) → 2*v*Real.sqrt C ≤ D.offset i →
        K * (4*ε N*Real.sqrt (n:ℝ)*v) ≤ η N := by
  let A := ∑ i, D.offset i
  have hOffset (i : Fin 6) : D.offset i ≤ A :=
    Finset.single_le_sum (fun j _ => (D.offsetPositive j).le) (Finset.mem_univ i)
  let B := K * max 1 (2*A)
  let scale (N : ℕ) := max 1 (N:ℝ)
  let budget (N : ℕ) := B * scale N * ε N
  have hK₀ := zero_lt_one.trans_le hK
  have hB : 0 < B := mul_pos hK₀ (zero_lt_one.trans_le (le_max_left _ _))
  have hScale (N : ℕ) : 1 ≤ scale N := le_max_left _ _
  have hRates (m : ℕ) : ∃ L ≥ 0, ∀ᶠ N : ℕ in atTop, budget N ≤ L/(N:ℝ)^m := by
    obtain ⟨L, hL, hDecay⟩ := hr ((m:ℝ)+1) (by positivity)
    refine ⟨B*L, (mul_pos hB hL).le, ?_⟩
    filter_upwards [hDecay, eventually_ge_atTop (1 : ℕ)] with N hN hN₁
    have hOne : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hN₁
    have hPos := zero_lt_one.trans_le hOne
    rw [abs_of_pos (hε N), abs_of_nonneg (Real.rpow_nonneg hPos.le _)] at hN
    have hPow : (N:ℝ) * (N:ℝ)^(-((m:ℝ)+1)) = ((N:ℝ)^m)⁻¹ := by
      calc
        _ = (N:ℝ)^(1:ℝ) * (N:ℝ)^(-((m:ℝ)+1)) := by rw [Real.rpow_one]
        _ = _ := by
          rw [← Real.rpow_add hPos, show 1 + -((m:ℝ)+1) = -(m:ℝ) by ring,
            Real.rpow_neg hPos.le, Real.rpow_natCast]
    dsimp only [budget, scale]
    rw [max_eq_right hOne]
    calc
      B * (N:ℝ) * ε N ≤ B * (N:ℝ) * (L * (N:ℝ)^(-((m:ℝ)+1))) :=
        mul_le_mul_of_nonneg_left hN (mul_nonneg hB.le hPos.le)
      _ = (B*L)/(N:ℝ)^m := by rw [div_eq_mul_inv, ← hPow]; ring
  obtain ⟨u, hu, hRapid, hBudget⟩ :=
    pilotRim_choose_rapid_bound (fun N y => budget N ≤ y) (fun h hle => h.trans hle) hRates
  let η (N : ℕ) := max (u N) (budget N)
  refine ⟨η, fun N => (hu N).trans_le (le_max_left _ _), ?_, ?_⟩
  · intro p hp
    obtain ⟨L, hL, hRate⟩ := hRapid p hp
    refine ⟨L, hL, ?_⟩
    filter_upwards [hBudget, hRate] with N hN hBound
    simpa only [η, max_eq_left hN] using hBound
  · intro N
    have hη : budget N ≤ η N := le_max_right _ _
    have hFactor : K ≤ B * scale N := by
      calc
        K = K * 1 := (mul_one K).symm
        _ ≤ B := mul_le_mul_of_nonneg_left (le_max_left _ _) hK₀.le
        _ ≤ B * scale N := le_mul_of_one_le_right hB.le (hScale N)
    refine ⟨(mul_le_mul_of_nonneg_right hFactor (hε N).le).trans hη, ?_⟩
    intro i n v hv hn hCoeff
    have hPower : (N:ℝ)^(3/4:ℝ) ≤ (scale N)^2 := by
      by_cases hZero : N = 0
      · subst N
        norm_num [scale, Real.zero_rpow (by norm_num : (3/4:ℝ) ≠ 0)]
      · have hOne : (1:ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hZero)
        simpa only [scale, max_eq_right hOne, Real.rpow_two] using
          (Real.rpow_le_rpow_of_exponent_le hOne (show (3/4:ℝ) ≤ 2 by norm_num))
    have hSqrt : Real.sqrt (n:ℝ) ≤ Real.sqrt C * scale N := by
      have hBound := Real.sqrt_le_sqrt (hn.trans (mul_le_mul_of_nonneg_left hPower hC.le))
      rwa [Real.sqrt_mul hC.le, Real.sqrt_sq (zero_le_one.trans (hScale N))] at hBound
    have hAmp : 0 ≤ 2*K*scale N*ε N := by positivity [hScale N, hε N]
    apply le_trans _ hη
    calc
      K * (4*ε N*Real.sqrt (n:ℝ)*v) ≤ K * (4*ε N*(Real.sqrt C*scale N)*v) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hSqrt (by positivity [hε N])) hv) hK₀.le
      _ = (2*K*scale N*ε N) * (2*v*Real.sqrt C) := by ring
      _ ≤ (2*K*scale N*ε N) * A := mul_le_mul_of_nonneg_left (hCoeff.trans (hOffset i)) hAmp
      _ = (K*(2*A))*scale N*ε N := by ring
      _ ≤ budget N :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hK₀.le)
            (zero_le_one.trans (hScale N))) (hε N).le

end QG.Scalar.Measurements.Stations
