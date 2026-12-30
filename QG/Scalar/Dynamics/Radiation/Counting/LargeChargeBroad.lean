import QG.Scalar.Dynamics.Radiation.Counting.LargeChargeInterpolate

/-! The broad branch of the changing clock. The Hilbert error on the moving
comparison is paid below one spectral cutoff. Above it use the actual eighth graph. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

private theorem broad_clock_price {L R a D H G N : ℝ}
    (hL : 1 ≤ L) (hR : 1 ≤ R) (ha : L^(99/100 : ℝ) ≤ a)
    (hD : 0 ≤ D) (hH : 0 ≤ H) (hG : G ≤ L^(1/1000 : ℝ)) (hN : 0 ≤ N) :
    2*L^(89/50 : ℝ)*(D*L^(-(9/10 : ℝ))*R^(3/2 : ℝ)*N) + G*R*N +
      2*(L^(89/50 : ℝ))^(-(7:ℝ))*(H*L^(40/3+1/120 : ℝ)*N) ≤
      a*((2*D+1+2*H)*L^(-(1/10 : ℝ)))*R^(3/2 : ℝ)*N := by
  have hLp := zero_lt_one.trans_le hL
  have hRp := zero_lt_one.trans_le hR
  have hA : 0 ≤ a := (Real.rpow_nonneg hLp.le _).trans ha
  have hCmp (q : ℝ) (hq : q ≤ 89/100) : L^q ≤ a * L^(-(1/10 : ℝ)) := by
    calc
      _ ≤ L^(99/100 + -(1/10) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hL (by linarith)
      _ = L^(99/100 : ℝ) * L^(-(1/10 : ℝ)) := Real.rpow_add hLp _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right ha (by positivity)
  have hl := hCmp (89/50 + -(9/10)) (by norm_num)
  have hh := hCmp (89/50 * -(7:ℝ) + (40/3+1/120)) (by norm_num)
  have hg := hG.trans (hCmp _ (by norm_num))
  have hR₀ : 1 ≤ R^(3/2 : ℝ) := Real.one_le_rpow hR (by norm_num)
  have hR₁ : R ≤ R^(3/2 : ℝ) := by
    nth_rw 1 [← Real.rpow_one R]
    exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
  rw [Real.rpow_add hLp] at hl hh
  rw [Real.rpow_mul hLp.le] at hh
  calc
    _ = 2*D*(L^(89/50 : ℝ)*L^(-(9/10 : ℝ)))*R^(3/2 : ℝ)*N + G*R*N +
        2*H*((L^(89/50 : ℝ))^(-(7:ℝ))*L^(40/3+1/120 : ℝ))*1*N := by ring
    _ ≤ 2*D*(a*L^(-(1/10 : ℝ)))*R^(3/2 : ℝ)*N +
        (a*L^(-(1/10 : ℝ)))*R^(3/2 : ℝ)*N +
        2*H*(a*L^(-(1/10 : ℝ)))*R^(3/2 : ℝ)*N := by gcongr
    _ = _ := by ring

/-- The reference bound uses the raw physical charge P − C. The fitted
price can grow linearly in R at the available summation exponent. -/
theorem largeCharge_broad_clock_prices (w : Field x) (d : History)
    {L b G : ℕ → ℝ} {C : ℕ → Four} {small : ℕ → Prop}
    {D H : ℝ} (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hL : Tendsto L atTop atTop) (hG : subpower atTop L G 0)
    (hClock : ∀ᶠ n in atTop, ¬small n → (L n)^(99/100 : ℝ) ≤ L n*b n^4)
    (hCentre : ∀ᶠ n in atTop, ‖C n‖ ≤ (L n)^(89/50 : ℝ))
    (hHigh : ∀ᶠ n in atTop, ∀ v : x.H.E, (∀ᵐ e ∂x.F.energy.law v,
        1+e ≤ (L n)^(41/100 : ℝ)) →
      x.D.energy.graphBound 8 (exitRun w d (L n) (b n) (x.F.scaling (L n) v))
        (H*(L n)^(40/3+1/120 : ℝ)*‖v‖))
    (hBand : ∀ᶠ n in atTop, ¬small n → ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(41/100 : ℝ) →
      ∀ v : x.H.E, (∀ᵐ e ∂x.F.energy.law v, (2 : ℝ)^j ≤ 1+e ∧
        1+e ≤ 2*(2 : ℝ)^j ∧ 1+e ≤ (L n)^(41/100 : ℝ)) →
      let R := (2 : ℝ)^j
      let u := exitRun w d (L n) (b n) (x.F.scaling (L n) v)
      ∃ y : x.H.E, ‖u-y‖ ≤ D*(L n)^(-(9/10 : ℝ))*R^(3/2 : ℝ)*‖v‖ ∧
        CenteredChargeBound x (C n) y (|G n| * R*‖v‖)) :
    ∃ price : ℕ → ℝ, Tendsto price atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, 0 ≤ price n ∧ (¬small n → ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(41/100 : ℝ) →
        ∀ v : x.H.E, (∀ᵐ e ∂x.F.energy.law v, (2 : ℝ)^j ≤ 1+e ∧
          1+e ≤ 2*(2 : ℝ)^j ∧ 1+e ≤ (L n)^(41/100 : ℝ)) →
        CenteredChargeBound x (C n) (exitRun w d (L n) (b n) (x.F.scaling (L n) v))
          ((L n*b n^4)*price n*((2 : ℝ)^j)^(3/2 : ℝ)*‖v‖)) := by
  let K := 2*D+1+2*H
  refine ⟨fun n => K*(L n)^(-(1/10 : ℝ)), ?_, ?_⟩
  · simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/10)).comp hL).const_mul K
  filter_upwards [hL.eventually (eventually_ge_atTop 1), hG (1/1000) (by norm_num),
    hClock, hCentre, hHigh, hBand] with n hLn hGn hClock hCentre hHigh hBand
  have hG' : |G n| ≤ (L n)^(1/1000 : ℝ) := by simpa only [zero_add] using hGn
  have hLp := zero_lt_one.trans_le hLn
  refine ⟨by dsimp [K]; positivity, fun hLarge j hj v hv => ?_⟩
  obtain ⟨y,hDiff,hRef⟩ := hBand hLarge j hj v hv
  have hActual := hHigh v (hv.mono fun _ he => he.2.2)
  exact (centeredCharge_of_eighth_compare (Real.one_le_rpow hLn (by norm_num : (0:ℝ) ≤ 89/50))
    hCentre hDiff hActual hRef).mono (broad_clock_price hLn (one_le_pow₀ (by norm_num))
      (hClock hLarge) hD hH hG' (norm_nonneg v))

end QG.Scalar.Dynamics.Radiation
