import QG.Scalar.Measurements.Stations.Recovery.StationBandBudget

/-! One rapid correction budget for all three installed band groups. -/

noncomputable section

open Filter QG.ScalarModel QG.Canonical.StationFlags

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationBandUniform {K G M B : ℝ} (hK : 1 ≤ K) (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hB : 0 < B) {η ζ : ℕ → ℝ} (hη : ∀ N, 0 < η N) (hζ : ∀ N, 0 < ζ N)
    (hr : rapid atTop (fun N : ℕ => (N:ℝ)) η)
    (hs : rapid atTop (fun N : ℕ => (N:ℝ)) ζ) :
    ∃ ε : ℕ → ℝ, (∀ N, 0 < ε N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) ε ∧
      ∀ᶠ N : ℕ in atTop, ∀ (ι : Type) [Fintype ι],
        (Fintype.card (AxisIndex ι):ℝ) ≤ B*(N:ℝ)^3 →
        StationFrameCorrectionBounds ι (K*η N + K*K*G + K*M)
          (K*η N + K*K*η N + ζ N) (ε N) := by
  have hK₀ := zero_lt_one.trans_le hK
  let err (N : ℕ) := K*η N + K*K*η N + ζ N
  have hErr (N : ℕ) : 0 < err N := by dsimp only [err]; positivity [hη N, hζ N]
  have hRapid : rapid atTop (fun N : ℕ => (N:ℝ)) err := by
    intro p hp
    obtain ⟨a, ha, hRateη⟩ := hr p hp
    obtain ⟨b, hb, hRateζ⟩ := hs p hp
    refine ⟨K*a+K*K*a+b, by positivity, ?_⟩
    filter_upwards [hRateη, hRateζ] with N hNη hNζ
    rw [abs_of_pos (hη N)] at hNη
    rw [abs_of_pos (hζ N)] at hNζ
    rw [abs_of_pos (hErr N)]
    let r := |(N:ℝ)^(-p)|
    change K*η N + K*K*η N + ζ N ≤ (K*a+K*K*a+b)*r
    calc
      _ ≤ K*(a*r) + K*K*(a*r) + b*r :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hNη hK₀.le)
          (mul_le_mul_of_nonneg_left hNη (mul_nonneg hK₀.le hK₀.le))) hNζ
      _ = _ := by ring
  let L := max B (K+K*K*G+K*M)
  have hBL : B ≤ L := le_max_left _ _
  have hL := hB.trans_le hBL
  obtain ⟨ε, hε, hRapidε, hBudget⟩ := stationBandBudget L hL 3 hErr hRapid
  refine ⟨ε, hε, hRapidε, ?_⟩
  obtain ⟨a, _, hDecay⟩ := hr 1 zero_lt_one
  have hLarge : ∀ᶠ N : ℕ in atTop, max 1 a ≤ (N:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hBudget, hDecay, hLarge] with N hBudgetN hDecayN hLargeN
  have hOne : (1:ℝ) ≤ N := (le_max_left _ _).trans hLargeN
  have hPos := zero_lt_one.trans_le hOne
  have hηOne : η N ≤ 1 := by
    rw [abs_of_pos (hη N), Real.rpow_neg_one, abs_of_nonneg (inv_nonneg.mpr hPos.le)] at hDecayN
    have hDiv := (div_le_one hPos).mpr ((le_max_right 1 a).trans hLargeN)
    exact hDecayN.trans (by simpa only [div_eq_mul_inv] using hDiv)
  have hNorm : K*η N + K*K*G + K*M ≤ L*(N:ℝ)^3 := by
    calc
      _ ≤ K*1 + K*K*G + K*M :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hηOne hK₀.le) le_rfl) le_rfl
      _ ≤ L := by rw [mul_one]; exact le_max_right _ _
      _ ≤ _ := le_mul_of_one_le_right hL.le (one_le_pow₀ hOne)
  intro ι _ hCard
  exact hBudgetN ι _ (by positivity [hη N]) hNorm
    (hCard.trans (mul_le_mul_of_nonneg_right hBL (pow_nonneg hPos.le _)))

end QG.Scalar.Measurements.Stations
