import QG.Scalar.Measurements.Stations.Writing.PilotSpace

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Null
open QG.ScalarModel.Stations (levels)
open scoped BigOperators

namespace QG.Scalar.Measurements.Stations

open Canonical.Stations
open private pilot_levels_le from QG.Scalar.Measurements.Stations.Writing.PilotSpace

set_option autoImplicit false

/-- One rapid envelope absorbs the square root of the record count for every pilot plan. -/
theorem stationTrialRapid {C R : ℝ} (hC : 1 ≤ C) (hR : 0 < R) (d : ℕ) {δ : ℕ → ℝ}
    (hδ : ∀ N, 0 < δ N) (hr : rapid atTop (fun N : ℕ => (N:ℝ)) δ) :
    ∃ ε : ℕ → ℝ, (∀ N, 0 < ε N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) ε ∧
    ∀ᶠ N : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {w : Field x}
      {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
      {Q : Prior e χ b H} {L : ℝ} (T : PilotPlan w Q N L C),
      2*(Real.sqrt T.records.card * (8*δ N*(1+8*(R*(N:ℝ)^d)))) ≤ ε N := by
  let K : ℝ := 16*C^3*(1+8*R)
  let q : ℕ := 12+d
  let ε (N : ℕ) : ℝ := K * δ N * max 1 ((N:ℝ)^q)
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hK : 0 < K := by dsimp only [K]; positivity
  have hε (N : ℕ) : 0 < ε N :=
    mul_pos (mul_pos hK (hδ N)) (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨ε, hε, ?_, ?_⟩
  · intro p hp
    obtain ⟨A, hA, hDecay⟩ := hr (p + (q:ℝ)) (by positivity)
    refine ⟨K*A, mul_pos hK hA, ?_⟩
    filter_upwards [hDecay, eventually_ge_atTop (1 : ℕ)] with N hSmall hN
    have hOne : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hN
    have hPos := zero_lt_one.trans_le hOne
    have hExponent : (N:ℝ)^(-(p + (q:ℝ))) * (N:ℝ)^q = (N:ℝ)^(-p) := by
      rw [← Real.rpow_natCast (N:ℝ) q, ← Real.rpow_add hPos]
      congr 1
      ring
    rw [abs_of_pos (hδ N), abs_of_nonneg (Real.rpow_nonneg hPos.le _)] at hSmall
    rw [abs_of_pos (hε N), abs_of_nonneg (Real.rpow_nonneg hPos.le _)]
    change K * δ N * max 1 ((N:ℝ)^q) ≤ _
    rw [max_eq_right (one_le_pow₀ hOne)]
    calc
      _ ≤ K * (A * (N:ℝ)^(-(p + (q:ℝ)))) * (N:ℝ)^q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSmall hK.le)
          (pow_nonneg hPos.le _)
      _ = (K*A) * ((N:ℝ)^(-(p + (q:ℝ))) * (N:ℝ)^q) := by ring
      _ = _ := by rw [hExponent]
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    intro c x w e H b χ Q L T
    have hOne : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hN
    have hCard : (T.records.card : ℝ) ≤ (C*(N:ℝ)^4)^6 := by
      have h := Finset.card_le_card (pilot_records_subset T)
      rw [card_enabledPilotRecords] at h
      calc
        _ ≤ ((∏ i, levels N i (T.K i) : ℕ) : ℝ) := by exact_mod_cast h
        _ = ∏ i, (levels N i (T.K i) : ℝ) := Nat.cast_prod _ _
        _ ≤ ∏ _i : Fin 6, C*(N:ℝ)^4 :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => pilot_levels_le T hOne hC i)
        _ = _ := by simp
    have hSqrt : Real.sqrt T.records.card ≤ (C*(N:ℝ)^4)^3 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [← pow_mul]
      exact hCard
    have hGrowth : 1 + 8*(R*(N:ℝ)^d) ≤ (1+8*R)*(N:ℝ)^d := by
      calc
        _ ≤ (N:ℝ)^d + 8*(R*(N:ℝ)^d) := add_le_add (one_le_pow₀ hOne) le_rfl
        _ = _ := by ring
    have hδN : 0 < δ N := hδ N
    calc
      _ ≤ 2*((C*(N:ℝ)^4)^3 * (8*δ N*((1+8*R)*(N:ℝ)^d))) := by gcongr
      _ = ε N := by
        dsimp only [ε, K, q]
        rw [max_eq_right (one_le_pow₀ hOne), pow_add]
        ring

end QG.Scalar.Measurements.Stations
