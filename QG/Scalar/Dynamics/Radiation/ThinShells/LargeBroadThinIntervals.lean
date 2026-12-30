import QG.Scalar.Dynamics.Einstein.Opening.OpeningIntervals
import QG.Scalar.Dynamics.Radiation.ThinShells.LargeBroadThinVariation

/-! A signed thin-set variation bound propagates the opening interval price. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Einstein
open QG.Canonical.RadialDelay (legEnergy)

set_option autoImplicit false

theorem broad_thin_intervals {c : Constants} {L : ℕ → ℝ} {x z : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hx : OpeningIntervals c L x)
    (h : ∀ᶠ n in atTop, ∃ (r T t : ℝ) (grad : Amp → Amp) (y : ℝ → Amp),
      solves r grad (toEnergy c (x n)) y T ∧ |t| ≤ T ∧ |t| ≤ (L n)^(1/20:ℝ) ∧
      toEnergy c (z n) =ᵐ[volume] y t ∧
      ∀ s ∈ uIcc (0:ℝ) t, ∀ V : Set Space3, MeasurableSet V → volume V < ⊤ →
        |2 * (pairAmp (grad (y s)) (vectorField (V.indicator (y s)))).re| ≤
          (L n)^(1/20:ℝ) * Real.sqrt (volume.real V)) :
    OpeningIntervals c L z := by
  obtain ⟨K, hK, hx⟩ := hx
  refine ⟨K + 1, by positivity, ?_⟩
  filter_upwards [hx, h, hL.eventually (opening_interval_volume c), hL.eventually_ge_atTop 1]
    with n hBase hSol hVolume hn
  intro lo hi hlo hOrder hTop hWidth
  obtain ⟨r, T, t, grad, y, hSolve, ht, htScale, hEq, hPair⟩ := hSol
  let V := (legEnergy c) ⁻¹' Icc lo hi
  let ρ := (L n)^(-1/200 : ℝ)
  have hPos : 0 < L n := zero_lt_one.trans_le hn
  have hρ : 0 ≤ ρ := Real.rpow_nonneg hPos.le _
  have hV : MeasurableSet V := measurableSet_Icc.preimage (by unfold legEnergy; fun_prop)
  obtain ⟨hFinite, hVol⟩ : volume V < ⊤ ∧ volume.real V ≤ (L n)^(-3/10 : ℝ) :=
    hVolume lo hi hlo hOrder hTop hWidth
  have hRoot : Real.sqrt (volume.real V) ≤ (L n)^(-3/20 : ℝ) := by
    refine (Real.sqrt_le_sqrt hVol).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hPos.le]
    norm_num
  have hDrift : ((L n)^(1/20 : ℝ) * Real.sqrt (volume.real V)) * |t| ≤ ρ^2 := calc
    _ ≤ ((L n)^(1/20 : ℝ) * (L n)^(-3/20 : ℝ)) * (L n)^(1/20 : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hRoot (Real.rpow_nonneg hPos.le _)) htScale
        (abs_nonneg _) (by positivity)
    _ = (L n)^(-1/20 : ℝ) := by
      rw [← Real.rpow_add hPos, ← Real.rpow_add hPos]
      norm_num
    _ ≤ ρ^2 := by
      dsimp only [ρ]
      rw [← Real.rpow_mul_natCast hPos.le]
      apply Real.rpow_le_rpow_of_exponent_le hn
      norm_num
  have hChange := broad_thin_variation hSolve ht hV (fun s hs => hPair s hs V hV hFinite)
  have hMasked : V.indicator (toEnergy c (z n)) =ᵐ[volume] V.indicator (y t) :=
    hEq.mono fun k hk => by by_cases hMem : k ∈ V <;> simp [hMem, hk]
  have hNorm : normAmp (V.indicator (toEnergy c (z n))) = normAmp (V.indicator (y t)) := by
    unfold normAmp
    rw [realFrame_pair_congr hMasked hMasked]
  rw [← hNorm] at hChange
  have hStart : normAmp (V.indicator (toEnergy c (x n))) ≤ K * ρ :=
    hBase lo hi hlo hOrder hTop hWidth
  change normAmp (V.indicator (toEnergy c (z n))) ≤ (K + 1) * ρ
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by positivity) hρ)).mp
  calc
    _ ≤ normAmp (V.indicator (toEnergy c (x n)))^2 + ρ^2 :=
      hChange.trans (add_le_add le_rfl hDrift)
    _ ≤ (K * ρ)^2 + ρ^2 :=
      add_le_add (pow_le_pow_left₀ (Real.sqrt_nonneg _) hStart 2) le_rfl
    _ ≤ ((K + 1) * ρ)^2 := by nlinarith only [mul_nonneg hK (sq_nonneg ρ)]

end QG.Scalar.Dynamics.Radiation
