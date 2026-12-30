import QG.Scalar.Dynamics.Radiation.ThinShells.LargeBroadSelectedNumber

/-! Rapid suppression at the physical band occupation cutoff. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields
open QG.Scalar.Laboratory

set_option autoImplicit false

/-- Both occupation cutoffs may grow as the three-halves power of the
scale. The eventual threshold is uniform in the band, mode list,
displacement and incident vector. -/
theorem broad_selected_suppression {H : Hilbert} (S : Sectors H) {K : ℝ}
    (hK : 0 < K) (q : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ {m n : ℕ}, (m : ℝ) ≤ K * l^(3/2 : ℝ) →
      (n : ℝ) ≤ K * l^(3/2 : ℝ) →
      ∀ {d : ℕ} (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
        (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
        {V : Set Space3} (hV : MeasurableSet V)
        (_hs : ∀ i, ∀ᵐ k ∂volume, k ∉ V → e i k = 0) (j : Fin d) {g : Amp},
      Amplitude g → l^(7/8 : ℝ) ≤ |(pairAmp g (e j)).re| → ∀ v : H.E,
        ((relativeEntry_countBandNumber V hV).spectral S).P (Iic (n : ℝ)) v = v →
        ‖newton_hit_occupation_cut S e he ho m (S.displacement g v)‖ ≤ (l^q)⁻¹ * ‖v‖ := by
  let p : ℕ := 8 * (q + 1)
  let C : ℝ := 4 * Real.sqrt (K + p)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop ((C / 2)^p)]
    with l hl hLarge
  intro m n hm hn d e he ho V hV hs j g hg hOverlap v hv
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hScale : 1 ≤ l^(3/2 : ℝ) := Real.one_le_rpow hl (by norm_num)
  have hCap (a : ℕ) (ha : (a : ℝ) ≤ K * l^(3/2 : ℝ)) :
      Real.sqrt ((a : ℝ) + p) ≤ Real.sqrt (K + p) * l^(3/4 : ℝ) := by
    have hBound : (a : ℝ) + p ≤ (K + p) * l^(3/2 : ℝ) := by
      rw [add_mul]
      exact add_le_add ha (le_mul_of_one_le_right (Nat.cast_nonneg p) hScale)
    refine (Real.sqrt_le_sqrt hBound).trans_eq ?_
    rw [Real.sqrt_mul (by positivity : 0 ≤ K + (p : ℝ)),
      Real.sqrt_eq_rpow (l^(3/2 : ℝ)), ← Real.rpow_mul hl₀.le]
    norm_num
  have hRate : 2 * Real.sqrt ((m : ℝ) + p) + 2 * Real.sqrt ((n : ℝ) + p) ≤
      C * l^(3/4 : ℝ) := by
    dsimp only [C]
    linarith only [hCap m hm, hCap n hn]
  have hSize : 2 * l^(7/8 : ℝ) ≤ |2 * (pairAmp g (e j)).re| := by
    rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    exact mul_le_mul_of_nonneg_left hOverlap (by norm_num)
  have hRatePower : (l^(3/4 : ℝ))^p = l^(6*(q+1)) := by
    rw [← Real.rpow_mul_natCast hl₀.le, ← Real.rpow_natCast l (6*(q+1))]
    congr 1
    dsimp only [p]
    push_cast
    ring
  have hSignalPower : (l^(7/8 : ℝ))^p = l^(7*(q+1)) := by
    rw [← Real.rpow_mul_natCast hl₀.le, ← Real.rpow_natCast l (7*(q+1))]
    congr 1
    dsimp only [p]
    push_cast
    ring
  have hCoeff : C^p ≤ 2^p * l := by
    rw [div_pow] at hLarge
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^p)).mp hLarge
  have hPower : (C * l^(3/4 : ℝ))^p * l^q ≤ (2 * l^(7/8 : ℝ))^p := by
    rw [mul_pow C (l^(3/4 : ℝ)), mul_pow (2 : ℝ) (l^(7/8 : ℝ)), hRatePower, hSignalPower]
    calc
      _ ≤ ((2 : ℝ)^p * l) * l^(6*(q+1)) * l^q := by gcongr
      _ = _ := by
        rw [show 7*(q+1) = 1 + 6*(q+1) + q by omega, pow_add, pow_add, pow_one]
        ring
  let y := newton_hit_occupation_cut S e he ho m (S.displacement g v)
  have hW := broad_selected_weyl S e he ho hV hs j hg m n p v hv
  have hWeighted : (2 * l^(7/8 : ℝ))^p * ‖y‖ ≤
      (C * l^(3/4 : ℝ))^p * ‖v‖ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hSize _) (norm_nonneg _)).trans
      (hW.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hRate _) (norm_nonneg _)))
  change ‖y‖ ≤ _
  rw [inv_mul_eq_div]
  apply (le_div_iff₀ (pow_pos hl₀ _)).mpr
  apply le_of_mul_le_mul_left _ (pow_pos (by positivity : 0 < 2 * l^(7/8 : ℝ)) p)
  calc
    _ = ((2 * l^(7/8 : ℝ))^p * ‖y‖) * l^q := by ring
    _ ≤ ((C * l^(3/4 : ℝ))^p * ‖v‖) * l^q :=
      mul_le_mul_of_nonneg_right hWeighted (by positivity)
    _ = ((C * l^(3/4 : ℝ))^p * l^q) * ‖v‖ := by ring
    _ ≤ (2 * l^(7/8 : ℝ))^p * ‖v‖ :=
      mul_le_mul_of_nonneg_right hPower (norm_nonneg _)

end QG.Scalar.Dynamics.Radiation
