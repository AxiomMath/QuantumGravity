import QG.Scalar.Measurements.Stations.Waves.StationWaveSwitch
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integration by parts for a switch paired with a real Hilbert-space probe. -/

open Set MeasureTheory
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- A compactly supported switch of unit integral recovers the pairing
that is constant on its support. -/
theorem stationWaveSwitchPair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a l : ℝ} (ha : a < l) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ Ioo a l) (hOne : (∫ s in a..l, g s) = 1)
    {U : ℕ → ℝ → E} {Z V : ℝ → E} (hU : ∀ j ≤ 1, ContinuousOn (U j) (Icc a l))
    (hZ : ContinuousOn Z (Icc a l)) (hV : ContinuousOn V (Icc a l))
    (hd : ∀ s ∈ Icc a l, HasDerivAt (U 0) (U 1 s) s)
    (he : ∀ s ∈ Icc a l, HasDerivAt Z (V s) s) {w : ℝ}
    (hw : ∀ s ∈ tsupport g, ⟪Z s, U 1 s⟫_ℝ - ⟪V s, U 0 s⟫_ℝ = w) :
    (∫ s in a..l, ⟪Z s, stationWaveSwitch g U s⟫_ℝ) = w := by
  let F (s : ℝ) := g s * ⟪Z s, U 0 s⟫_ℝ
  let D (s : ℝ) := deriv g s * ⟪Z s, U 0 s⟫_ℝ +
    g s * (⟪Z s, U 1 s⟫_ℝ + ⟪V s, U 0 s⟫_ℝ)
  have hg' : Continuous (deriv g) := (hg.deriv' (n := ∞)).continuous
  have hD : IntervalIntegrable D volume a l :=
    ContinuousOn.intervalIntegrable_of_Icc ha.le
      ((hg'.continuousOn.mul (hZ.inner (𝕜 := ℝ) (hU 0 zero_le_one))).add
        (hg.continuous.continuousOn.mul
          ((hZ.inner (𝕜 := ℝ) (hU 1 le_rfl)).add (hV.inner (𝕜 := ℝ) (hU 0 zero_le_one)))))
  have hDeriv (s : ℝ) (hsI : s ∈ Icc a l) : HasDerivAt F (D s) s :=
    ((hg.differentiable (by simp) s).hasDerivAt).fun_mul ((he s hsI).inner ℝ (hd s hsI))
  have hga : g a = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl a) (hs h).1)
  have hgl : g l = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl l) (hs h).2)
  have hFTC : (∫ s in a..l, D s) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hsI => hDeriv s (uIcc_of_le ha.le ▸ hsI)) hD]
    simp [F, hga, hgl]
  have hgw : IntervalIntegrable (fun s => g s * w) volume a l :=
    (hg.continuous.mul continuous_const).intervalIntegrable _ _
  calc
    (∫ s in a..l, ⟪Z s, stationWaveSwitch g U s⟫_ℝ) =
        ∫ s in a..l, D s + g s * w := by
      apply intervalIntegral.integral_congr
      intro s _
      have hpair : g s * (⟪Z s, U 1 s⟫_ℝ - ⟪V s, U 0 s⟫_ℝ) = g s * w := by
        by_cases h : s ∈ tsupport g
        · rw [hw s h]
        · simp only [image_eq_zero_of_notMem_tsupport h, zero_mul]
      change ⟪Z s, stationWaveSwitch g U s⟫_ℝ = D s + g s * w
      rw [← hpair]
      simp only [stationWaveSwitch, inner_add_right, real_inner_smul_right, D]
      ring
    _ = w := by
      rw [intervalIntegral.integral_add hD hgw, hFTC, intervalIntegral.integral_mul_const,
        hOne, zero_add, one_mul]

end QG.Scalar.Measurements.Stations
