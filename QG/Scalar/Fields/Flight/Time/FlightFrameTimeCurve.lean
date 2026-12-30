import QG.Scalar.Geometry.Dirichlet.Buffers
import QG.Scalar.Geometry.Dirichlet.Descent
import QG.Scalar.Geometry.Dirichlet.Fourier
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Interpolation of rapidly small labels by a smooth energy curve. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry

set_option autoImplicit false

open scoped ContDiff

theorem flight_frame_time_curve (c : Constants) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ ∀ w : ℕ → Label,
      (∀ n : ℕ, ∀ m ≤ n, xNorm m (energyData c (w n)) ≤ ε n) →
        ∃ u : ℝ → Label, TangentBuffer.SmoothFamily (fun t => energyData c (u t)) univ ∧
          ∀ n : ℕ, ∃ t ∈ Icc (0:ℝ) 4, u t = w n := by
  classical
  let φ : ContDiffBump (3 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
  let scale (n : ℕ) : ℝ := 2^n
  let pulse (n : ℕ) (t : ℝ) : ℝ := φ (scale n * t)
  have hScalePos (n : ℕ) : 0 < scale n := by dsimp only [scale]; positivity
  have hScaleOne (n : ℕ) : 1 ≤ scale n := one_le_pow₀ (by norm_num)
  have hSupport {n : ℕ} {t : ℝ} (ht : pulse n t ≠ 0) :
      2 < scale n * t ∧ scale n * t < 4 := by
    have h : scale n * t ∈ Function.support (φ : ℝ → ℝ) := ht
    rw [φ.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at h
    change -(1 : ℝ) < scale n * t - 3 ∧ scale n * t - 3 < 1 at h
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hTimePos {n : ℕ} {t : ℝ} (ht : pulse n t ≠ 0) : 0 < t :=
    (mul_pos_iff_of_pos_left (hScalePos n)).mp (zero_lt_two.trans (hSupport ht).1)
  have hSeparated {i j : ℕ} {t : ℝ} (hij : i < j)
      (hi : pulse i t ≠ 0) (hj : pulse j t ≠ 0) : False := by
    have hPow : scale (i+1) ≤ scale j :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hij)
    have hMul := mul_le_mul_of_nonneg_right hPow (hTimePos hi).le
    have hNext : scale (i+1) = scale i * 2 := pow_succ 2 i
    rw [hNext] at hMul
    linarith only [(hSupport hi).1, (hSupport hj).2, hMul]
  have hUnique {i j : ℕ} {t : ℝ} (hi : pulse i t ≠ 0) (hj : pulse j t ≠ 0) : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · exact (hSeparated h hi hj).elim
    · exact h
    · exact (hSeparated h hj hi).elim
  have hPulseSmooth (n : ℕ) : ContDiff ℝ ∞ (pulse n) :=
    φ.contDiff.comp (contDiff_const.mul contDiff_id)
  have hPulseCompact (n : ℕ) : HasCompactSupport (pulse n) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 4))
    intro t ht
    have hPos := (hTimePos ht).le
    exact ⟨hPos, (le_mul_of_one_le_left hPos (hScaleOne n)).trans (hSupport ht).2.le⟩
  choose M hM hBound using fun n => (hPulseCompact n).exists_bound_iteratedFDeriv (hPulseSmooth n) n
  let eps (n : ℕ) : ℝ := (1/2 : ℝ)^(n*n+n) / (1 + M n)
  have hDenom (n : ℕ) : 0 < 1 + M n := add_pos_of_pos_of_nonneg zero_lt_one (hM n)
  have hBudget (n : ℕ) : M n * eps n ≤ (1/2 : ℝ)^n := by
    have hNumerator : (1/2 : ℝ)^(n*n+n) ≤ (1/2 : ℝ)^n := by
      rw [pow_add]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    calc
      M n * eps n = (M n / (1 + M n)) * (1/2 : ℝ)^(n*n+n) := by
        dsimp only [eps]
        ring
      _ ≤ _ := (mul_le_of_le_one_left (by positivity)
        ((div_le_one (hDenom n)).2 (le_add_of_nonneg_left zero_le_one))).trans hNumerator
  refine ⟨eps, fun n => div_pos (by positivity) (hDenom n), ?_⟩
  intro w hw
  let u (t : ℝ) : Label :=
    if h : ∃ n, pulse n t ≠ 0 then pulse h.choose t • w h.choose else 0
  refine ⟨u, ⟨fun t _ => CarrierLabels.smoothLabels c (u t), ?_⟩, ?_⟩
  · intro m
    let v (n : ℕ) := coordinates m (energyData c (w n))
    have hSeries : ContDiff ℝ ∞ (fun t => ∑' n, pulse n t • v n) := by
      apply contDiff_tsum_of_eventually (v := fun _ n : ℕ => (1/2 : ℝ)^n)
      · exact fun n => (hPulseSmooth n).smul contDiff_const
      · intro k _
        exact summable_geometric_of_norm_lt_one (x := (1/2 : ℝ)) (by norm_num)
      · intro k _
        rw [Nat.cofinite_eq_atTop]
        filter_upwards [eventually_ge_atTop (max m k)] with n hn
        intro t
        have hm : m ≤ n := (le_max_left _ _).trans hn
        have hk : k ≤ n := (le_max_right _ _).trans hn
        have hDiff : ContDiffAt ℝ k (pulse n) t := ((hPulseSmooth n).of_le (by simp)).contDiffAt
        have hv : ‖v n‖ ≤ eps n :=
          (coordinates_norm_le_xNorm (CarrierLabels.smoothLabels c (w n) m)).trans (hw n m hm)
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_smul_const hDiff, norm_smul,
          ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact (mul_le_mul (hBound n k hk t) hv (norm_nonneg _) (hM n)).trans (hBudget n)
    have hCoordinates :
        (coordinates m ∘ fun t => energyData c (u t)) = fun t => ∑' n, pulse n t • v n := by
      funext t
      by_cases h : ∃ n, pulse n t ≠ 0
      · simp only [Function.comp_apply, u, dite_eq_left h, energyData_smul,
          coordinates_smul _ (CarrierLabels.smoothLabels c (w h.choose) m), v]
        rw [tsum_eq_single h.choose]
        intro j hj
        have hZero : pulse j t = 0 := by
          by_contra hj'
          exact hj (hUnique hj' h.choose_spec)
        rw [hZero, zero_smul]
      · have hZero (n : ℕ) : pulse n t = 0 := by
          by_contra hn
          exact h ⟨n, hn⟩
        have huZero : u t = 0 := by simp only [u, dite_eq_right h]
        have hCoordZero : coordinates m (0 : Amp) = 0 := by
          simpa only [zero_smul] using
            coordinates_smul (m := m) 0 (CarrierLabels.smoothLabels c (w 0) m)
        simp only [Function.comp_apply, huZero, energyData_zero, hCoordZero,
          hZero, zero_smul, tsum_zero]
    rw [hCoordinates]
    exact hSeries.contDiffOn
  · intro n
    let t := 3 / scale n
    have ht : t ∈ Icc (0 : ℝ) 4 :=
      ⟨div_nonneg (by norm_num) (hScalePos n).le,
        (div_le_self (by norm_num) (hScaleOne n)).trans (by norm_num)⟩
    have hPulseOne : pulse n t = 1 := by
      change φ (scale n * (3 / scale n)) = 1
      rw [mul_comm, div_mul_cancel₀ _ (hScalePos n).ne']
      exact φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
    have hNonzero : pulse n t ≠ 0 := by rw [hPulseOne]; exact one_ne_zero
    have h : ∃ j, pulse j t ≠ 0 := ⟨n, hNonzero⟩
    have hIndex : h.choose = n := hUnique h.choose_spec hNonzero
    refine ⟨t, ht, ?_⟩
    simp only [u, dite_eq_left h, hIndex, hPulseOne, one_smul]

end QG.Scalar.Fields
