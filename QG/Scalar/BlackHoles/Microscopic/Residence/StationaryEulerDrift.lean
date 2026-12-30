import Mathlib.Analysis.ODE.DiscreteGronwall

/-! Finite stopped-path comparison for the main-list drift. The
cumulative centered noise enters at its maximal prefix size. -/

noncomputable section

namespace QG.Scalar.Microscopic

/-- Uniform Euler comparison for the original scalar mass coordinate
up to a fixed stopped visit. The reference and reached drift are
compared only along the two specified paths. The defect may contain
both discretization error and conditional-mean discrepancy. -/
theorem massEuler_error_le_of_cumulative
    (N : ℕ) (mass reference martingale defect : ℕ → ℝ) (drift : ℝ → ℝ)
    {step slope noise bias : ℝ} (hstep : 0 ≤ step) (hslope : 0 ≤ slope)
    (hnoise : 0 ≤ noise) (hbias : 0 ≤ bias) (hz : martingale 0 = 0)
    (hnoise_le : ∀ i ≤ N, |martingale i| ≤ noise)
    (hbias_le : ∀ i < N, |defect i| ≤ bias)
    (hlip : ∀ i < N, |drift (mass i) - drift (reference i)| ≤ slope * |mass i - reference i|)
    (hupdate : ∀ i < N, mass (i+1) - reference (i+1) =
      mass i - reference i + step * (drift (mass i) - drift (reference i)) +
        (martingale (i+1) - martingale i) + defect i) :
    ∀ i ≤ N, |mass i - reference i| ≤
      (|mass 0 - reference 0| + (N : ℝ) * (step * slope * noise + bias)) *
        Real.exp ((N : ℝ) * (step * slope)) + noise := by
  let err (i : ℕ) := mass i - reference i
  let stable (i : ℕ) := |err (min i N) - martingale (min i N)|
  let a := step * slope
  let b := a * noise + bias
  have ha : 0 ≤ a := mul_nonneg hstep hslope
  have hb : 0 ≤ b := add_nonneg (mul_nonneg ha hnoise) hbias
  have hrec (i : ℕ) : stable (i + 1) ≤ (1 + a) * stable i + b := by
    by_cases hi : i < N
    · have hmin : min i N = i := min_eq_left hi.le
      have hnext : min (i + 1) N = i + 1 := min_eq_left (Nat.succ_le_of_lt hi)
      have he : err (i + 1) - martingale (i + 1) =
          (err i - martingale i) + step * (drift (mass i) - drift (reference i)) + defect i := by
        dsimp [err]
        rw [hupdate i hi]
        ring
      have hs : |err i| ≤ stable i + noise := by
        have h := abs_add_le (err i - martingale i) (martingale i)
        rw [sub_add_cancel] at h
        refine h.trans (add_le_add ?_ (hnoise_le i hi.le))
        simp [stable, hmin]
      change |err (min (i + 1) N) - martingale (min (i + 1) N)| ≤ _
      rw [hnext, he]
      calc
        _ ≤ |err i - martingale i| +
            |step * (drift (mass i) - drift (reference i))| + |defect i| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ stable i + step * (slope * (stable i + noise)) + bias := by
          rw [abs_mul, abs_of_nonneg hstep]
          have hstableEq : |err i - martingale i| = stable i := by simp [stable, hmin]
          rw [hstableEq]
          exact add_le_add (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left ((hlip i hi).trans (mul_le_mul_of_nonneg_left hs hslope)) hstep))
            (hbias_le i hi)
        _ = _ := by dsimp [a, b]; ring
    · have hm : min i N = N := min_eq_right (le_of_not_gt hi)
      have hs : min (i + 1) N = N := min_eq_right (by omega)
      have he : stable (i+1) = stable i := by simp only [stable, hs, hm]
      rw [he]
      have hh := mul_nonneg ha (abs_nonneg (err (min i N) - martingale (min i N)))
      change 0 ≤ a * stable i at hh
      linarith only [hh, hb]
  intro i hi
  have hG := discrete_gronwall (n₀ := 0) (u := stable) (c := fun _ => a) (b := fun _ => b)
    (abs_nonneg _) (fun j _ => hrec j) (fun _ _ => ha) (fun _ _ => hb) (Nat.zero_le i)
  simp only [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul] at hG
  have hstable : stable i ≤ (|mass 0 - reference 0| + (N : ℝ) * b) * Real.exp ((N : ℝ) * a) := by
    have hcast : (i : ℝ) ≤ N := Nat.cast_le.mpr hi
    rw [show stable 0 = |mass 0 - reference 0| by simp [stable, err, hz]] at hG
    exact hG.trans (mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcast hb))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcast ha)) (Real.exp_nonneg _)
      (add_nonneg (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hb)))
  have h := abs_add_le (err i - martingale i) (martingale i)
  rw [sub_add_cancel] at h
  have hi' : |err i - martingale i| = stable i := by simp [stable, min_eq_left hi]
  rw [hi'] at h
  exact h.trans (add_le_add hstable (hnoise_le i hi))

/-- If the finite reference has crossed the lower edge by strictly
more than the Euler budget, a retained main-list path cannot have
all of its visits above the edge. -/
theorem main_crossing_of_massEuler_bound (N : ℕ) (mass reference : ℕ → ℝ)
    {edge error : ℝ} (hbound : |mass N - reference N| ≤ error)
    (hcross : reference N + error < edge) :
    ∃ i ≤ N, mass i < edge :=
  ⟨N, le_rfl, by linarith only [le_abs_self (mass N - reference N), hbound, hcross]⟩

end QG.Scalar.Microscopic
