import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadArcPrices
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleInput
import QG.Scalar.Laboratory.Newton.Flow.NewtonFreeFlight

/-! The first-order free profile controls every prefix in the fixed rotating frame. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Interval

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson QG.Scalar.Laboratory QG.Scalar.Dynamics.Einstein
open QG.Scalar.Fields (freeFlight_X)
open QG.Scalar.Geometry (xNorm_add_le xNorm_eq_of_ae)

set_option autoImplicit false

theorem broad_arc_first {c : Constants} {T : ℝ} {F v G : ℕ → ℝ → Amp}
    {b A : ℕ → ℝ} {x : ℕ → Amp} {u : Amp} (hA : ∀ n, 1 ≤ A n)
    (hStart : ∀ᶠ n in atTop, F n 0 =ᵐ[volume] freeFlight T (x n))
    (hFirst : MiddleInput (fun n => A n * (b n)^2) (fun n => x n - b n • u))
    (hF : ∀ᶠ n in atTop, ∀ s, Amplitude (F n s))
    (hd : ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) T, Amplitude (v n s) ∧
      HasDerivAt (fun r => ampLp (F n r)) (ampLp (v n s)) s ∧
      toEnergy c (v n s) =ᵐ[volume] vectorField (G n s))
    (hB : ∀ m, ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) T,
      X m (G n s) ∧ xNorm m (G n s) ≤ C * (b n)^2) :
    ∀ m, ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) T,
      xNorm m (toEnergy c (F n s) - b n • freeFlight T (toEnergy c u)) ≤ C * (A n * (b n)^2) := by
  intro m
  obtain ⟨D, hD, hSize⟩ := hFirst.size (m + 1)
  obtain ⟨C, hC, hSource⟩ := hB (m + 1)
  refine ⟨3 * C * |T| + Real.sqrt c.hbar * D, by positivity, ?_⟩
  filter_upwards [hStart, hF, hd, hSize, hSource] with n hStartN hFn hDn hSizeN hSourceN s hs
  have hPrefix : uIcc (0 : ℝ) s ⊆ uIcc (0 : ℝ) T := uIcc_subset_uIcc_left hs
  have hStep := (broad_arc_prices (T := s) hFn
    (fun r hr => (hDn r (hPrefix hr)).1) (fun r hr => (hDn r (hPrefix hr)).2.1)
    (fun r hr => (hDn r (hPrefix hr)).2.2) m (fun r hr => hSourceN r (hPrefix hr))).1
  let y₀ := freeFlight T (toEnergy c (x n - b n • u))
  have hLabel := newton_energy_label c m (hFirst.valid n) (hFirst.weighted n (m + 1))
  have hy₀ : X m y₀ := freeFlight_X T hLabel.1
  have hInitial : xNorm m y₀ ≤ (Real.sqrt c.hbar * D) * (A n * (b n)^2) := by
    dsimp only [y₀]
    rw [newton_free_flight_xNorm, mul_assoc]
    exact hLabel.2.trans (mul_le_mul_of_nonneg_left hSizeN (Real.sqrt_nonneg _))
  have hAbs : |s| ≤ |T| :=
    abs_le.mpr (uIcc_subset_Icc (by simp [abs_nonneg T]) (abs_le.mp le_rfl) hs)
  have hScale : (b n)^2 ≤ A n * (b n)^2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hA n) (sq_nonneg (b n))
  have hIncrement : xNorm m (toEnergy c (F n s - F n 0)) ≤
      (3 * C * |T|) * (A n * (b n)^2) := calc
    _ ≤ (3 * (C * (b n)^2)) * |s| := hStep.2
    _ ≤ (3 * (C * (b n)^2)) * |T| := mul_le_mul_of_nonneg_left hAbs (by positivity)
    _ = (3 * C * |T|) * (b n)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hScale (by positivity)
  have hEq : toEnergy c (F n s) - b n • freeFlight T (toEnergy c u) =ᵐ[volume]
      toEnergy c (F n s - F n 0) + y₀ := by
    filter_upwards [hStartN] with k hk
    funext i
    simp only [y₀, toEnergy, weightedAmp, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Complex.real_smul, freeFlight, congrFun hk i]
    ring
  rw [xNorm_eq_of_ae m hEq, add_mul]
  exact (xNorm_add_le hStep.1 hy₀).trans (add_le_add hIncrement hInitial)

end QG.Scalar.Dynamics.Radiation
