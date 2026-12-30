import QG.Scalar.Geometry.Flow.AmplitudeCurve
import QG.Scalar.Geometry.Flow.Composition
import QG.Scalar.Geometry.Dirichlet.SpectralLoad
import QG.Scalar.Geometry.Normalization.WeakSlope

/-! The cutoff norm is bounded by splitting the smooth input at the same weight. -/

open Filter MeasureTheory QG.ScalarModel QG.Boson

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open QG.Scalar.Geometry (lower_X weighted_amplitude_of_X)
open QG.Scalar.Geometry.Dirichlet (x_sub)
open private xWeight_zero_eq from QG.Scalar.Geometry.Flow.AmplitudeCurve
open private norm_congr from QG.Scalar.Geometry.Flow.Composition
open private weightedAmp_X from QG.Scalar.Geometry.Dirichlet.SpectralLoad

theorem stationVary_cutoff {C : ℝ} (hC : 0 ≤ C) (T : Amp → Amp)
    (hT : ∀ v, SmoothEnergy v → X 2 (T v) ∧ normAmp (T v) ≤ C * normAmp v ∧
      xNorm 2 (T v) ≤ C * xNorm 2 v)
    (hSub : ∀ v u, SmoothEnergy v → SmoothEnergy u → T (v-u) =ᵐ[volume] T v - T u)
    {v : Amp} (hv : SmoothEnergy v) {t : ℝ} (ht : 0 < t) :
    let w := fun p : Space3 => min 1 (ScalarModel.bracket p ^ 2 / t^2)
    normAmp (weightedAmp (T v) w) ≤ (2*C) * normAmp (weightedAmp v w) := by
  intro w
  let v₁ := weightedAmp v w
  let q (p : Space3) := max 0 (t^2 - ScalarModel.bracket p^2)
  have ht₂ : 0 < t^2 := pow_pos ht 2
  have hWMeas : Measurable w := by dsimp only [w, ScalarModel.bracket]; fun_prop
  have hQMeas : Measurable q := by dsimp only [q, ScalarModel.bracket]; fun_prop
  have hWNonneg (p : Space3) : 0 ≤ w p := le_min zero_le_one (div_nonneg (sq_nonneg _) ht₂.le)
  have hWZero (p : Space3) : |w p| ≤ 1 := (abs_of_nonneg (hWNonneg p)).trans_le (min_le_left _ _)
  have hWTwo (p : Space3) : |w p| ≤ (t^2)⁻¹ * ScalarModel.bracket p^2 := by
    rw [abs_of_nonneg (hWNonneg p), ← div_eq_inv_mul]
    exact min_le_right _ _
  have hQBound (p : Space3) : |q p| ≤ t^2 := by
    rw [abs_of_nonneg (le_max_left 0 _)]
    exact max_le ht₂.le (sub_le_self _ (sq_nonneg _))
  have hAtZero {u : Amp} (hu : X 0 u) {m : Space3 → ℝ} (hm : Measurable m)
      {A : ℝ} (hA : ∀ p, |m p| ≤ A) :
      Amplitude (weightedAmp u m) ∧ normAmp (weightedAmp u m) ≤ A * normAmp u := by
    simpa only [xNorm, xWeight_zero_eq] using
      weighted_amplitude_of_X hu hm (fun p => by simpa only [pow_zero, mul_one] using hA p)
  have hV₁ : SmoothEnergy v₁ := fun m => weightedAmp_X (hv m) hWMeas hWZero
  have hRest : SmoothEnergy (v-v₁) := fun m => x_sub (hv m) (hV₁ m)
  have hPoint (p : Space3) : ScalarModel.bracket p^2 * (1-w p) = q p * w p := by
    by_cases hp : ScalarModel.bracket p^2 ≤ t^2
    · have hRatio := (div_le_one ht₂).mpr hp
      simp only [w, q, min_eq_right hRatio, max_eq_right (sub_nonneg.mpr hp)]
      field_simp
    · have hp' := le_of_not_ge hp
      have hRatio : 1 ≤ ScalarModel.bracket p^2 / t^2 := by
        rwa [le_div_iff₀ ht₂, one_mul]
      simp only [w, q, min_eq_left hRatio, max_eq_left (sub_nonpos.mpr hp'), sub_self, mul_zero, zero_mul]
  have hRestWeight : xWeight 2 (v-v₁) = weightedAmp v₁ q := by
    funext p
    change (ScalarModel.bracket p)^2 • (v p - w p • v p) = q p • (w p • v p)
    have hDiff : v p - w p • v p = (1-w p) • v p := by rw [sub_smul, one_smul]
    rw [hDiff, smul_smul, smul_smul, hPoint]
  have hRestCost : xNorm 2 (v-v₁) ≤ t^2 * normAmp v₁ := by
    rw [xNorm, hRestWeight]
    exact (hAtZero (hV₁ 0) hQMeas hQBound).2
  obtain ⟨hMainX, hMainNorm, _⟩ := hT v₁ hV₁
  obtain ⟨hRestX, _, hRestNorm⟩ := hT (v-v₁) hRest
  obtain ⟨hMainAmp, hMainBound⟩ :=
    hAtZero (lower_X (Nat.zero_le _) hMainX).1 hWMeas hWZero
  obtain ⟨hRestAmp, hRestBound⟩ := weighted_amplitude_of_X hRestX hWMeas hWTwo
  have hImageRest : normAmp (weightedAmp (T (v-v₁)) w) ≤ C * normAmp v₁ := by
    calc
      _ ≤ (t^2)⁻¹ * xNorm 2 (T (v-v₁)) := hRestBound
      _ ≤ (t^2)⁻¹ * (C * (t^2 * normAmp v₁)) :=
        mul_le_mul_of_nonneg_left
          (hRestNorm.trans (mul_le_mul_of_nonneg_left hRestCost hC)) (inv_nonneg.mpr ht₂.le)
      _ = _ := by field_simp
  have hSplit : weightedAmp (T v) w =ᵐ[volume]
      weightedAmp (T (v-v₁)) w + weightedAmp (T v₁) w := by
    filter_upwards [hSub v v₁ hv hV₁] with p hp
    change w p • T v p = w p • T (v-v₁) p + w p • T v₁ p
    rw [← smul_add, hp, Pi.sub_apply, sub_add_cancel]
  change normAmp (weightedAmp (T v) w) ≤ (2*C) * normAmp v₁
  rw [norm_congr hSplit, ← ampLp_norm (amplitude_add hRestAmp hMainAmp), ampLp_add hRestAmp hMainAmp]
  refine (norm_add_le _ _).trans ?_
  rw [ampLp_norm hRestAmp, ampLp_norm hMainAmp, two_mul, add_mul]
  exact add_le_add hImageRest (hMainBound.trans (by simpa only [one_mul] using hMainNorm))

end QG.Scalar.Measurements.Stations
