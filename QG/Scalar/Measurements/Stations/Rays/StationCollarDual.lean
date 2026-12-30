import QG.Scalar.Measurements.Stations.Rays.StationCutAnnular
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitModes

/-! A dual collar bound in the lower energy norm. -/

noncomputable section

open QG.ScalarModel QG.Boson

namespace QG.Scalar.Measurements.Stations

open private pair_toEnergy_left from QG.Scalar.Laboratory.Newton.Probes.NewtonHitModes

set_option autoImplicit false

theorem stationCollarDual (c : Constants) {M : ℝ} {V : Type} [Norm V]
    (v : V → Amp) (B : Amp → V → ℝ) (X : V → Prop)
    (h : ∀ z, X z → Amplitude (toEnergy c (v z)) ∧
      normAmp (toEnergy c (v z)) ≤ M * ‖z‖ ∧
      ∀ f, Annular f → B f z = -2 * (pairAmp f (v z)).im) :
    ∀ f, Annular f → ∀ z, X z → |B (toEnergy c f) z| ≤ 2*M * ‖z‖ * normAmp f := by
  intro f hf z hz
  obtain ⟨hv, hNorm, hRead⟩ := h z hz
  rw [hRead _ (stationAnnularEnergy c hf), pair_toEnergy_left, abs_mul, abs_neg,
    abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
  calc
    _ ≤ 2 * ‖pairAmp f (toEnergy c (v z))‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by norm_num)
    _ ≤ 2 * (normAmp f * normAmp (toEnergy c (v z))) :=
      mul_le_mul_of_nonneg_left (pair_bound hf.1 hv) (by norm_num)
    _ ≤ 2 * (normAmp f * (M * ‖z‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNorm (Real.sqrt_nonneg _)) (by norm_num)
    _ = _ := by ring

theorem stationCollarPrice {V W : Type} [NormedAddCommGroup V] [NormedAddCommGroup W]
    {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) {v : V} {z : W} (hv : ‖v‖^2 ≤ K * ‖z‖^2)
    {n : ℝ} (hn : 0 ≤ n) {r : ℝ} (hr : |r| ≤ 2*M * ‖v‖ * n) :
    |r| ≤ 2*(M*Real.sqrt K) * ‖z‖ * n := by
  have hNorm : ‖v‖ ≤ Real.sqrt K * ‖z‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hK]
    exact hv
  calc
    |r| ≤ 2*M * ‖v‖ * n := hr
    _ ≤ 2*M * (Real.sqrt K * ‖z‖) * n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNorm (by positivity)) hn
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
