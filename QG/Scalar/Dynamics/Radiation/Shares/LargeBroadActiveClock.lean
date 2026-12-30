import QG.Scalar.Dynamics.Radiation.Shares.BroadHighSteps
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadDensity

/-! The zeroth energy norm determines whether the incident clock can be
small along the full sequence. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open Canonical.RadialDelay (Windows)
open QG.Scalar.Geometry (xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open private broad_amplitude_of_smooth from QG.Scalar.Dynamics.Radiation.Shares.LargeBroadDensity
open private window_weight_pair from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
open private amp_density_integral from QG.Scalar.Fields.Returns.Closing.RareReturnSingleRate

set_option autoImplicit false

/-- The first energy norm squared is bounded by the zeroth and second norms. -/
theorem broad_xNorm_one_sq_le {y : Amp} (hy : SmoothEnergy y) :
    (xNorm 1 y)^2 ≤ normAmp y * xNorm 2 y := by
  have hWeight : weightAmp (fun k => bracket k ^ 2) y = xWeight 2 y := by
    funext k
    exact Complex.coe_smul _ _
  have hPair : (xNorm 1 y)^2 = (pairAmp y (xWeight 2 y)).re := by
    rw [← hWeight, window_weight_pair, xNorm, ← amp_density_integral (hy 1)]
    apply integral_congr_ae
    filter_upwards with k
    simp only [xWeight, weightedAmp, pow_one, ScalarModel.sq, Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg (show 0 ≤ bracket k from Real.sqrt_nonneg _), mul_pow, Finset.mul_sum]
  rw [hPair]
  exact (Complex.re_le_norm _).trans (pair_bound (broad_amplitude_of_smooth hy) (hy 2))

/-- A vanishing zeroth norm times the stage controls the low-clock test
through the uniform second-norm bound at entry. -/
theorem broad_low_of_inactive {c : Constants} {W : Windows} {L b : ℕ → ℝ} {x : ℕ → Amp}
    (hs : SmallSignal L b) (hx : BroadEntry c L b x)
    (ht : Tendsto (fun n =>
      xNorm 0 (toEnergy c (x n))^2 * (1+(W.stage ((L n)^5):ℝ))^2) atTop (𝓝 0)) :
    BroadLowClock c W L x := by
  let y (n : ℕ) := toEnergy c (x n)
  let s (n : ℕ) : ℝ := 1 + (W.stage ((L n)^5) : ℝ)
  have hs₀ (n : ℕ) : 0 ≤ s n := add_nonneg zero_le_one (Nat.cast_nonneg _)
  have hb : Tendsto b atTop (𝓝 0) := hs.2.mono_right nhdsWithin_le_nhds
  have hy := (hx.labels hs.1 hb W).1
  obtain ⟨M, _, hBound⟩ := hy.bounded
  have hRoot : Tendsto (fun n => Real.sqrt ((xNorm 0 (y n))^2 * (s n)^2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp ht
  have hProduct : Tendsto (fun n => xNorm 0 (y n) * s n) atTop (𝓝 0) := by
    refine hRoot.congr fun n => ?_
    rw [← mul_pow, Real.sqrt_sq (mul_nonneg (xNorm_nonneg 0 (y n)) (hs₀ n))]
  have hUpper : Tendsto (fun n => M 2 * (xNorm 0 (y n) * s n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hProduct.const_mul (M 2)
  change Tendsto (fun n => xNorm 1 (y n)^2 * s n) atTop (𝓝 0)
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (sq_nonneg _) (hs₀ n))
    ?_ hUpper
  filter_upwards [hy.smooth, hBound] with n hn hBound
  have hInterp := broad_xNorm_one_sq_le hn.1
  rw [← xNorm_zero_eq_normAmp] at hInterp
  calc
    _ ≤ (xNorm 0 (y n) * M 2) * s n :=
      mul_le_mul_of_nonneg_right
        (hInterp.trans (mul_le_mul_of_nonneg_left (hBound 2) (xNorm_nonneg 0 (y n)))) (hs₀ n)
    _ = _ := by ring

/-- If the low-clock test fails, a strict subsequence has a uniform
positive lower bound on the scaled zeroth energy norm squared. -/
theorem broad_clock_extract {c : Constants} {L b : ℕ → ℝ} {x : ℕ → Amp}
    (hs : SmallSignal L b) (hx : BroadEntry c L b x) (W : Windows) :
    BroadLowClock c W L x ∨ ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ ε > (0:ℝ), ∀ n,
      ε ≤ xNorm 0 (toEnergy c (x (φ n)))^2 * (1+(W.stage ((L (φ n))^5):ℝ))^2 := by
  by_cases hLow : BroadLowClock c W L x
  · exact Or.inl hLow
  right
  let clock (n : ℕ) := xNorm 0 (toEnergy c (x n))^2 * (1+(W.stage ((L n)^5):ℝ))^2
  have hNonneg (n : ℕ) : 0 ≤ clock n := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hFreq : ∃ ε > (0:ℝ), ∃ᶠ n in atTop, ε ≤ clock n := by
    by_contra hNo
    apply hLow
    apply broad_low_of_inactive hs hx
    change Tendsto clock atTop (𝓝 0)
    refine tendsto_order.2 ⟨fun ε hε => Eventually.of_forall fun n => hε.trans_le (hNonneg n), ?_⟩
    intro ε hε
    exact (not_frequently.mp fun hFrequent => hNo ⟨ε, hε, hFrequent⟩).mono
      fun _ hn => lt_of_not_ge hn
  obtain ⟨ε, hε, hFreq⟩ := hFreq
  obtain ⟨φ, hφ, hLower⟩ := extraction_of_frequently_atTop hFreq
  exact ⟨φ, hφ, ε, hε, hLower⟩

end QG.Scalar.Dynamics.Radiation
