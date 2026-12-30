import QG.Scalar.Fields.Newton.Profiles.NewtonFittedWeight
import QG.Scalar.Fields.Slices.SliceProbeEnergy
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel
import QG.Scalar.Dynamics.Einstein.Opening.OpeningRotation

/-! Weighted opening labels before and after the middle rotation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields QG.Geometry
open QG.Scalar.Laboratory (newton_energy_label)
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private labelWeight_nonneg labelWeight_ge_one from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- A label sequence with all fixed weighted norms bounded by the opening strength. -/
structure MiddleInput (b : ℕ → ℝ) (x : ℕ → Amp) : Prop where
  valid : ∀ n, Amplitude (x n)
  weighted : ∀ n m, Amplitude (weightAmp (labelWeight m) (x n))
  size : ∀ m, ∃ D ≥ (0:ℝ), ∀ᶠ n in atTop, normAmp (weightAmp (labelWeight m) (x n)) ≤ D*b n

variable {c : Constants}

/-- The incident label and the quadratic comoving drift give the linear
strength bound for the exact fitted shear center. -/
theorem middle_shear (A : Shear c) {m : ℕ} (z : Fin m → Label)
    {L b : ℕ → ℝ} {u : ℕ → Label} (hp : ∀ n, 0 < L n) (hb : Tendsto b atTop (𝓝 0))
    (hu : ∀ n, u n ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u n) = 1 ∧ 0 < b n) :
    MiddleInput b (fun n => responseLargeKickCenterLabel A (hp n) (amplitude c.hbar (b n • u n))) := by
  let f (n : ℕ) := amplitude c.hbar (b n • u n)
  have hf (n : ℕ) : Amplitude (f n) := amplitude_valid c.quantum _
  have hfW (n j : ℕ) : Amplitude (weightAmp (labelWeight j) (f n)) :=
    weighted_amplitude_valid j c.quantum _
  have hValid (n : ℕ) := newtonFittedCenter_amplitudes A (hp n) (hf n) (hfW n)
  refine ⟨fun n => (hValid n).1, fun n => (hValid n).2.2.1, ?_⟩
  intro j
  obtain ⟨K, hK, hCenter⟩ := newtonFittedCenter_weighted A j
  obtain ⟨M, hM, hPrice⟩ := opening_unit_weights c z j
  obtain ⟨N, hN, hHigher⟩ := opening_unit_weights c z (j+2)
  refine ⟨M + K*N^2, by positivity, ?_⟩
  filter_upwards [hb.eventually_lt_const zero_lt_one] with n hb₁
  obtain ⟨hSpan, hUnit, hb₀⟩ := hu n
  have hSquare : (b n)^2 ≤ b n := by
    nlinarith only [mul_nonneg hb₀.le (sub_nonneg.mpr hb₁.le)]
  calc
    _ ≤ normAmp (weightAmp (labelWeight j) (f n)) +
        K * normAmp (weightAmp (labelWeight (j+2)) (f n))^2 :=
      (hCenter (hp n) (hf n) (hfW n j) (hfW n (j+2))).2
    _ ≤ M*b n + K*(N*b n)^2 := add_le_add (hPrice (u n) hSpan hUnit (b n) hb₀)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (hHigher (u n) hSpan hUnit (b n) hb₀) 2) hK)
    _ = M*b n + (K*N^2)*(b n)^2 := by ring
    _ ≤ M*b n + (K*N^2)*b n := add_le_add le_rfl (mul_le_mul_of_nonneg_left hSquare (by positivity))
    _ = _ := by ring

/-- A vanishing weighted difference from the sheared label gives the
opening rotation in energy coordinates. -/
theorem MiddleInput.rotation {A : Shear c} {L b : ℕ → ℝ} {u : ℕ → Label}
    {hp : ∀ n, 0 < L n} {x : ℕ → Amp} (hx : MiddleInput b x)
    (hClose : ∀ j, ∀ δ > (0:ℝ), ∀ᶠ n in atTop,
      normAmp (weightAmp (labelWeight j)
        (x n - responseLargeKickCenterLabel A (hp n) (amplitude c.hbar (b n • u n)))) ≤ δ*b n) :
    OpeningRotation A hp b u (fun n => toEnergy c (x n)) := by
  let g (n : ℕ) := responseLargeKickCenterLabel A (hp n) (amplitude c.hbar (b n • u n))
  have hg (n : ℕ) := newtonFittedCenter_amplitudes A (hp n)
    (amplitude_valid c.quantum (b n • u n)) (fun j => weighted_amplitude_valid j c.quantum _)
  have hDiff (n : ℕ) : Amplitude (x n - g n) := amplitude_sub (hx.valid n) (hg n).1
  have hDiffW (n j : ℕ) : Amplitude (weightAmp (labelWeight j) (x n - g n)) := by
    rw [weightAmp_sub]
    exact amplitude_sub (hx.weighted n j) ((hg n).2.2.1 j)
  have hAe (n : ℕ) := toAmp_toEnergy c (x n)
  refine ⟨fun n j => (newton_energy_label c j (hx.valid n) (hx.weighted n (j+1))).1,
    fun n => (amplitude_congr (hAe n)).mpr (hx.valid n), ?_, ?_⟩
  · intro j δ hδ
    have hRoot := Real.sqrt_pos.2 c.quantum
    filter_upwards [hClose (j+1) (δ / Real.sqrt c.hbar) (div_pos hδ hRoot)] with n hn
    have hSub : toEnergy c (x n - g n) = toEnergy c (x n) - toEnergy c (g n) := by
      funext k
      exact smul_sub _ _ _
    change xNorm j (toEnergy c (x n) - toEnergy c (g n)) ≤ _
    rw [← hSub]
    calc
      _ ≤ Real.sqrt c.hbar * normAmp (weightAmp (labelWeight (j+1)) (x n - g n)) :=
        (newton_energy_label c j (hDiff n) (hDiffW n (j+1))).2
      _ ≤ Real.sqrt c.hbar * ((δ / Real.sqrt c.hbar) * b n) := mul_le_mul_of_nonneg_left hn hRoot.le
      _ = _ := by field_simp [hRoot.ne']
  · refine ⟨1, zero_le_one, ?_⟩
    filter_upwards [hClose 0 1 zero_lt_one] with n hn
    have hBare : normAmp (x n - g n) ≤ normAmp (weightAmp (labelWeight 0) (x n - g n)) := by
      apply normAmp_le_of_component_le (hDiff n) (hDiffW n 0)
      intro k i
      simp only [weightAmp, Pi.smul_apply, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (labelWeight_nonneg 0 k)]
      exact le_mul_of_one_le_left (norm_nonneg _) (labelWeight_ge_one 0 k)
    change normAmp (toAmp c (toEnergy c (x n)) - g n) ≤ _
    rw [normAmp_congr ((hAe n).sub EventuallyEq.rfl)]
    exact hBare.trans hn

end QG.Scalar.Dynamics.Einstein
