import QG.Scalar.Fields.Newton.Activation.NewtonActivationValue
import QG.Scalar.Fields.Newton.Activation.NewtonSymbolPlateau
import QG.Scalar.Fields.Newton.Activation.NewtonStrictCone
import QG.Scalar.Fields.Newton.Activation.NewtonSoftReadingLimit
import QG.Scalar.Fields.Newton.Activation.NewtonStrongReading
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinRoundedWitness

/-! Eventual unit activation along a convergent sequence on the active mass support. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.CellRegion Canonical.RadialDelay
  QG.Scalar.Geometry.Dirichlet
open private energy_annuli_density_norm from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli

set_option autoImplicit false

theorem newton_activation_plateau {c : Constants} {M : UpperMesh} (d : Design c M)
    (F : Profiles) {a : ℝ} (ha : 0 < a) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {L : ℕ → ℝ} (hL : ∀ n, 0 < L n) {s : ℝ} (hs : 0 < s)
    (hRatio : Tendsto (fun n => L n / scale (i n)) atTop (𝓝 s))
    {f : ℕ → Amp} (hX : ∀ n, X 2 (toEnergy c (f n)))
    (hSmall : ∀ n, xNorm 2 (toEnergy c (f n)) ≤
      Real.sqrt (c.mass * a) / (4 * (1 + c.length ^ 2)))
    (hMass : ∀ n, movingOrderedWaitTaylorMassProfile c a
      (L n / scale (i n) * normAmp (toEnergy c (f n)) ^ 2) ≠ 0)
    {y : Amp} (hy : Amplitude y) (hpy : 0 < normAmp y)
    (hY : Tendsto (fun n => normAmp (toEnergy c (f n) - y)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      newtonActivationValue d F a (i n) (trialOrderedExteriorTaper d.windows (i n)) (f n) (L n) = 1 := by
  let r (n : ℕ) := scale (i n)
  let j (n : ℕ) := d.windows.stage (r n)
  let ζ (n : ℕ) := trialOrderedExteriorTaper d.windows (i n)
  let p (n : ℕ) (t : Fin 7) :=
    newtonReading (f n) (L n) (r n) (newtonActivationLeg c F (j n) (r n) (ζ n) t)
  let u := s / c.mass * normAmp y ^ 2
  let v (k : Fin 3) := s / c.mass * ∫ z : Space3, unitDirection z k * ScalarModel.sq y z
  have hr : ∀ n, 0 < r n := fun n => by unfold r scale; positivity
  have hj : Tendsto j atTop atTop :=
    d.windows.unbounded.comp ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp hi)
  have hE (n : ℕ) : Amplitude (toEnergy c (f n)) := (amplitude_norm_of_X (hX n)).1
  have hAmp := (ampLp_tendsto hE hy).mpr hY
  have hNorm : Tendsto (fun n => normAmp (toEnergy c (f n))) atTop (𝓝 (normAmp y)) := by
    simpa only [ampLp_norm (hE _), ampLp_norm hy] using hAmp.norm
  have hLower : (5 / 8 : ℝ) * (c.mass * a) ≤ s * normAmp y ^ 2 :=
    ge_of_tendsto (hRatio.mul (hNorm.pow 2)) (Eventually.of_forall fun n =>
      (movingOrderedWaitTaylorMassProfile_support c ha (hMass n)).1.le)
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hu : a / 4 < u := by
    change a / 4 < s / c.mass * normAmp y ^ 2
    rw [div_mul_eq_mul_div]
    refine (show a / 4 < (5 / 8 : ℝ) * a by linarith).trans_le ((le_div_iff₀ hm).mpr ?_)
    calc
      _ = (5 / 8 : ℝ) * (c.mass * a) := by ring
      _ ≤ _ := hLower
  have hCone : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < u ^ 2 := by
    have hc := mul_lt_mul_of_pos_left (newton_strict_cone hy hpy) (sq_pos_of_pos (div_pos hs hm))
    simpa only [u, v, mul_pow, ← mul_add] using hc
  have hStrong : ∀ᶠ n in atTop, p n 0 ≤ 25 * a := by
    apply Eventually.of_forall
    intro n
    apply newton_strong_reading ha (hL n) (hr n) (hX n) (hSmall n) (hMass n) F (j n) (ζ := ζ n)
    intro w
    change |trialPrimeTheta (j n) w| ≤ 1
    rw [abs_of_nonneg (trialPrimeTheta_range (j n) w).1]
    exact (trialPrimeTheta_range (j n) w).2
  have hSoft := newton_soft_reading_limit c F hj hL hr hs hRatio ζ hE hy hY
  have h₁ : Tendsto (fun n => p n 1) atTop (𝓝 u) := by
    have hOne := hSoft 0
    change Tendsto (fun n => p n 1) atTop (𝓝 (s / c.mass * ∫ k : Space3, 1 * ScalarModel.sq y k)) at hOne
    simpa only [one_mul, energy_annuli_density_norm y hy, u] using hOne
  have h₂ : Tendsto (fun n => p n 2) atTop (𝓝 u) := by
    have hTwo := hSoft 1
    change Tendsto (fun n => p n 2) atTop (𝓝 (s / c.mass * ∫ k : Space3, 1 * ScalarModel.sq y k)) at hTwo
    simpa only [one_mul, energy_annuli_density_norm y hy, u] using hTwo
  have h₃ : Tendsto (fun n => p n 3) atTop (𝓝 u) := by
    have hThree := hSoft 2
    change Tendsto (fun n => p n 3) atTop (𝓝 (s / c.mass * ∫ k : Space3, 1 * ScalarModel.sq y k)) at hThree
    simpa only [one_mul, energy_annuli_density_norm y hy, u] using hThree
  change ∀ᶠ n in atTop, newtonActivationSymbol a (F.epsilon (j n)) (p n) = 1
  exact newton_symbol_plateau ha hu (fun n => F.epsilon_pos (j n)) (F.epsilon_limit.comp hj)
    hStrong h₁ h₂ h₃ (show Tendsto (fun n => p n 4) atTop (𝓝 (v 0)) from hSoft 3)
    (show Tendsto (fun n => p n 5) atTop (𝓝 (v 1)) from hSoft 4)
    (show Tendsto (fun n => p n 6) atTop (𝓝 (v 2)) from hSoft 5) hCone

end QG.Scalar.Fields
