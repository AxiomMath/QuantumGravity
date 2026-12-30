import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedSum
import QG.Scalar.Laboratory.Newton.Shear.NewtonLabelDerivative
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialPlanckReading

/-! Local vanishing of the physical signed scalar in the inactive branch. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open QG.Scalar.Laboratory (newton_label_lower_amplitudes)

set_option autoImplicit false
set_option maxRecDepth 8192

/-- The strict separation from the upper support of the mass profile
persists along every smooth label line through an inactive centre. -/
theorem newton_inactive_value {c : Constants} {x : Realized c} {M : UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => (b j : ℝ)) ℓ C₀)
    {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f)
    (hfW : ∀ k, Amplitude (weightAmp (labelWeight k) f))
    (i : ℕ) (hFar : 2 * (c.mass*a) * scale i ≤ L * normAmp (toEnergy c f)^2)
    (g : Amp) (hg : Amplitude g) (hgW : ∀ k, Amplitude (weightAmp (labelWeight k) g)) :
    ∀ᶠ r : ℝ in 𝓝 0, QG.Scalar.Laboratory.newtonSignedValue d P (f + r • g) L i = 0 := by
  have hfEnergy := (newton_label_lower_amplitudes c hf (hfW 1)).1
  have hgEnergy := (newton_label_lower_amplitudes c hg (hgW 1)).1
  have hScale : 0 < scale i := by unfold scale; positivity
  have hMassPos : 0 < c.mass * a := mul_pos (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)) A.a_pos
  let w (k : Space3) := c.hbar * ‖k‖
  have hw : Measurable w := by unfold w; fun_prop
  have hW (k : Space3) : |w k| ≤ 1 * (c.hbar * ‖k‖) := by
    change |c.hbar * ‖k‖| ≤ 1 * (c.hbar * ‖k‖)
    rw [abs_of_nonneg (mul_nonneg c.quantum.le (norm_nonneg k)), one_mul]
  have hReading : Continuous (fun t : ℝ => newtonReading (f + t • g) L (scale i) w) :=
    (trialPlanckReading 0 hfEnergy hgEnergy hL hScale zero_le_one hw hW).continuous
  have hCentre : (7/4) * (c.mass*a) < L / scale i * normAmp (toEnergy c f)^2 := by
    simp only [div_mul_eq_mul_div]
    rw [lt_div_iff₀ hScale]
    nlinarith only [hFar, mul_pos hMassPos hScale]
  have hAtZero : (7/4) * (c.mass*a) < newtonReading (f + (0 : ℝ) • g) L (scale i) w := by
    simpa only [zero_smul, add_zero, w, newton_reading_energy hfEnergy hL] using hCentre
  filter_upwards [continuousAt_const.eventually_lt hReading.continuousAt hAtZero] with t ht
  have hEnergy : Amplitude (toEnergy c (f + t • g)) := by
    rw [trialPlanckEnergyLine]
    exact amplitude_add hfEnergy (line_valid hgEnergy t)
  have hAbove : (7/4) * (c.mass*a) < L / scale i * normAmp (toEnergy c (f + t • g))^2 := by
    simpa only [w, newton_reading_energy hEnergy hL] using ht
  have hMass : movingOrderedWaitTaylorMassProfile c a
      (L / scale i * normAmp (toEnergy c (f + t • g))^2) = 0 := by
    by_contra hn
    exact (not_lt_of_ge hAbove.le) (movingOrderedWaitTaylorMassProfile_support c A.a_pos hn).2
  rw [QG.Scalar.Laboratory.newtonSignedValue, newtonDyadValue]
  by_cases hi : m ≤ i
  · rw [dite_eq_left hi, newtonGramTerm, newtonGramValue, hMass, zero_mul]
    simp
  · rw [dite_eq_right hi]

end QG.Scalar.Fields
