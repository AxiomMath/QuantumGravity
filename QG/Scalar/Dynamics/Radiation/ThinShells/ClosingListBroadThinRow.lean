import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedSum
import QG.Scalar.Fields.Newton.Readings.NewtonReadings

/-! On phase curves the signed row differentiates only through its two copies. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay QG.Spectral
open QG.Scalar.Laboratory
open Canonical.CellRegion (scale)
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick
open private window_weight_pair from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh} {a C₀ : ℝ} {m : ℕ}
    {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M) {A : CellRegion.Data x d.windows a m}
    (P : EinsteinStages A (fun j => b j) ℓ C₀)

theorem broad_thin_row {L : ℝ} (hL : 0 < L) {i : ℕ} (hi : m ≤ i)
    (hs : 1 ≤ L / scale i) {g : ℝ → Amp} (hAbs : ∀ t k p, ‖g t k p‖ = ‖g 0 k p‖)
    {D : ℝ} (hD : 0 ≤ D) :
    let j := d.windows.stage (scale i)
    let W := P.words ⟨j,(P.onset i hi).choose⟩
    let z := fun q => newtonOrderedCenter c A.profiles j q (scale i) (trialOrderedHeight (b j)) (g 0) L
    let w := fun t => newtonDyadWick d a (fun n => b n) ℓ (g t) L i
    let U := fun q t => newtonOrderedCopyValue c a j (b j) W.saturation W.slack (z q) (w t q)
    (movingOrderedWaitTaylorMassProfile c a (L/scale i * normAmp (toEnergy c (g 0))^2) ≠ 0 →
      ∀ q : ℝ, q = 1 ∨ q = 2 → ∃ p : ℝ, HasDerivAt (U q) p 0 ∧ |p| ≤ D) →
    ∃ p : ℝ, HasDerivAt (fun t => newtonSignedValue d P (g t) L i) p 0 ∧
      |p| ≤ (2/a)^2 * (2*D) := by
  intro j W z w U h
  have hNorm (t : ℝ) : normAmp (toEnergy c (g t)) = normAmp (toEnergy c (g 0)) := by
    simp only [normAmp, pairAmp, Complex.conj_mul', toEnergy, weightedAmp, Pi.smul_apply,
      norm_smul, hAbs t]
  have hRead (t r : ℝ) (weight : Space3 → ℝ) :
      newtonReading (g t) L r weight = newtonReading (g 0) L r weight := by
    simp only [newtonReading, window_weight_pair, ScalarModel.sq, hAbs t]
  have hExterior (t : ℝ) :
      newtonGramValue d A (g t) L i = newtonGramValue d A (g 0) L i := by
    simp only [newtonGramValue, hNorm t, newtonActivationValue, hRead t]
  let coefficient := scale i / L * newtonGramValue d A (g 0) L i ^ 2
  let sine := (1 / 7 : ℝ) * trialOrderedSineSymbol a (z 1) ^ 2
  have hRow : (fun t => newtonSignedValue d P (g t) L i) =
      fun t => coefficient * (U 1 t + sine * (U 1 t - U 2 t)) := by
    funext t
    simp only [newtonSignedValue, newtonDyadValue, dite_eq_left hi, newtonGramTerm, hExterior t,
      newtonGramSoftValue, newtonOrderedCenter, hRead t, coefficient, sine, U, w, z, W, j]
  have hr : 0 < scale i := by unfold scale; positivity
  have hCoefficientNonneg : 0 ≤ coefficient := mul_nonneg (div_pos hr hL).le (sq_nonneg _)
  rw [hRow]
  by_cases hMass :
      movingOrderedWaitTaylorMassProfile c a (L / scale i * normAmp (toEnergy c (g 0)) ^ 2) ≠ 0
  · have hAct :
        |newtonActivationValue d A.profiles a i (trialOrderedExteriorTaper d.windows i) (g 0) L| ≤ 1 :=
      abs_newtonActivationSymbol_le a (A.profiles.epsilon j) (fun l =>
        newtonReading (g 0) L (scale i)
          (newtonActivationLeg c A.profiles j (scale i) (trialOrderedExteriorTaper d.windows i) l))
    have hOuter : |newtonGramValue d A (g 0) L i| ≤ 2 / a := by
      rw [newtonGramValue, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hAct).trans
        (movingOrderedWaitTaylorMassProfile_bound c A.a_pos _)
    have hRatio : scale i / L ≤ 1 :=
      (div_le_one hL).mpr (by simpa only [one_mul] using (le_div_iff₀ hr).mp hs)
    have hCoefficient : coefficient ≤ (2 / a) ^ 2 := by
      dsimp only [coefficient]
      refine (mul_le_of_le_one_left (sq_nonneg _) hRatio).trans ?_
      rw [← sq_abs (newtonGramValue d A (g 0) L i)]
      exact pow_le_pow_left₀ (abs_nonneg _) hOuter 2
    obtain ⟨p₁, hp₁, hp₁D⟩ := h hMass 1 (Or.inl rfl)
    obtain ⟨p₂, hp₂, hp₂D⟩ := h hMass 2 (Or.inr rfl)
    have hSineNonneg : 0 ≤ sine := by dsimp only [sine]; positivity
    have hSine : sine ≤ 1 / 7 := by
      dsimp only [sine]
      rw [← sq_abs (trialOrderedSineSymbol a (z 1))]
      exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _))
    have hDiff : |p₁ - p₂| ≤ D + D := by
      have hTriangle : |p₁ - p₂| ≤ |p₁| + |p₂| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le p₁ (-p₂)
      exact hTriangle.trans (add_le_add hp₁D hp₂D)
    let p := p₁ + sine * (p₁ - p₂)
    have hMiddle : |p| ≤ 2 * D := by
      dsimp only [p]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hSineNonneg]
      exact (add_le_add hp₁D (mul_le_mul hSine hDiff (abs_nonneg _) (by norm_num))).trans
        (by linarith only [hD])
    have hMiddleDeriv : HasDerivAt (fun t => U 1 t + sine * (U 1 t - U 2 t)) p 0 :=
      hp₁.fun_add ((hp₁.fun_sub hp₂).const_mul sine)
    refine ⟨coefficient * p, hMiddleDeriv.const_mul coefficient, ?_⟩
    rw [abs_mul, abs_of_nonneg hCoefficientNonneg]
    exact mul_le_mul hCoefficient hMiddle (abs_nonneg _) (sq_nonneg _)
  · have hZero : newtonGramValue d A (g 0) L i = 0 := by
      simp only [newtonGramValue, not_ne_iff.mp hMass, zero_mul]
    have hCoefficient : coefficient = 0 := by simp [coefficient, hZero]
    rw [hCoefficient]
    exact ⟨0, by simpa only [zero_mul] using hasDerivAt_const (0 : ℝ) (0 : ℝ),
      by rw [abs_zero]; positivity⟩

end QG.Scalar.Dynamics.Radiation
