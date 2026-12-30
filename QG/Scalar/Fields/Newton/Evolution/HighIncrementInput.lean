import QG.Scalar.Fields.Newton.Evolution.HighForcedWeight
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedVelocity
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleInput

/-! Weighted physical label bounds for increments from free flight. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory
open QG.Scalar.Geometry (xNorm_eq_of_ae)
open QG.Scalar.Dynamics.Einstein (MiddleInput)
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private toAmp_sub_eq from QG.Scalar.Geometry.Flow.TangentAmplitude
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private weighted_free_flight from QG.Scalar.Fields.Newton.Evolution.HighForcedWeight

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The first label norm and every fixed energy norm of the free-flight
error give the same quadratic allowance at each fixed label order. -/
theorem high_increment_input (c : Constants) {b t : ℕ → ℝ} {x y : ℕ → Amp}
    (hx : MiddleInput b x) (hy : ∀ n, Amplitude (toAmp c (y n)))
    (hw : ∀ n m, Amplitude (weightAmp (labelWeight m) (toAmp c (y n))))
    (h₁ : ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop,
      normAmp (weightAmp (labelWeight 1)
        (toAmp c (y n - freeFlight (t n) (toEnergy c (x n))))) ≤ C * (b n)^2)
    (hE : ∀ m, ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop,
      xNorm m (y n - freeFlight (t n) (toEnergy c (x n))) ≤ C * (b n)^2) :
    MiddleInput (fun n => (b n)^2) (fun n => toAmp c (y n) - freeFlight (t n) (x n)) := by
  let e (n : ℕ) := y n - freeFlight (t n) (toEnergy c (x n))
  let g (n : ℕ) := toAmp c (y n) - freeFlight (t n) (x n)
  have hValid (n : ℕ) : Amplitude (g n) :=
    amplitude_sub (hy n) (freeFlight_valid (t n) (hx.valid n))
  have hWeighted (n m : ℕ) : Amplitude (weightAmp (labelWeight m) (g n)) := by
    dsimp only [g]
    rw [weightAmp_sub, weighted_free_flight]
    exact amplitude_sub (hw n m) (freeFlight_valid (t n) (hx.weighted n m))
  have hLabel (n : ℕ) : toAmp c (e n) =ᵐ[volume] g n := by
    have hFlight : toAmp c (freeFlight (t n) (toEnergy c (x n))) =
        freeFlight (t n) (toAmp c (toEnergy c (x n))) := by
      funext k i
      simp only [toAmp, weightedAmp, freeFlight, Pi.smul_apply, Complex.real_smul]
      exact mul_left_comm _ _ _
    have hRound : freeFlight (t n) (toAmp c (toEnergy c (x n))) =ᵐ[volume]
        freeFlight (t n) (x n) :=
      (toAmp_toEnergy c (x n)).mono fun k hk => by
        funext i
        simp only [freeFlight, hk]
    dsimp only [e]
    rw [toAmp_sub_eq, hFlight]
    exact EventuallyEq.rfl.sub hRound
  have hWeightEq (n m : ℕ) : weightAmp (labelWeight m) (toAmp c (e n)) =ᵐ[volume]
      weightAmp (labelWeight m) (g n) :=
    (hLabel n).mono fun k hk => by simp only [weightAmp, hk]
  have hAmp (n : ℕ) : Amplitude (toAmp c (e n)) := (amplitude_congr (hLabel n)).mpr (hValid n)
  have hWeight (n m : ℕ) : Amplitude (weightAmp (labelWeight m) (toAmp c (e n))) :=
    (amplitude_congr (hWeightEq n m)).mpr (hWeighted n m)
  refine ⟨hValid, hWeighted, ?_⟩
  intro m
  obtain ⟨C₁, hC₁, hFirst⟩ := h₁
  obtain ⟨Cₑ, hCₑ, hEnergy⟩ := hE m
  let P : ℝ := 2^m
  let Q : ℝ := 2^(m + 1) / Real.sqrt c.hbar
  have hP : 0 ≤ P := by positivity
  have hQ : 0 ≤ Q := by positivity
  refine ⟨P * C₁ + Q * Cₑ, add_nonneg (mul_nonneg hP hC₁) (mul_nonneg hQ hCₑ), ?_⟩
  filter_upwards [hFirst, hEnergy] with n hFirstN hEnergyN
  have hZeroN := (newton_lower_label (Nat.zero_le 1) (hAmp n) (hWeight n 1)).2.trans hFirstN
  have hEnergyX := (newton_energy_label c m (hAmp n) (hWeight n (m + 1))).1
  have hEnergyBound : xNorm m (toEnergy c (toAmp c (e n))) ≤ Cₑ * (b n)^2 :=
    (xNorm_eq_of_ae m (toEnergy_toAmp c (e n))).trans_le hEnergyN
  calc
    _ = normAmp (weightAmp (labelWeight m) (toAmp c (e n))) :=
      (normAmp_congr (hWeightEq n m)).symm
    _ ≤ P * normAmp (weightAmp (labelWeight 0) (toAmp c (e n))) +
        Q * xNorm m (toEnergy c (toAmp c (e n))) :=
      newton_label_norm_le_of_energy c m (hWeight n 0) (hWeight n m) hEnergyX
    _ ≤ P * (C₁ * (b n)^2) + Q * (Cₑ * (b n)^2) :=
      add_le_add (mul_le_mul_of_nonneg_left hZeroN hP) (mul_le_mul_of_nonneg_left hEnergyBound hQ)
    _ = _ := by ring

end QG.Scalar.Fields
