import QG.Scalar.Fields.Newton.Spin.NewtonShellDilation
import QG.Scalar.Fields.Newton.Activation.NewtonSoftReadings

/-! The soft activation readings agree in the original and shell frames. -/

noncomputable section

open scoped ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering
open Canonical.CellRegion (Profiles omega)
open Canonical.RadialDelay (legEnergy)

set_option autoImplicit false

private theorem trial_soft_leg_scale (c : Constants) (F : Profiles) (j : ℕ) {r : ℝ}
    (hr : 0 < r) (i : Fin 7) (k : Space3) :
    newtonActivationLeg c F j r (fun _ => 0) i (r⁻¹ • k) =
      r⁻¹ * newtonActivationLeg c F j 1 (fun _ => 0) i k := by
  have hNorm : ‖r⁻¹ • k‖ = r⁻¹ * ‖k‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le]
  have hFrequency : omega c r (r⁻¹ • k) = omega c 1 k := by
    simp only [omega, hNorm, one_mul]
    field_simp
  have hEnergy : legEnergy c (r⁻¹ • k) = r⁻¹ * legEnergy c k := by
    simp only [legEnergy, hNorm]
    ring
  have hDirection : unitDirection (r⁻¹ • k) = unitDirection k := by
    unfold unitDirection
    rw [hNorm, mul_inv, smul_smul]
    congr 1
    rw [mul_comm _ ‖k‖⁻¹, mul_assoc, inv_inv, mul_inv_cancel₀ hr.ne', mul_one]
  refine Fin.cases ?_ (fun i => ?_) i
  · have hZero (ρ : ℝ) (u : Space3) :
        newtonActivationLeg c F j ρ (fun _ => 0) 0 u = 0 := by
      change legEnergy c u * ((1 + (omega c ρ u)^2)^2 * (0 : ℝ)^2) = 0
      simp
    rw [hZero, hZero, mul_zero]
  · have hLeg (ρ : ℝ) (u : Space3) :
        newtonActivationLeg c F j ρ (fun _ => 0) i.succ u =
          legEnergy c u * newtonSoftWeights F j (omega c ρ u) u i := by
      fin_cases i <;> rfl
    rw [hLeg, hLeg, hFrequency, hEnergy]
    simp only [newtonSoftWeights, hDirection, mul_assoc]

theorem broad_trial_reading_pull {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (f : Amp)
    {w₁ wᵣ : Space3 → ℝ} (hLeg : ∀ k, wᵣ (r⁻¹ • k) = r⁻¹ * w₁ k) :
    newtonReading (newtonShellLabel f l r) 1 1 w₁ = newtonReading f l r wᵣ := by
  let s := l / r
  let v := newtonPulledWeight 1 1 w₁
  let W := newtonPulledWeight l r wᵣ
  have hs : 0 < s := div_pos hl hr
  have hWeight (k : Space3) : W (s • k) = s^2 * v k := by
    have hArg : l⁻¹ • (s • k) = r⁻¹ • k := by
      rw [smul_smul]
      congr 1
      dsimp only [s]
      field_simp
    simp only [v, W, newtonPulledWeight, one_pow, inv_one, one_smul, div_one, one_mul, hArg, hLeg]
    dsimp only [s]
    field_simp
  have hWeighted : weightAmp v (s • dilate s f) =
      (s : ℂ)⁻¹ • dilate s (weightAmp W f) := by
    funext k t
    simp only [weightAmp, dilate, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
      hWeight, Complex.ofReal_mul, Complex.ofReal_pow]
    field_simp [Complex.ofReal_ne_zero.mpr hs.ne']
  change (pairAmp (s • dilate s f) (weightAmp v (s • dilate s f))).re =
    (pairAmp f (weightAmp W f)).re
  rw [hWeighted, ← Complex.coe_smul s (dilate s f), pair_smul_left, pair_smul_right,
    dilate_pair hs, Complex.conj_ofReal, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne'), one_mul]

/-- Pulling back the activation multiplier and moving the displacement
to the shell frame give the same quadratic reading. -/
theorem broad_trial_soft_scale (c : Constants) (F : Profiles) (j : ℕ) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (f : Amp) (i : Fin 7) :
    newtonReading (newtonShellLabel f l r) 1 1 (newtonActivationLeg c F j 1 (fun _ => 0) i) =
      newtonReading f l r (newtonActivationLeg c F j r (fun _ => 0) i) :=
  broad_trial_reading_pull hl hr f (trial_soft_leg_scale c F j hr i)

end QG.Scalar.Dynamics.Radiation
