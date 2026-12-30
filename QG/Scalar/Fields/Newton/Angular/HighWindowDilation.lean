import QG.Scalar.Fields.Newton.Angular.HighCutDilation
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
import QG.Scalar.Measurements.Area.Exterior.ScreenQuartic

/-! Dilation of the physical window, inverse Fourier wave and centre mass. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Geometry (dilatedEnergy)
open Canonical.BH.RegularFlow (coordinates)
open Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open Boson.TensorTests (screenCoordinate)
open QG.Scalar.Measurements.Area.Exterior (screenCoordinate_positiveRescale)
open private trialFourierScale from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier
open private intensity localDensity from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- The momentum change of variables preserves screened localization when the
position window and the two momentum tapers are changed together. -/
theorem high_localized_wave_dilation (η θ θ' : Space3 → ℝ) (A : ℝ)
    {s : ℝ} (hs : 0 < s) (b : Space3) (y : Amp) :
    trialLocalizedWave (fun u => η (A⁻¹ • u)) θ θ' b (dilatedEnergy s y) =
      dilatedEnergy s
        (trialLocalizedWave (fun u => η ((A / s)⁻¹ • u))
          (fun k => θ (s⁻¹ • k)) (fun k => θ' (s⁻¹ • k)) (s⁻¹ • b) y) := by
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hKernel (p k : Space3) :
      trialWindowKernel (fun u => η (A⁻¹ • u)) b p k =
        (s : ℂ) ^ 3 * trialWindowKernel (fun u => η ((A / s)⁻¹ • u))
          (s⁻¹ • b) (s • p) (s • k) := by
    let f (u : Space3) : ℂ :=
      (η ((A / s)⁻¹ • (u - s⁻¹ • b)) : ℂ) * cis ⟪u, s • k - s • p⟫_ℝ
    have hWidth (u : Space3) : (A / s)⁻¹ • (s⁻¹ • u) = A⁻¹ • u := by
      rw [inv_div, div_eq_mul_inv, smul_smul, mul_comm s A⁻¹, mul_assoc,
        mul_inv_cancel₀ hs.ne', mul_one]
    have hInput : (fun u : Space3 => (η (A⁻¹ • (u - b)) : ℂ) * cis ⟪u, k - p⟫_ℝ) =
        fun u => f (s⁻¹ • u) := by
      funext u
      simp only [f, ← smul_sub, hWidth, real_inner_smul_left, real_inner_smul_right,
        ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    unfold trialWindowKernel
    change (trialFourierScale : ℂ)^2 *
      (∫ u : Space3, (η (A⁻¹ • (u - b)) : ℂ) * cis ⟪u, k - p⟫_ℝ) =
      (s : ℂ)^3 * ((trialFourierScale : ℂ)^2 * ∫ u, f u)
    rw [hInput, Measure.integral_comp_inv_smul_of_nonneg volume f hs.le, finrank_euclideanSpace_fin,
      Complex.real_smul, Complex.ofReal_pow]
    ring
  funext p a
  simp only [trialLocalizedWave, dilatedEnergy, inv_smul_smul₀ hs.ne',
    screenCoordinate_positiveRescale _ _ hs, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  let f (k : Space3) : ℂ :=
    trialWindowKernel (fun u => η ((A / s)⁻¹ • u)) (s⁻¹ • b) (s • p) k *
      ((θ (s⁻¹ • k) : ℂ) * y k d)
  have hInput : (fun k : Space3 => trialWindowKernel (fun u => η (A⁻¹ • u)) b p k *
      ((θ k : ℂ) * ((s : ℂ)^2 * y (s • k) d))) = fun k => (s : ℂ)^5 * f (s • k) := by
    funext k
    simp only [f, hKernel, inv_smul_smul₀ hs.ne']
    ring
  rw [hInput, integral_const_mul, Measure.integral_comp_smul_of_nonneg volume f s (hR := hs.le),
    finrank_euclideanSpace_fin, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
  change (θ' p : ℂ) * screenCoordinate d p a * ((s : ℂ)^5 * (((s : ℂ)^3)⁻¹ * ∫ k, f k)) =
    (s : ℂ)^2 * ((θ' p : ℂ) * screenCoordinate d p a * ∫ k, f k)
  field_simp [hsC]

variable {η θ θ' : Space3 → ℝ} {A R R' s : ℝ}
    (L : TrialEinsteinCenterOperators η θ θ' A R)
    (U : TrialEinsteinCenterOperators η
      (fun k => θ (s⁻¹ • k)) (fun k => θ' (s⁻¹ • k)) (A / s) R')

/-- The operators on the strong phase inherit the physical localization identity. -/
theorem high_center_localize_dilation (hs : 0 < s) (b : Space3) (x : ↥freeSpace) :
    L.localize b (newtonPhaseDilation hs x) =
      newtonPhaseDilation hs (U.localize (s⁻¹ • b) x) := by
  obtain ⟨y, hy, hxy⟩ := freeSpace_realize x.property
  rw [← (Subtype.ext hxy : trialStrongPoint hy = x), newtonPhaseDilation_apply]
  obtain ⟨hl, he, _⟩ := L.localize_apply b (dilatedEnergy_X_of_pos hs hy).1
  obtain ⟨hu, hU, _⟩ := U.localize_apply (s⁻¹ • b) hy
  rw [← he, ← hU, newtonPhaseDilation_apply]
  exact Subtype.ext (congrArg (coordinates 2) (high_localized_wave_dilation η θ θ' A hs b y))

/-- Inverse Fourier evaluation contributes the reciprocal spatial scale. -/
theorem high_center_wave_dilation (hs : 0 < s) (b : Space3) (x : ↥freeSpace) :
    L.wave b (newtonPhaseDilation hs x) = s⁻¹ • U.wave (s⁻¹ • b) x := by
  obtain ⟨y, hy, hxy⟩ := freeSpace_realize x.property
  rw [← (Subtype.ext hxy : trialStrongPoint hy = x), newtonPhaseDilation_apply]
  apply PiLp.ext
  intro d
  change (L.wave b (trialStrongPoint (dilatedEnergy_X_of_pos hs hy).1)).ofLp d =
    s⁻¹ • (U.wave (s⁻¹ • b) (trialStrongPoint hy)).ofLp d
  rw [L.wave_apply, U.wave_apply]
  let f (k : Space3) : ℂ := cis ⟪s⁻¹ • b, k⟫_ℝ * ((θ (s⁻¹ • k) : ℂ) * y k d)
  have hInput : (fun k : Space3 => cis ⟪b, k⟫_ℝ * ((θ k : ℂ) * dilatedEnergy s y k d)) =
      fun k => (s : ℂ)^2 * f (s • k) := by
    funext k
    simp only [f, dilatedEnergy, inv_smul_smul₀ hs.ne', real_inner_smul_left,
      real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
    ring
  rw [hInput, integral_const_mul, Measure.integral_comp_smul_of_nonneg volume f s (hR := hs.le),
    finrank_euclideanSpace_fin, Complex.real_smul, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_inv, Complex.ofReal_pow]
  change (trialFourierScale : ℂ) * ((s : ℂ)^2 * (((s : ℂ)^3)⁻¹ * ∫ k, f k)) =
    (s : ℂ)⁻¹ * ((trialFourierScale : ℂ) * ∫ k, f k)
  field_simp [Complex.ofReal_ne_zero.mpr hs.ne']

/-- The density and wave intensity factors cancel pointwise. The centre
mass therefore scales by the three-dimensional volume Jacobian. -/
theorem high_center_mass_dilation (c : Constants) (hs : 1 ≤ s) (N : ℕ) (β : ℝ)
    (x : ↥freeSpace) :
    trialEinsteinCenterMass L c N β (newtonPhaseDilation (zero_lt_one.trans_le hs) x) =
      s ^ 3 * trialEinsteinCenterMass U c N β x := by
  have hs₀ := zero_lt_one.trans_le hs
  let f := trialEinsteinCenterIntegrand U c N β x
  have hIntegrand (b : Space3) :
      trialEinsteinCenterIntegrand L c N β (newtonPhaseDilation hs₀ x) b = f (s⁻¹ • b) := by
    unfold f trialEinsteinCenterIntegrand intensity localDensity
    rw [high_center_localize_dilation L U hs₀, high_density_dilation c hs,
      high_center_wave_dilation L U hs₀, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs₀.le)]
    field_simp [hs₀.ne']
  change (∫ b, trialEinsteinCenterIntegrand L c N β (newtonPhaseDilation hs₀ x) b) =
    s ^ 3 * ∫ b, f b
  rw [funext hIntegrand, Measure.integral_comp_inv_smul_of_nonneg volume f hs₀.le,
    finrank_euclideanSpace_fin, smul_eq_mul]

end QG.Scalar.Fields
