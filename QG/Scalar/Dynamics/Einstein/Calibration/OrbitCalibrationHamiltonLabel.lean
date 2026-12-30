import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationDualTest
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationMomentWeights
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedLabel

/-! The physical label of a real screen differential, in the units of
the amplitude Hamiltonian equation. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false

local notation "E" => (screenSpace : Type)

/-- The label is normalized for the first variation paired by minus twice
the imaginary part of the label pairing. -/
def orbitHamiltonLabel (c : Constants) (F : E →L[ℝ] ℝ) : Amp :=
  (Complex.I / 2 : ℂ) • toEnergy c (orbitRiesz F)

/-- Applying the energy-to-amplitude map to the Hamiltonian velocity
gives the same label divided by the signed quantum scale. -/
theorem orbit_hamilton_label_velocity (c : Constants) (F : E →L[ℝ] ℝ) :
    toAmp c ((-Complex.I / 2 : ℂ) • weightAmp (fun p => ‖p‖) (orbitRiesz F)) =
      (-1 / c.hbar : ℝ) • orbitHamiltonLabel c F := by
  funext p a
  let r := Real.sqrt (c.hbar * ‖p‖)
  have hCoeff : r⁻¹ * ‖p‖ = c.hbar⁻¹ * r := by
    by_cases hp : p = 0
    · simp [hp, r]
    have hPos : 0 < c.hbar * ‖p‖ := mul_pos c.quantum (norm_pos_iff.mpr hp)
    have hr : r ≠ 0 := (Real.sqrt_pos.mpr hPos).ne'
    apply mul_right_cancel₀ hr
    calc
      _ = ‖p‖ := by rw [mul_comm r⁻¹, mul_assoc, inv_mul_cancel₀ hr, mul_one]
      _ = _ := by
        dsimp only [r]
        rw [mul_assoc, Real.mul_self_sqrt hPos.le, ← mul_assoc,
          inv_mul_cancel₀ c.quantum.ne', one_mul]
  have hCoeffC : ((r⁻¹ : ℝ) : ℂ) * (‖p‖ : ℂ) = ((c.hbar⁻¹ : ℝ) : ℂ) * (r : ℂ) := by
    exact_mod_cast hCoeff
  change ((r⁻¹ : ℝ) : ℂ) * ((-Complex.I / 2) * ((‖p‖ : ℂ) * orbitRiesz F p a)) =
    ((-1 / c.hbar : ℝ) : ℂ) * ((Complex.I / 2) * ((r : ℂ) * orbitRiesz F p a))
  calc
    _ = (-Complex.I / 2) * (((r⁻¹ : ℝ) : ℂ) * (‖p‖ : ℂ)) * orbitRiesz F p a := by ring
    _ = _ := by rw [hCoeffC, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_inv]; ring

/-- Validity of the energy velocity controls the single square-root
weight required by the label. -/
theorem orbit_hamilton_label_valid (c : Constants) (F : E →L[ℝ] ℝ)
    (hY : Amplitude ((-Complex.I / 2 : ℂ) • weightAmp (fun p => ‖p‖) (orbitRiesz F))) :
    Amplitude (orbitHamiltonLabel c F) := by
  let z := orbitRiesz F
  have hz : Amplitude z := orbit_riesz_valid F
  have hRad : Amplitude (weightAmp (fun p => ‖p‖) z) := by
    have h := amplitude_smul (2 * Complex.I) hY
    rw [smul_smul, show (2 * Complex.I) * (-Complex.I / 2) = 1 by
      calc
        _ = -(Complex.I * Complex.I) := by ring
        _ = _ := by rw [Complex.I_mul_I, neg_neg], one_smul] at h
    exact h
  have hAdd : weightAmp (fun p => 1 + ‖p‖) z = z + weightAmp (fun p => ‖p‖) z := by
    funext p
    simp only [weightAmp, Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul, Pi.add_apply]
  have hWeight (p : Space3) :
      |Real.sqrt (c.hbar * ‖p‖)| ≤ Real.sqrt c.hbar * |1 + ‖p‖| := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity : 0 ≤ 1 + ‖p‖),
      Real.sqrt_mul c.quantum.le]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg p, sq_nonneg ‖p‖]⟩
  have hMeas : Measurable (fun p : Space3 => Real.sqrt (c.hbar * ‖p‖)) := by fun_prop
  have h := weightAmp_budget hz hMeas (hAdd.symm ▸ amplitude_add hz hRad)
    (Real.sqrt_nonneg _) hWeight
  exact amplitude_smul _ h.1

/-- The imaginary label pairing gives the real differential on the
energy representative of the test. -/
theorem orbit_hamilton_label_pair (c : Constants) (F : E →L[ℝ] ℝ) {h : Amp}
    (hE : Amplitude (toEnergy c h)) :
    -2 * (pairAmp (orbitHamiltonLabel c F) h).im = F (orbitPoint hE) := by
  have hHalf : orbitHamiltonLabel c F = ((1/2 : ℝ) : ℂ) • QG.Scalar.Laboratory.newtonSignedLabel c (orbitRiesz F) := by
    rw [orbitHamiltonLabel, QG.Scalar.Laboratory.newtonSignedLabel, smul_smul]
    congr 1
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have hPair := QG.Scalar.Laboratory.newton_signed_label_pair c (orbitRiesz F) h
  rw [orbit_riesz_apply F hE, hHalf, pair_smul_left, Complex.conj_ofReal,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  linarith only [hPair]

end QG.Scalar.Dynamics.Einstein
