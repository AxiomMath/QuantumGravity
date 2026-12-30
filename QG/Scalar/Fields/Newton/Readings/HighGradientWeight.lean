import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
import QG.Scalar.Laboratory.InstalledNewton
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedLabel

/-! Weighted gradient bounds and the signed label of the energy gradient. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private weightAmp_budget labelWeight_nonneg from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private inverse_sqrt_le_label_weight from QG.Scalar.Laboratory.InstalledNewton

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

/-- The label weight pays for the polynomial energy norm and the
inverse square root of the frequency. -/
theorem high_gradient_weight (c : Constants) (m : ℕ) {D : Amp}
    (hD : Amplitude D) (hW : Amplitude (weightAmp (labelWeight m) D)) :
    let g := (-Complex.I) • toAmp c D
    X m g ∧ xNorm m g ≤ (Real.sqrt c.hbar)⁻¹ * normAmp (weightAmp (labelWeight m) D) := by
  intro g
  let a := (Real.sqrt c.hbar)⁻¹
  let w (k : Space3) := bracket k ^ m * (Real.sqrt (c.hbar * ‖k‖))⁻¹
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hw : Measurable w := by unfold w bracket; fun_prop
  have hDom (k : Space3) : |w k| ≤ a * |labelWeight m k| := by
    have hb : bracket k ≤ 1 + ‖k‖ := by
      unfold bracket
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg k]⟩
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg (1 + ‖k‖ ^ 2)) hb m
    rw [abs_of_nonneg (by unfold w bracket; positivity), abs_of_nonneg (labelWeight_nonneg m k)]
    dsimp only [w, a]
    rw [Real.sqrt_mul c.quantum.le, mul_inv, mul_left_comm (bracket k ^ m)]
    apply mul_le_mul_of_nonneg_left _ ha
    rw [labelWeight]
    exact mul_le_mul hpow (inverse_sqrt_le_label_weight k) (by positivity) (by positivity)
  obtain ⟨hA, hN⟩ := weightAmp_budget hD hw hW ha hDom
  have hWeight : xWeight m g = (-Complex.I) • weightAmp w D := by
    funext k
    change bracket k ^ m • ((-Complex.I) • ((Real.sqrt (c.hbar * ‖k‖))⁻¹ • D k)) =
      (-Complex.I) • (w k • D k)
    rw [smul_comm (bracket k ^ m) (-Complex.I), smul_smul]
  have hRot : Amplitude ((-Complex.I) • weightAmp w D) := amplitude_smul _ hA
  rw [X, xNorm, hWeight]
  refine ⟨hRot, ?_⟩
  rwa [← ampLp_norm hRot, ampLp_smul _ hA, norm_smul, norm_neg, Complex.norm_I, one_mul,
    ampLp_norm hA]

/-- Taking the signed label recovers the given direction almost everywhere. -/
theorem high_gradient_label (c : Constants) (D : Amp) :
    QG.Scalar.Laboratory.newtonSignedLabel c ((-Complex.I) • toAmp c D) =ᵐ[volume] D := by
  filter_upwards [toEnergy_toAmp c D] with k hk
  change Complex.I • (Real.sqrt (c.hbar * ‖k‖) • ((-Complex.I) • toAmp c D k)) = D k
  rw [smul_comm (Real.sqrt (c.hbar * ‖k‖)) (-Complex.I), smul_smul, mul_neg,
    Complex.I_mul_I, neg_neg, one_smul]
  exact hk

end QG.Scalar.Fields
