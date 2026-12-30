import QG.Scalar.Geometry.Normalization.Vacuum
import QG.Scalar.Laboratory.Communication.Controllers.JointRatio

/-! The polynomial joint weight of the differentiated oscillator label. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open QG.Scalar.Geometry (toEnergy_X_two weighted_amplitude_of_X)
open QG.Scalar.Measurements.Laboratory (jointLabelWeight)

/-- Differentiating the oscillator label cancels its inverse square root,
including at zero momentum. The remaining joint weight costs two Fourier
orders of the original energy-coordinate amplitude. -/
theorem oscillator_label (c : Constants) {y : Amp} (hy : X 2 y) :
    let g := toAmp c y
    let ω (k : Space3) := c.hbar * ‖k‖
    let q := Complex.I • weightAmp ω g
    Amplitude (weightAmp ω g) ∧ Amplitude (weightAmp (jointLabelWeight 1) q) ∧
      normAmp (weightAmp (jointLabelWeight 1) q) ≤ 2 * Real.sqrt c.hbar * xNorm 2 y := by
  intro g ω q
  let w (k : Space3) := (1 + ‖k‖) * Real.sqrt (ω k)
  have hw : Measurable w := by dsimp [w, ω]; fun_prop
  have hEnergy : weightAmp ω g = toEnergy c y := by
    funext k
    change ω k • ((Real.sqrt (ω k))⁻¹ • y k) = Real.sqrt (ω k) • y k
    rw [smul_smul, ← div_eq_mul_inv, Real.div_sqrt]
  have hWeighted : weightAmp (jointLabelWeight 1) q = Complex.I • weightedAmp y w := by
    dsimp only [q]
    rw [hEnergy]
    funext k i
    simp only [jointLabelWeight, pow_one, ω, w, weightAmp, toEnergy, weightedAmp,
      Complex.real_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  obtain ⟨hValid, hNorm⟩ := weighted_amplitude_of_X hy hw (B := 2 * Real.sqrt c.hbar) fun k => by
    have hOne : 1 ≤ bracket k := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
    have hRadius : ‖k‖ ≤ bracket k := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
    have hRoot : Real.sqrt ‖k‖ ≤ bracket k := by
      unfold bracket
      apply Real.sqrt_le_sqrt
      nlinarith [sq_nonneg (‖k‖ - 1)]
    have hLin : 1 + ‖k‖ ≤ 2 * bracket k := by linarith
    have hSqrt : Real.sqrt (ω k) ≤ Real.sqrt c.hbar * bracket k := by
      dsimp only [ω]
      rw [Real.sqrt_mul c.quantum.le]
      exact mul_le_mul_of_nonneg_left hRoot (Real.sqrt_nonneg _)
    rw [abs_of_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))]
    calc
      w k ≤ (2 * bracket k) * (Real.sqrt c.hbar * bracket k) :=
        mul_le_mul hLin hSqrt (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  rw [hEnergy, hWeighted]
  have hI := amplitude_smul Complex.I hValid
  refine ⟨(toEnergy_X_two c hy).1, hI, ?_⟩
  rwa [← ampLp_norm hI, ampLp_smul _ hValid, norm_smul, Complex.norm_I, one_mul, ampLp_norm hValid]

end QG.Scalar.Dynamics.Einstein
