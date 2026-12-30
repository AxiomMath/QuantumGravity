import QG.ScalarModel.Shares
import Mathlib.Analysis.Calculus.Deriv.Mul

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel

set_option autoImplicit false

variable {H : Hilbert}

def stationPulseX (F : Unitary H H) (a b : H.E) := (2:ℂ)⁻¹ • (a - F b)

def stationPulseY (F : Unitary H H) (p q d f : H.E) :=
  (2:ℂ)⁻¹ • (p - F q) - (Complex.I/4) • (F d - f)

def stationPulseZ (F : Unitary H H) (c d e f : H.E) :=
  (4:ℂ)⁻¹ • (c - f - F d + F e)

/-- The pulse variations on a column and its exchange are determined by the odd terms. -/
theorem stationPulseOdd (F : Unitary H H) (hF : ∀ v, F (F v) = v)
    (a b c d e f p q : H.E) (s : ℝ) :
    let x := stationPulseX F a b
    let y := stationPulseY F p q d f
    let z := stationPulseZ F c d e f
    let first := fun (a b c d e p q : H.E) =>
      (-Complex.I) • (((s:ℂ)*Complex.I) • (F (a + (s:ℂ) • p) - (b + (s:ℂ) • q)) -
        ((s:ℂ)^2/2) • (F c - (2:ℂ) • d + e))
    first a b c d e p q = (2*(s:ℂ)) • F x + (2*(s:ℂ)^2) • F y +
      (2*Complex.I*(s:ℂ)^2) • F z ∧
    first b a e f c q p = (-(2*(s:ℂ))) • x - (2*(s:ℂ)^2) • y +
      (2*Complex.I*(s:ℂ)^2) • z ∧
    F ((2:ℂ)⁻¹ • (c-f)) - (2:ℂ)⁻¹ • (d-e) = (2:ℂ) • F z ∧
    F ((2:ℂ)⁻¹ • (d-e)) - (2:ℂ)⁻¹ • (c-f) = (-2:ℂ) • z := by
  have hLinear : (-Complex.I) * ((s:ℂ)*Complex.I) = (s:ℂ) := by
    rw [mul_comm (s:ℂ) Complex.I, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  simp only [stationPulseX, stationPulseY, stationPulseZ, map_add, map_sub, map_smul, hF]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [smul_sub, smul_smul, hLinear, smul_smul]
    module
  · rw [smul_sub, smul_smul, hLinear, smul_smul]
    module
  · module
  · module

end QG.Scalar.Measurements.Stations
