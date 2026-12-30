import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTranslate

/-! The degree in the displacement parameter of each translated symbol. -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering
open private idealColourPower_smul idealColourPolar_smul from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTranslatePolynomial

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert}

private theorem idealColourPolar_comm (S : Sectors H) (a b : Amp) :
    idealColourPolar S a b = idealColourPolar S b a := by
  unfold idealColourPolar
  rw [add_comm a b]
  abel

private theorem idealColourPolar_smul_right (S : Sectors H) (z : ℂ) {a X : Amp}
    (ha : Amplitude a) (hX : Amplitude X) :
    idealColourPolar S a (z • X) = z • idealColourPolar S a X := by
  rw [idealColourPolar_comm S a, idealColourPolar_smul S z hX ha, idealColourPolar_comm S X]

/-- The scalar, linear and quadratic terms in the undisplaced labels are
respectively cubic, quadratic and linear in the displacement parameter. -/
theorem idealColourSymbol_center_degree (S : Sectors H) (R : Op H) {X a b : Amp}
    (hX : Amplitude X) (ha : Amplitude a) (hb : Amplitude b) (t : ℝ) :
    idealColourSymbol S R (t • X) (t • X) + idealColourLinearSymbol S R (t • X) a b +
      idealColourQuadraticSymbol S R (t • X) a b =
    (t : ℂ)^3 * idealColourSymbol S R X X + (t : ℂ)^2 * idealColourLinearSymbol S R X a b +
      (t : ℂ) * idealColourQuadraticSymbol S R X a b := by
  change idealColourSymbol S R ((t : ℂ) • X) ((t : ℂ) • X) +
    idealColourLinearSymbol S R ((t : ℂ) • X) a b +
    idealColourQuadraticSymbol S R ((t : ℂ) • X) a b = _
  simp only [idealColourSymbol, idealColourLinearSymbol, idealColourQuadraticSymbol,
    idealColourPower_smul S _ _ hX, idealColourPolar_smul_right S _ ha hX,
    idealColourPolar_smul_right S _ hb hX, pow_one, map_smul, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, map_pow]
  ring

end QG.Scalar.Dynamics.Radiation
