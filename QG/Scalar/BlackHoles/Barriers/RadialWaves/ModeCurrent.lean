import QG.Canonical.BlackHoles.Relative

/-! Flux of a separated mode in unit-mass coordinates, including the
shift term. The same formula is regular on the advanced collar. -/

noncomputable section
open QG.ScalarModel QG.ScalarModel.BH
open scoped ComplexConjugate

namespace QG.Scalar.Barriers

def ModeHarmonicAt (k : ℝ) (Y : Plane → ℂ) (p : Plane) : Prop :=
  DifferentiableAt ℝ Y p ∧
    fderiv ℝ Y p (1,0) = -Complex.I * k * Y p

def modeCurrent (b : ℝ → ℝ) (Y : Plane → ℂ) (p : Plane) : ℝ :=
  (conj (Y p) * ((b p.2 : ℂ) * fderiv ℝ Y p (1,0) +
    ((1 - 2 / p.2 : ℝ) : ℂ) * fderiv ℝ Y p (0,1))).im

end QG.Scalar.Barriers
