import QG.Scalar.Geometry.Dirichlet.Plancherel

/-! The angular Fourier transform on real spatial L². -/

noncomputable section

open MeasureTheory
open scoped ENNReal FourierTransform

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry (PhysicalL2 FourierLp)
open private angularScaleLp from QG.Scalar.Geometry.Dirichlet.Plancherel

/-- The continuous angular-frequency Fourier transform on real spatial
(L^2), with Lebesgue measure on both sides. -/
def angularFourierL2 : PhysicalL2 →L[ℝ] FourierLp :=
  angularScaleLp ∘L
    (Lp.fourierTransformₗᵢ Space3 ℂ).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ ∘L
    Complex.ofRealCLM.compLpL 2 volume

end QG.Scalar.Fields
