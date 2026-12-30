import QG.Scalar.Geometry.Flow.Composition

/-! The common domain where both the smooth energy representative and
its physical amplitude are available. -/

noncomputable section
open MeasureTheory
namespace QG.Scalar.Geometry
open ScalarModel

def AmpCore (c : Constants) (y : Amp) : Prop :=
  SmoothEnergy y ∧ Amplitude (toAmp c y)

/-- A real-linear operator on smooth energies with a uniform physical
amplitude estimate. The input and output equalities are modulo null sets. -/
structure CoreOperator (c : Constants) (K : ℝ) (T : Amp → Amp) : Prop where
  maps : ∀ x, AmpCore c x → AmpCore c (T x)
  bound : ∀ x, AmpCore c x → normAmp (toAmp c (T x)) ≤ K * normAmp (toAmp c x)
  linear : ∀ x y, AmpCore c x → AmpCore c y → ∀ a : ℝ, T (a • x + y) =ᵐ[volume] a • T x + T y

end QG.Scalar.Geometry
