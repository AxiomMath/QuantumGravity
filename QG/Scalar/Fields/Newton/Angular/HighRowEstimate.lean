import QG.Scalar.Laboratory.Newton.Flow.NewtonWordCancellation
import QG.Scalar.Geometry.Flow.WordDynamics

/-! Pointwise bounds for the interaction in the physical Hamiltonian.
The principal linearization is retained in the word energy. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory Geometry.Dirichlet
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- The interaction gradient and the differentiated remainder use the
same representative at every word, including the empty word. -/
def HighRowWords (m : ℕ) (y : Amp) (D : ℝ) (G : E → E) : Prop :=
  ∃ g : Amp, SmoothEnergy g ∧ newtonPoint g = G (newtonPoint y) ∧
    xNorm 0 g ≤ D * xNorm m y * xNorm 0 y ∧ xNorm m g ≤ D * xNorm m y ^ 2 ∧
    ∀ {n : ℕ}, n ≤ m → ∀ a : Fin n → Axis, ∃ l : Amp, SmoothEnergy l ∧
      newtonPoint l = fderiv ℝ G (newtonPoint y) (newtonPoint (spatialWord a y)) ∧
      normAmp (vectorField (spatialWord a g - l)) ≤ D * xNorm m y ^ 2

/-- The Hessian and its derivative have weak bounds at the same
interpolation scale R as the spatial words. -/
def HighRowEstimate (m : ℕ) (y : Amp) (R D : ℝ) (G : E → E) : Prop :=
  HighRowWords m y D G ∧
    (∀ v, weakNorm (fderiv ℝ G (newtonPoint y) v) ≤ D * xNorm m y * weakNorm v) ∧
    ∀ u v, weakNorm (iteratedFDeriv ℝ 2 G (newtonPoint y) ![u,v]) ≤
      D * (R^2 * weakNorm u + ‖u‖) * weakNorm v

end QG.Scalar.Fields
