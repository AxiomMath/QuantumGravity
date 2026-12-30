import QG.Scalar.Measurements.NullFaces.Operators.FaceClippedGenerator
import QG.Scalar.Measurements.NullFaces.Operators.FaceCombinedEnergy

/-! Pass from the exact Weyl relations to commutation with every real spectral clamp. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Recognition QG.Witness

variable {H : Hilbert}

/-- Commutation between the replacing quadrature's entire Weyl group and
the generating writer Weyls implies the measurable-cut hypothesis for any
writer entry in their generated algebra. -/
theorem faceReplacingCuts_of_weyl (S : Spectrum H) (W : Set (Unitary H H)) (T : Op H)
    (hT : T ∈ generated (unitaryOp '' W))
    (hW : ∀ U ∈ W, ∀ t, Commute (S.bounded (wave t)) (unitaryOp U))
    (E : Set ℝ) (hE : MeasurableSet E) : Commute T (S.P E) := by
  have hP (U : Unitary H H) (hU : U ∈ W) : Commute (S.P E) (unitaryOp U) := by
    apply ContinuousLinearMap.ext
    intro v
    exact faceEnergy_commute_of_character S U (fun t v => DFunLike.congr_fun (hW U hU t).eq v) hE v
  apply hT
  intro A hA
  rcases hA with ⟨U, hU, rfl⟩ | ⟨_, ⟨U, hU, rfl⟩, rfl⟩
  · exact hP U hU
  · change S.P E * (unitaryOp U).adjoint = (unitaryOp U).adjoint * S.P E
    have h := congrArg star (hP U hU).eq.symm
    simpa only [star_mul, (S.symm E hE).star_eq, ContinuousLinearMap.star_eq_adjoint] using h

end QG.Scalar.Laboratory
