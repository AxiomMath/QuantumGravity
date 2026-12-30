import QG.Scalar.Geometry.Normalization.PriorGaussianSqueeze
import QG.Scalar.Geometry.Normalization.PriorGaussianNoise

/-! A normal finite oscillator state with the prescribed Gaussian characteristic. -/

noncomputable section

open Matrix
open scoped InnerProductSpace MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QG.Scalar.Geometry.PriorGaussian

open ScalarModel Oscillator Approximation

variable {m : ℕ}

/-- Realize the full admissible finite covariance as a pure squeezed
vector with independent centered Gaussian Weyl translations. -/
theorem exists_oscillatorGaussianState
    (Q : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
    (hQ : (complexify Q + Complex.I • complexify positionMomentumJ).PosSemidef) :
    ∃ ρ : State (oscillatorSpace m), ∀ q p : Coord m,
      ρ.read (unitaryOp (weylCoord (1/2) q p)) =
        Complex.exp (-(oscillatorPhaseLabel q p ⬝ᵥ Q *ᵥ oscillatorPhaseLabel q p : ℝ) / 2) := by
  let P := pureCovariance Q positionMomentumJ
  let D := P.toBlocks₂₂
  let K := D⁻¹ * P.toBlocks₂₁
  let R := CFC.sqrt D
  let G := positionSqueezeMatrix R⁻¹ * lowerShearMatrix K
  have h := covariance_lowerShear_decomposition hQ
  change Kᵀ = K ∧ R.PosDef ∧ Gᵀ * positionMomentumJ * G = positionMomentumJ ∧
    (Q - Gᵀ * G).PosSemidef at h
  obtain ⟨hK,hR,_,hM⟩ := h
  have hRu : IsUnit R := hR.posSemidef.posDef_iff_isUnit.mp hR
  have hRt : Rᵀ = R := (conjTranspose_eq_transpose_of_trivial R).symm.trans hR.isHermitian.eq
  obtain ⟨ρ,hρ⟩ := exists_gaussianNoiseState (pureOscillator K R hRu)
    (pureOscillator_norm K R hRu) (Q - Gᵀ * G) hM
  refine ⟨ρ, fun q p => ?_⟩
  rw [hρ, pureOscillator_characteristic hK hRt hRu, ← Complex.exp_add]
  let z := oscillatorPhaseLabel q p
  change Complex.exp (-(z ⬝ᵥ (Gᵀ * G) *ᵥ z : ℝ) / 2 +
    -(z ⬝ᵥ (Q - Gᵀ * G) *ᵥ z : ℝ) / 2) = _
  rw [sub_mulVec, dotProduct_sub]
  push_cast
  congr 1
  ring

end QG.Scalar.Geometry.PriorGaussian
