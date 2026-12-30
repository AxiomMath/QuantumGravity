import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierDividedTameProduct
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledTimeBlock

/-! The unprojected acceleration has a high divided bound in terms of the
actual ordinary convolution products with the coefficient and its
lifted first derivative. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierDividedRescaledNorm_add_le carrierDividedRescaledNorm_sum_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierConfigurationPrices
open private carrierDividedRescaledNorm_smul from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierDividedAcceleration
open private accelerationToCylinder_cutToRate from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderDivergence

/-- The full reached acceleration is bounded at the top divided order
by the projected rate, two ordinary coefficient-rate convolutions and
the actual quadratic product. There is no cutoff loss or extra high
order of the differentiated rate. -/
theorem carrierDividedRescaledNorm_reducedAcceleration_tame_le {c : Constants}
    (P : ReducedTaylorData c) (s n : ℕ) (hs : 0 < s) (ε Q : ℝ) (r : ℕ)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent) :
    let A := configurationSources s n a u
    let C (i : Axis) (b : Index) := normalizedCylinderCoefficient s
      (coefficientTail P s A (.inl (i,b)))
    let dC (i : Axis) (b : Index) := normalizedCylinderCoefficientDerivative s hs Q i
      (coefficientTail P s A (.inl (i,b)))
    let V (b : Index) := cylinderCut n (u (.inr (b,j)))
    let L (k l : ReducedRate) := accelerationToCylinder s
      (applyCoefficient P s A (.inr (j,k,l))
        (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l)))
    let N (v : CylinderL2) := carrierRescaledNorm ε r (fun l k => v (l,k))
    let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
    carrierDividedRescaledNorm ε Q r f ≤
      (∑ i : Axis, ∑ b : Index,
        (‖(reducedPrincipal 0 i b : ℂ)‖ₑ * N (V b) +
          (N (cylinderConvolution (C i b) (V b)) + N (cylinderConvolution (dC i b) (V b))))) +
      ∑ k : ReducedRate, ∑ l : ReducedRate, N (L k l) := by
  intro A C dC V L N f
  let D (i : Axis) (b : Index) := cylinderCutDerivative Q n i (u (.inr (b,j)))
  let T (i : Axis) (b : Index) :=
    (reducedPrincipal 0 i b : ℂ) • D i b + cylinderConvolution (C i b) (D i b)
  let W := carrierDividedRescaledNorm ε Q r
  have hT (i : Axis) (b : Index) :
      accelerationToCylinder s (applyCoefficient P s A (.inl (i,b))
        (sourceRateDerivative s n Q u i (b,j))) = T i b := by
    simp only [applyCoefficient, map_add, map_smul, accelerationToCylinder_multiplyCoefficient,
      sourceRateDerivative, accelerationToCylinder_cutToRate, cylinderCut_cutDerivative]
    rfl
  have hf : f = (∑ i, ∑ b, T i b) + ∑ k, ∑ l, L k l := by
    simp only [f, cylinderReducedAcceleration, map_add, map_sum]
    simp only [hT, L, A]
  have hD (i : Axis) (b : Index) :
      ⇑(D i b) =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i (V b) := by
    filter_upwards [cylinderCutDerivative_ae Q n i (u (.inr (b,j))),
      cylinderCut_ae n (u (.inr (b,j)))] with p hD hV
    change D i b p = auxModeMultiplier Q i p.1 p.2 * V b p
    change V b p = _ at hV
    change D i b p = _ at hD
    by_cases hp : p ∈ cylinderCutSet n <;> simp [hD,hV,hp]
  rw [hf]
  refine (carrierDividedRescaledNorm_add_le ε Q r _ _).trans (add_le_add ?_ ?_)
  · refine (carrierDividedRescaledNorm_sum_le ε Q r _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (carrierDividedRescaledNorm_sum_le ε Q r _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    change W (T i b) ≤ _
    refine (carrierDividedRescaledNorm_add_le ε Q r _ _).trans ?_
    rw [carrierDividedRescaledNorm_smul]
    exact add_le_add (mul_le_mul' le_rfl
      (carrierDividedRescaledNorm_derivative_le ε Q r i _ _ (hD i b)))
      (carrierDividedRescaledNorm_convolution_derivative_le ε Q r i _ _ _ _
        (normalizedCylinderCoefficientDerivative_ae s hs Q i _) (hD i b))
  · exact (carrierDividedRescaledNorm_sum_le ε Q r _ _).trans (Finset.sum_le_sum fun k _ =>
      (carrierDividedRescaledNorm_sum_le ε Q r _ _).trans (Finset.sum_le_sum fun l _ =>
        carrierDividedRescaledNorm_le_rescaled ε Q r (L k l)))

end QG.Scalar.Geometry.AuxiliaryPrice
