import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierDividedDecomposition

/-! Divided convolution bounds using only ordinary products of Bessel parts. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierDividedRescaledNorm_add_le carrierDividedRescaledNorm_sum_le carrierDividedRescaledNorm_neg from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierConfigurationPrices

/-- The convolution in the shifted divided space loses no order on either
factor. The only differentiated coefficient is the true lifted gradient.
The ordinary products on the right admit the physical low-high estimate. -/
theorem carrierDividedRescaledNorm_convolution_le_bessel_parts (ε Q : ℝ) (m : ℕ)
    (a : CylinderL1) (da : Axis → CylinderL1) (f : CylinderL2)
    (hda : ∀ i, ⇑(da i) =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i a) :
    let G (i : Option Axis) := carrierDividedPart Q i f
    let N (v : CylinderL2) := carrierRescaledNorm ε m (fun l k => v (l,k))
    carrierDividedRescaledNorm ε Q m (cylinderConvolution a f) ≤
      N (cylinderConvolution a (G none)) +
        ∑ i : Axis, (N (cylinderConvolution a (G (some i))) + N (cylinderConvolution (da i) (G (some i)))) := by
  intro G N
  let V := cylinderConvolution a
  let D (i : Axis) := carrierDividedPartDerivative Q i f
  let W := carrierDividedRescaledNorm ε Q m
  have hExpand : V f = V (G none) + ∑ i : Axis, V (D i) := by
    have h := congrArg V (carrierDividedPart_decompose Q f)
    simpa only [V, G, D, map_add, map_sum] using h.symm
  calc
    W (V f) = W (V (G none) + ∑ i : Axis, V (D i)) := congrArg W hExpand
    _ ≤ W (V (G none)) + ∑ i : Axis, W (V (D i)) :=
      (carrierDividedRescaledNorm_add_le ε Q m _ _).trans
        (add_le_add le_rfl (carrierDividedRescaledNorm_sum_le ε Q m _ _))
    _ ≤ _ := add_le_add (carrierDividedRescaledNorm_le_rescaled ε Q m _)
      (Finset.sum_le_sum fun i _ => carrierDividedRescaledNorm_convolution_derivative_le ε Q m i
        a (da i) (G (some i)) (D i) (hda i) (carrierDividedPartDerivative_ae Q i f))

/-- The two product families entering the actual Duhamel remainder may be
priced in ordinary rescaled L². The only remaining divided term is the actual
compression defect. -/
theorem carrierDividedRescaledNorm_configurationRemainder_tame_le {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s n : ℕ) (hs : 0 < s)
    (ε Q : ℝ) (m : ℕ) (a : ReducedComponent → HarmonicLp 1)
    (u : CylinderReducedState) (j : ReducedComponent) :
    let A := configurationSources s n a u
    let V (b : Index) := cylinderCut n (u (.inr (b,j)))
    let D (i : Axis) (b : Index) := normalizedCylinderCoefficientDerivative s hs Q i
      (coefficientTail P s A (.inl (i,b)))
    let L (k l : ReducedRate) := accelerationToCylinder s
      (applyCoefficient P s A (.inr (j,k,l))
        (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l)))
    let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
    let N (v : CylinderL2) := carrierRescaledNorm ε m (fun l k => v (l,k))
    let W := carrierDividedRescaledNorm ε Q m
    W (cylinderConfigurationRemainder P M s n Q a u j) ≤
      (∑ i : Axis, ∑ b : Index, N (cylinderConvolution (D i b) (V b))) +
      (∑ k : ReducedRate, ∑ l : ReducedRate, N (L k l)) +
      W (cylinderCompressedField P M s n Q a u (.inr (0,j)) - cylinderCut n f) := by
  intro A V D L f N W
  let S := ∑ i : Axis, ∑ b : Index, cylinderCut n (cylinderConvolution (D i b) (V b))
  let T := ∑ k : ReducedRate, ∑ l : ReducedRate, cylinderCut n (L k l)
  let d := cylinderCompressedField P M s n Q a u (.inr (0,j)) - cylinderCut n f
  have hR : cylinderConfigurationRemainder P M s n Q a u j = (-S + T) + d := by
    rw [cylinderConfigurationRemainder, cylinderCompressedWaveForcing_eq_divergence P M s n hs Q a u j]
    simp only [cylinderConfigurationFlux, Finset.sum_sub_distrib, map_sum, S, T, d, A, D, V, L,
      cylinderCompressedField, cylinderBeforeDivision, Fin.cases_zero, f]
    abel
  have hS : W S ≤ ∑ i : Axis, ∑ b : Index, N (cylinderConvolution (D i b) (V b)) := by
    apply (carrierDividedRescaledNorm_sum_le ε Q m _ _).trans
    apply Finset.sum_le_sum
    intro i _
    apply (carrierDividedRescaledNorm_sum_le ε Q m _ _).trans
    apply Finset.sum_le_sum
    intro b _
    exact (carrierDividedRescaledNorm_cut_le ε Q m n _).trans (carrierDividedRescaledNorm_le_rescaled ε Q m _)
  have hT : W T ≤ ∑ k : ReducedRate, ∑ l : ReducedRate, N (L k l) := by
    apply (carrierDividedRescaledNorm_sum_le ε Q m _ _).trans
    apply Finset.sum_le_sum
    intro k _
    apply (carrierDividedRescaledNorm_sum_le ε Q m _ _).trans
    apply Finset.sum_le_sum
    intro l _
    exact (carrierDividedRescaledNorm_cut_le ε Q m n _).trans (carrierDividedRescaledNorm_le_rescaled ε Q m _)
  rw [hR]
  refine (carrierDividedRescaledNorm_add_le ε Q m (-S + T) d).trans ?_
  exact add_le_add ((carrierDividedRescaledNorm_add_le ε Q m (-S) T).trans
    (add_le_add ((carrierDividedRescaledNorm_neg ε Q m S).le.trans hS) hT)) le_rfl

end QG.Scalar.Geometry.AuxiliaryPrice
