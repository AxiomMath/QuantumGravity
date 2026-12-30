import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReducedSymmetry
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderModeUniqueness

/-! The real attained cylindrical field is tangent to symmetric metric rates. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private normL1_finite from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedReadout
open private cylinder_ae_of_mode from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

/-- Configuration increments and all four first-rate lists agree on
transposed metric indices. The scalar is unrestricted. -/
def CylinderReducedState.MetricSymmetric (u : CylinderReducedState) : Prop :=
  (∀ i j : Index, u (.inl (.inl (i,j))) = u (.inl (.inl (j,i)))) ∧
  (∀ b i j : Index, u (.inr (b,.inl (i,j))) = u (.inr (b,.inl (j,i))))

/-- On a symmetric real state in the fitted Taylor chart, the same
unprojected source and compressed time inverse preserve the symmetric
metric slots. This is pointwise tangency of the actual cylindrical field. -/
theorem cylinderCompressedField_metricSymmetric {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (s n : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1)
    (u : CylinderReducedState) (hu : u.MetricSymmetric)
    (ha : ∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i)))
    (hFit : P.Fits s (configurationSources s n a u))
    (z : ℝ → Space3 → ReducedComponent → ℝ) (w : ℝ → Space3 → ReducedRate → ℝ)
    (m : ℝ → Space3 → ReducedComponent → Axis → Index → ℝ)
    (hz : ∀ θ x i, z θ x ∈ eball (0 : ReducedComponent → ℝ) (P.radius i))
    (hval : ∀ θ x j, evalMode Q (sourceDensity s (configurationSources s n a u j)) θ x = (z θ x j : ℂ))
    (hrate : ∀ θ x k, evalMode Q (intersectionDensity s (sourceRate s n u k)) θ x = (w θ x k : ℂ))
    (hderiv : ∀ θ x j i b, evalMode Q (intersectionDensity s (sourceRateDerivative s n Q u i (b,j))) θ x =
      (m θ x j i b : ℂ)) : (cylinderCompressedField P M s n Q a u).MetricSymmetric := by
  have hA (i j : Index) : configurationSources s n a u (.inl (i,j)) =
      configurationSources s n a u (.inl (j,i)) := by
    simp only [configurationSources, ha i j, hu.1 i j]
  have hW (b i j : Index) : sourceRate s n u (b,.inl (i,j)) = sourceRate s n u (b,.inl (j,i)) :=
    congrArg (cylinderCutToRate s n) (hu.2 b i j)
  have hM (k : Axis) (b i j : Index) :
      sourceRateDerivative s n Q u k (b,.inl (i,j)) = sourceRateDerivative s n Q u k (b,.inl (j,i)) :=
    congrArg (fun v => cylinderCutToRate s n (cylinderCutDerivative Q n k v)) (hu.2 b i j)
  have hZreal θ x (i j : Index) : z θ x (.inl (i,j)) = z θ x (.inl (j,i)) := by
    apply Complex.ofReal_injective
    rw [← hval θ x _, ← hval θ x _, hA]
  have hWreal θ x (b i j : Index) : w θ x (b,.inl (i,j)) = w θ x (b,.inl (j,i)) := by
    apply Complex.ofReal_injective
    rw [← hrate θ x _, ← hrate θ x _, hW]
  have hMreal θ x (i j : Index) : m θ x (.inl (i,j)) = m θ x (.inl (j,i)) := by
    funext k b
    apply Complex.ofReal_injective
    rw [← hderiv θ x _ _ _, ← hderiv θ x _ _ _, hM]
  have hAcc (i j : Index) :
      accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u (.inl (i,j))) =
      accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u (.inl (j,i))) := by
    let v := cylinderReducedAcceleration P s n Q a u (.inl (i,j))
    let v' := cylinderReducedAcceleration P s n Q a u (.inl (j,i))
    have hE (θ : ℝ) (x : Space3) (k : ReducedComponent) := eval_cylinderReducedAcceleration P s n Q θ x
      a u k (z θ x) (w θ x) (m θ x k) hFit (hz θ x) (hval θ x) (hrate θ x) (hderiv θ x k)
    have hR (θ : ℝ) (x : Space3) :
        evalMode Q (intersectionDensity s v) θ x = evalMode Q (intersectionDensity s v') θ x := by
      refine (hE θ x (.inl (i,j))).trans ?_
      rw [hMreal θ x i j,
        reducedAcceleration_symm_of_metricEntries c (z θ x) (w θ x)
          (reducedInverse_symm_of_metricEntries (z θ x) (hZreal θ x)) (hWreal θ x)]
      exact (hE θ x (.inl (j,i))).symm
    have hEq := evalMode_injective_ae Q (intersectionDensity_measurable s v)
      (intersectionDensity_measurable s v') (normL1_finite s v.val.1) (normL1_finite s v'.val.1) hR
    apply Lp.ext
    exact (accelerationToCylinder_ae s v).trans
      ((cylinder_ae_of_mode (intersectionDensity_measurable s v)
        (intersectionDensity_measurable s v') hEq).trans (accelerationToCylinder_ae s v').symm)
  constructor
  · exact hu.2 0
  · intro b i j
    induction b using Fin.cases with
    | zero =>
      let B := cylinderMassSource M s (configurationSources s n a u)
      let I := Ring.inverse (cylinderTimeBlock n B)
      have hBefore : cylinderBeforeDivision P M s n Q a u (.inl (i,j)) =
          cylinderBeforeDivision P M s n Q a u (.inl (j,i)) :=
        congrArg (fun f : CylinderL2 => f + cylinderConvolution B f) (hAcc i j)
      exact congrArg (fun f : CylinderL2 => I (cylinderCut n f)) hBefore
    | succ k =>
      exact congrArg (cylinderCutDerivative Q n k) (hu.2 0 i j)

end QG.Scalar.Geometry.AuxiliaryPrice
