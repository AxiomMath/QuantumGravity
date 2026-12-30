import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierSymmetricField
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderRealityOperators
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace

/-! Reality and metric tangency of the same attained field, with both
readouts supplied from the fixed Fourier real subspace. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace
open private modeConjugateSymmetric_congr from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCoefficientReality
open private normL1_finite from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedReadout

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

/-- Every component represents a real configuration or rate on phase
Haar measure times spatial Lebesgue measure. -/
def CylinderReducedState.FourierReal (u : CylinderReducedState) : Prop :=
  ∀ k, cylinderRealityReflection (u k) = u k

private theorem modeConjugateSymmetric_rate (s n : ℕ) (v : CylinderL2)
    (hv : cylinderRealityReflection v = v) :
    ModeConjugateSymmetric (intersectionDensity s (cylinderCutToRate s n v)) := by
  refine modeConjugateSymmetric_congr (cylinderCutToRate_density s n v) ?_
  exact (cylinderRealityReflection_eq_iff _).mp ((cylinderRealityReflection_cut n v).trans
    (congrArg (cylinderCut n) hv))

private theorem modeConjugateSymmetric_configurationSources (s n : ℕ) (a : ReducedComponent → HarmonicLp 1)
    (ha : ∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) (u : CylinderReducedState)
    (hu : u.FourierReal) (j : ReducedComponent) :
    ModeConjugateSymmetric (sourceDensity s (configurationSources s n a u j)) := by
  let v := u (.inl j)
  let b := cylinderCutToSource s n (Or.inl rfl) v
  have hb : ModeConjugateSymmetric (sourceDensity s b) :=
    modeConjugateSymmetric_congr (cylinderCutToSource_density s n (Or.inl rfl) v)
      ((cylinderRealityReflection_eq_iff _).mp ((cylinderRealityReflection_cut n v).trans
        (congrArg (cylinderCut n) (hu (.inl j)))))
  exact modeConjugateSymmetric_congr (sourceDensity_add s (a j) b) (modeConjugateSymmetric_add (ha j) hb)

/-- On the real Fourier subspace the actual compressed vector field is
real. If the attained metric slots and the harmonic entrance are also
symmetric, the same vector field is symmetric there. -/
theorem cylinderCompressedField_real_and_metricSymmetric {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (s n : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1)
    (u : CylinderReducedState) (hu : u.FourierReal)
    (hReal : ∀ j, ModeConjugateSymmetric (sourceDensity s (a j)))
    (hFit : P.Fits s (configurationSources s n a u))
    (hFitM : M.Fits s (configurationSources s n a u))
    (hMass : ‖cylinderMassSource M s (configurationSources s n a u)‖ < 1)
    (hRad : ∀ θ x i, (fun j => (evalMode Q (sourceDensity s (configurationSources s n a u j)) θ x).re)
      ∈ eball (0 : ReducedComponent → ℝ) (P.radius i)) :
    (cylinderCompressedField P M s n Q a u).FourierReal ∧
      ((∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) → u.MetricSymmetric →
        (cylinderCompressedField P M s n Q a u).MetricSymmetric) := by
  let A := configurationSources s n a u
  let Z (θ : ℝ) (x : Space3) (j : ReducedComponent) := (evalMode Q (sourceDensity s (A j)) θ x).re
  let W (θ : ℝ) (x : Space3) (k : ReducedRate) :=
    (evalMode Q (intersectionDensity s (sourceRate s n u k)) θ x).re
  let D (θ : ℝ) (x : Space3) (j : ReducedComponent) (i : Axis) (b : Index) :=
    (evalMode Q (intersectionDensity s (sourceRateDerivative s n Q u i (b,j))) θ x).re
  have hA (j : ReducedComponent) := modeConjugateSymmetric_configurationSources s n a hReal u hu j
  have hZ θ x j : evalMode Q (sourceDensity s (A j)) θ x = (Z θ x j : ℂ) :=
    evalMode_eq_ofReal_re (hA j) θ x
  have hW θ x (k : ReducedRate) : evalMode Q (intersectionDensity s (sourceRate s n u k)) θ x =
      (W θ x k : ℂ) := evalMode_eq_ofReal_re (modeConjugateSymmetric_rate s n (u (.inr k)) (hu _)) θ x
  have hD θ x (j : ReducedComponent) (i : Axis) (b : Index) :
      evalMode Q (intersectionDensity s (sourceRateDerivative s n Q u i (b,j))) θ x =
      (D θ x j i b : ℂ) := by
    let v := u (.inr (b,j))
    let d := cylinderCutDerivative Q n i
    have hd : cylinderRealityReflection (d v) = d v :=
      (cylinderRealityReflection_cutDerivative Q n i v).trans (congrArg d (hu (.inr (b,j))))
    exact evalMode_eq_ofReal_re (modeConjugateSymmetric_rate s n (d v) hd) θ x
  refine ⟨?_, fun hSymm huSymm => cylinderCompressedField_metricSymmetric P M s n Q a u huSymm
    hSymm hFit Z W D hRad hZ hW hD⟩
  let B := cylinderMassSource M s A
  have hB : (fun p => B (-p)) =ᵐ[phaseFrequencyMeasure] fun p => star (B p) := by
    apply normalizedCylinderCoefficient_conjugateSymmetric
    apply modeConjugateSymmetric_congr (sourceTaylorSum_smooth_and_density s M.series A M.inner_pos
      (M.inner_lt.trans_le M.hasSeries.r_le) hFitM).2
    exact modeTaylorSeries_reality _ hA
  intro k
  cases k with
  | inl j => exact hu (.inr (0,j))
  | inr k =>
    rcases k with ⟨b,j⟩
    induction b using Fin.cases with
    | succ i =>
      exact (cylinderRealityReflection_cutDerivative Q n i _).trans
        (congrArg (cylinderCutDerivative Q n i) (hu (.inr (0,j))))
    | zero =>
      let f := cylinderReducedAcceleration P s n Q a u j
      let F := accelerationToCylinder s f
      have hF : cylinderRealityReflection F = F := by
        apply (cylinderRealityReflection_eq_iff _).mpr
        refine modeConjugateSymmetric_congr (cylinder_ae_section (accelerationToCylinder_ae s f)) ?_
        apply modeConjugateSymmetric_of_real_evalMode Q (intersectionDensity_measurable s f)
          (normL1_finite s f.val.1)
        intro θ x
        rw [eval_cylinderReducedAcceleration P s n Q θ x a u j (Z θ x) (W θ x) (D θ x j)
          hFit (hRad θ x) (hZ θ x) (hW θ x) (hD θ x j), Complex.star_def, Complex.conj_ofReal]
      have hConv : cylinderRealityReflection (cylinderConvolution B F) = cylinderConvolution B F :=
        (cylinderRealityReflection_convolution B hB F).trans (congrArg (cylinderConvolution B) hF)
      have hForcing : cylinderRealityReflection (F + cylinderConvolution B F) = F + cylinderConvolution B F :=
        (cylinderRealityReflection.map_add _ _).trans (congrArg₂ (· + ·) hF hConv)
      exact cylinderTimeBlock_inverse_real n B hMass hB _ hForcing

end QG.Scalar.Geometry.AuxiliaryPrice
