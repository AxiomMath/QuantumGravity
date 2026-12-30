import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxPhaseRegularity

/-! The actual reduced acceleration is a flat wave term, a modulated
divergence, and terms with only first derivatives. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

private theorem accelerationToCylinder_cutToRate (s n : ℕ) (v : CylinderL2) :
    accelerationToCylinder s (cylinderCutToRate s n v) = cylinderCut n v := by
  apply Lp.ext
  refine (accelerationToCylinder_ae s (cylinderCutToRate s n v)).trans ?_
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (measurable_from_prod_countable_right
      (intersectionDensity_measurable s (cylinderCutToRate s n v)))
    (Lp.stronglyMeasurable (cylinderCut n v)).measurable)).mpr
  exact Measure.ae_count_iff.mpr (cylinderCutToRate_density s n v)

private theorem sourceDerivative_finite (s : ℕ) (hs : 0 < s) (Q : ℝ)
    (i : Axis) (f : HarmonicLp 1) :
    modeSourceNorm 0 1 (phaseModeDerivative Q i (sourceDensity s f)) < ∞ := by
  apply (modeSourceNorm_phaseModeDerivative_le Q i 0 (sourceDensity_measurable s f)).trans_lt
  apply ENNReal.mul_lt_top enorm_lt_top
  exact ((modeSourceNorm_order_mono hs 1 (sourceDensity s f)).trans_eq
    (modeSourceNorm_sourceDensity s f)).trans_lt enorm_lt_top

/-- The derivative of the normalized coefficient density, with the
normalization unchanged and one source weight spent. -/
def normalizedCylinderCoefficientDerivative (s : ℕ) (hs : 0 < s)
    (Q : ℝ) (i : Axis) (f : HarmonicLp 1) : CylinderL1 :=
  normalizedCylinderCoefficient 0 (sourceOfMode (sourceDerivative_finite s hs Q i f))

theorem normalizedCylinderCoefficientDerivative_ae (s : ℕ) (hs : 0 < s)
    (Q : ℝ) (i : Axis) (f : HarmonicLp 1) :
    ⇑(normalizedCylinderCoefficientDerivative s hs Q i f) =ᵐ[phaseFrequencyMeasure]
      cylinderDerivativeDensity Q i (normalizedCylinderCoefficient s f) := by
  let g := sourceOfMode (sourceDerivative_finite s hs Q i f)
  have hsource : (fun p : PhaseFrequency => sourceDensity 0 g p.1 p.2) =ᵐ[phaseFrequencyMeasure]
      fun p => phaseModeDerivative Q i (sourceDensity s f) p.1 p.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (measurable_from_prod_countable_right (sourceDensity_measurable 0 g))
      (measurable_from_prod_countable_right
        (phaseModeDerivative_measurable Q i (sourceDensity_measurable s f))))).mpr
    exact Measure.ae_count_iff.mpr
      (sourceDensity_sourceOfMode (sourceDerivative_finite s hs Q i f))
  change ⇑(normalizedCylinderCoefficient 0 g) =ᵐ[phaseFrequencyMeasure] _
  filter_upwards [normalizedCylinderCoefficient_ae 0 g, normalizedCylinderCoefficient_ae s f,
    hsource] with p hg hf hx
  simp only [hg, cylinderDerivativeDensity, hf, hx, phaseModeDerivative]
  ring

private theorem cut_convolution_derivative_eq (Q : ℝ) (n : ℕ) (i : Axis)
    (f df : CylinderL1) (hdf : ⇑df =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i f)
    (v : CylinderL2) :
    cylinderCut n (cylinderConvolution f (cylinderCutDerivative Q n i (cylinderCut n v))) =
      cylinderCutDerivative Q n i (cylinderConvolution f (cylinderCut n v)) -
        cylinderCut n (cylinderConvolution df (cylinderCut n v)) := by
  have h := cylinderCut_convolution_commutator Q n i f df hdf v
  rw [map_sub, cylinderCut_cutDerivative] at h
  exact (sub_eq_iff_eq_add.mp h).trans (by abel)

/-- The projected divided acceleration splits into the actual flat part,
a projected divergence, and the differentiated-coefficient and quadratic
rate products. This identity uses the same Taylor and cutoff operators
as the velocity equation. -/
theorem cylinderCut_reducedAcceleration_eq_divergence {c : Constants}
    (P : ReducedTaylorData c) (s n : ℕ) (hs : 0 < s) (Q : ℝ)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent) :
    let A := configurationSources s n a u
    let V (b : Index) := cylinderCut n (u (.inr (b, j)))
    let F (i : Axis) (b : Index) := coefficientTail P s A (.inl (i, b))
    cylinderCut n (accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)) =
      (∑ i : Axis, cylinderCutDerivative Q n i (u (.inr (i.succ, j)))) +
      (∑ i : Axis, ∑ b : Index,
        (cylinderCutDerivative Q n i (cylinderConvolution
          (normalizedCylinderCoefficient s (F i b)) (V b)) -
        cylinderCut n (cylinderConvolution
          (normalizedCylinderCoefficientDerivative s hs Q i (F i b)) (V b)))) +
      cylinderCut n (accelerationToCylinder s (∑ k : ReducedRate, ∑ l : ReducedRate,
        applyCoefficient P s A (.inr (j, k, l))
          (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l)))) := by
  dsimp only
  let A := configurationSources s n a u
  let D (i : Axis) := cylinderCutDerivative Q n i
  let V (b : Index) := u (.inr (b, j))
  let F (i : Axis) (b : Index) := coefficientTail P s A (.inl (i, b))
  have hD (i : Axis) (b : Index) : D i (cylinderCut n (V b)) = D i (V b) := by
    apply Lp.ext
    filter_upwards [cylinderCutDerivative_ae Q n i (cylinderCut n (V b)),
      cylinderCutDerivative_ae Q n i (V b), cylinderCut_ae n (V b)] with p h₁ h₂ h₃
    classical
    by_cases hp : p ∈ cylinderCutSet n <;> simp [D, h₁, h₂, h₃, hp]
  have h (i : Axis) (b : Index) :
      cylinderCut n (accelerationToCylinder s (applyCoefficient P s A (.inl (i,b))
        (sourceRateDerivative s n Q u i (b,j)))) =
      (if b = i.succ then D i (V b) else 0) +
        (D i (cylinderConvolution (normalizedCylinderCoefficient s (F i b)) (cylinderCut n (V b))) -
        cylinderCut n (cylinderConvolution
          (normalizedCylinderCoefficientDerivative s hs Q i (F i b)) (cylinderCut n (V b)))) := by
    simp only [applyCoefficient, map_add, map_smul, accelerationToCylinder_multiplyCoefficient,
      sourceRateDerivative, accelerationToCylinder_cutToRate, cylinderCut_cutDerivative]
    change (↑(reducedPrincipal 0 i b) : ℂ) • D i (V b) +
      cylinderCut n (cylinderConvolution (normalizedCylinderCoefficient s (F i b)) (D i (V b))) = _
    rw [← hD i b, cut_convolution_derivative_eq Q n i _ _
      (normalizedCylinderCoefficientDerivative_ae s hs Q i (F i b)), hD]
    rw [reducedPrincipal_zero]
    split <;> simp [D]
  let E := (cylinderCut n).comp (accelerationToCylinder s)
  let T (i : Axis) (b : Index) := applyCoefficient P s A (.inl (i,b))
    (sourceRateDerivative s n Q u i (b,j))
  let L := ∑ k : ReducedRate, ∑ l : ReducedRate,
    applyCoefficient P s A (.inr (j, k, l))
      (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l))
  let B (i : Axis) (b : Index) :=
    D i (cylinderConvolution (normalizedCylinderCoefficient s (F i b)) (cylinderCut n (V b))) -
      cylinderCut n (cylinderConvolution
        (normalizedCylinderCoefficientDerivative s hs Q i (F i b)) (cylinderCut n (V b)))
  have hE (i : Axis) (b : Index) : E (T i b) =
      (if b = i.succ then D i (V b) else 0) + B i b := h i b
  have hterms (i : Axis) : (∑ b, E (T i b)) = D i (V i.succ) + ∑ b, B i b := by
    simp only [hE, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsum : E (∑ i, ∑ b, T i b) = (∑ i, D i (V i.succ)) + ∑ i, ∑ b, B i b := by
    calc
      _ = ∑ i, ∑ b, E (T i b) :=
        (map_sum E _ _).trans (Finset.sum_congr rfl fun i _ => map_sum E _ _)
      _ = ∑ i, (D i (V i.succ) + ∑ b, B i b) := Finset.sum_congr rfl fun i _ => hterms i
      _ = _ := Finset.sum_add_distrib
  exact (E.map_add (∑ i, ∑ b, T i b) L).trans (congrArg (· + E L) hsum)

end QG.Scalar.Geometry.AuxiliaryPrice
