import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderDivergence
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderModeUniqueness
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxReducedMatrixCoefficients

/-! Exact source coefficients of the actual undivided projected velocity row. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
set_option maxHeartbeats 500000
set_option maxRecDepth 4000

open private sourceEval rateEval normL1_finite multiplyCoefficient_eval coefficientTail_eval
  cylinderMassTail_eval from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedReadout
open private cylinder_ae_of_mode from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout
open private accelerationToCylinder_cutToRate from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderDivergence

private theorem sourceEval_sourceProduct (s : ℕ) (Q θ : ℝ) (x : Space3)
    (a b : HarmonicLp 1) :
    sourceEval s Q θ x (sourceProductCLM s a b) = sourceEval s Q θ x a * sourceEval s Q θ x b := by
  change evalMode Q (sourceDensity s (sourceProductCLM s a b)) θ x = _
  rw [evalMode_congr_ae Q θ x (sourceDensity_sourceProductCLM s a b)]
  exact normalizedModeProduct_eval Q θ x
    (fun l => (sourceDensity_measurable s a l).aestronglyMeasurable)
    (fun l => (sourceDensity_measurable s b l).aestronglyMeasurable)
    (normL1_finite s a) (normL1_finite s b)

private theorem sourceEval_undivided (s : ℕ) (Q θ : ℝ) (x : Space3)
    (B C : HarmonicLp 1) (K : ℂ) :
    let E := sourceEval s Q θ x
    K + E (C + K • B + sourceProductCLM s B C) = (1 + E B) * (K + E C) := by
  intro E
  have hProd : E (sourceProductCLM s B C) = E B * E C := sourceEval_sourceProduct s Q θ x B C
  simp only [map_add, map_smul, hProd, smul_eq_mul]
  ring

private theorem rateEval_undivided (s : ℕ) (θ : ℝ) (x : Space3)
    (B C : HarmonicLp 1) (K : ℂ) (v : RateSource) :
    let R := rateEval s 0 θ x
    let F := K • v + multiplyCoefficient s C v
    R (F + multiplyCoefficient s B F) =
      R (K • v + multiplyCoefficient s (C + K • B + sourceProductCLM s B C) v) := by
  intro R F
  let E := sourceEval s 0 θ x
  have hMul (b : HarmonicLp 1) (w : RateSource) : R (multiplyCoefficient s b w) = E b * R w :=
    multiplyCoefficient_eval s 0 θ x b w
  have hProd : E (sourceProductCLM s B C) = E B * E C := sourceEval_sourceProduct s 0 θ x B C
  let T := C + K • B + sourceProductCLM s B C
  have hK : R (K • v) = K * R v := R.map_smul _ _
  have hF : R F = K * R v + E C * R v :=
    (R.map_add (K • v) (multiplyCoefficient s C v)).trans (congrArg₂ (· + ·) hK (hMul C v))
  have hL : R (F + multiplyCoefficient s B F) =
      (K * R v + E C * R v) + E B * (K * R v + E C * R v) :=
    (R.map_add F (multiplyCoefficient s B F)).trans
      (congrArg₂ (· + ·) hF ((hMul B F).trans (congrArg (E B * ·) hF)))
  have hT : E T = E C + K * E B + E B * E C := by
    dsimp only [T]
    simp only [map_add, map_smul, hProd, smul_eq_mul]
  have hR : R (K • v + multiplyCoefficient s T v) = K * R v + (E C + K * E B + E B * E C) * R v :=
    (R.map_add (K • v) (multiplyCoefficient s T v)).trans
      (congrArg₂ (· + ·) hK ((hMul T v).trans (congrArg (· * R v) hT)))
  apply hL.trans
  refine Eq.trans ?_ hR.symm
  ring

private theorem accelerationToCylinder_eq_of_rateEval_eq (s : ℕ) (v w : RateSource)
    (h : ∀ θ x, rateEval s 0 θ x v = rateEval s 0 θ x w) :
    accelerationToCylinder s v = accelerationToCylinder s w := by
  have hEq := evalMode_injective_ae 0 (intersectionDensity_measurable s v)
    (intersectionDensity_measurable s w) (normL1_finite s v.val.1) (normL1_finite s w.val.1) h
  apply Lp.ext
  exact (accelerationToCylinder_ae s v).trans
    ((cylinder_ae_of_mode (intersectionDensity_measurable s v)
      (intersectionDensity_measurable s w) hEq).trans (accelerationToCylinder_ae s w).symm)

/-- The nonconstant source of the undivided coefficient, using the same
Taylor sums as in the attained velocity equation. -/
def undividedCoefficientTail {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    (s : ℕ) (a : ReducedComponent → HarmonicLp 1) (i : ReducedCoefficient) : HarmonicLp 1 :=
  let B := (sourceTaylorExpansion s (coordinateTaylorCoefficient M.series)).sum a
  let C := coefficientTail P s a i
  C + (reducedCoefficient c i 0 : ℂ) • B + sourceProductCLM s B C

/-- The exact real analytic coefficient represented by this Fourier
source, including its original flat scalar. -/
theorem evalMode_undividedCoefficientTail {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (s : ℕ) (Q θ : ℝ) (x : Space3)
    {a : ReducedComponent → HarmonicLp 1} (ha : P.Fits s a) (hm : M.Fits s a)
    (z : ReducedComponent → ℝ) (hread : ∀ j, evalMode Q (sourceDensity s (a j)) θ x = (z j : ℂ))
    (i : ReducedCoefficient) (hz : z ∈ eball (0 : ReducedComponent → ℝ) (P.radius i))
    (hzM : z ∈ eball (0 : ReducedComponent → ℝ) M.radius) :
    (reducedCoefficient c i 0 : ℂ) +
      evalMode Q (sourceDensity s (undividedCoefficientTail P M s a i)) θ x =
        ((-reducedInverse z 0 0 * reducedCoefficient c i z : ℝ) : ℂ) := by
  let B := (sourceTaylorExpansion s (coordinateTaylorCoefficient M.series)).sum a
  let C := coefficientTail P s a i
  let E := sourceEval s Q θ x
  let K : ℂ := reducedCoefficient c i 0
  have hC : K + E C = (reducedCoefficient c i z : ℂ) :=
    coefficientTail_eval P s Q θ x ha z hread i hz
  have hB : E B = (reducedMassPerturbation z : ℂ) := cylinderMassTail_eval M s Q θ x hm z hread hzM
  change K + E (C + K • B + sourceProductCLM s B C) = _
  calc
    _ = (1 + E B) * (K + E C) := sourceEval_undivided s Q θ x B C K
    _ = _ := by rw [hC, hB, reducedMassPerturbation]; push_cast; ring

private theorem accelerationToCylinder_undivided_apply {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (s : ℕ) (a : ReducedComponent → HarmonicLp 1)
    (i : ReducedCoefficient) (v : RateSource) :
    let B := (sourceTaylorExpansion s (coordinateTaylorCoefficient M.series)).sum a
    let F := applyCoefficient P s a i v
    accelerationToCylinder s (F + multiplyCoefficient s B F) =
      (reducedCoefficient c i 0 : ℂ) • accelerationToCylinder s v +
        cylinderConvolution (normalizedCylinderCoefficient s (undividedCoefficientTail P M s a i))
          (accelerationToCylinder s v) := by
  intro B F
  let T := undividedCoefficientTail P M s a i
  let C := coefficientTail P s a i
  let K : ℂ := reducedCoefficient c i 0
  have hOut : accelerationToCylinder s (K • v + multiplyCoefficient s T v) =
      K • accelerationToCylinder s v +
        cylinderConvolution (normalizedCylinderCoefficient s T) (accelerationToCylinder s v) :=
    ((accelerationToCylinder s).map_add _ _).trans
      (congrArg₂ (· + ·) ((accelerationToCylinder s).map_smul _ _)
        (accelerationToCylinder_multiplyCoefficient s T v))
  exact (accelerationToCylinder_eq_of_rateEval_eq s _ _ (fun θ x =>
    rateEval_undivided s θ x B C K v)).trans hOut

/-- The unprojected numerator has the exact undivided principal and
quadratic coefficients. Its gradient jets still carry the original cutoff;
there is no extra cutoff inside a coefficient product. -/
theorem cylinderBeforeDivision_eq_undividedRows {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (s n : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1)
    (u : CylinderReducedState) (j : ReducedComponent) :
    let A := configurationSources s n a u
    let C (i : ReducedCoefficient) := normalizedCylinderCoefficient s (undividedCoefficientTail P M s A i)
    let D (i : Axis) (b : Index) := cylinderCutDerivative Q n i (u (.inr (b,j)))
    let L (k l : ReducedRate) := accelerationToCylinder s (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l))
    cylinderBeforeDivision P M s n Q a u j =
      (∑ i : Axis, ∑ b : Index, ((reducedPrincipal 0 i b : ℂ) • D i b +
        cylinderConvolution (C (.inl (i,b))) (D i b))) +
      ∑ k : ReducedRate, ∑ l : ReducedRate, ((reducedQuadratic c 0 j k l : ℂ) • L k l +
        cylinderConvolution (C (.inr (j,k,l))) (L k l)) := by
  intro A C D L
  let B := (sourceTaylorExpansion s (coordinateTaylorCoefficient M.series)).sum A
  let T (i : ReducedCoefficient) (v : RateSource) := applyCoefficient P s A i v
  let F : RateSource →L[ℂ] CylinderL2 := (accelerationToCylinder s).comp
    (ContinuousLinearMap.id ℂ RateSource + multiplyCoefficient s B)
  have hF (i : ReducedCoefficient) (v : RateSource) :
      F (T i v) = (reducedCoefficient c i 0 : ℂ) • accelerationToCylinder s v +
        cylinderConvolution (C i) (accelerationToCylinder s v) :=
    (by
      change accelerationToCylinder s _ = _
      exact accelerationToCylinder_undivided_apply P M s A i v)
  have hMap (x : RateSource) : F x = accelerationToCylinder s (x + multiplyCoefficient s B x) := by
    simp only [F, ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply]
  have hBefore : cylinderBeforeDivision P M s n Q a u j = F (cylinderReducedAcceleration P s n Q a u j) :=
    (cylinderBeforeDivision_eq_source P M s n Q a u j).trans (hMap _).symm
  let U (i : Axis) (b : Index) := T (.inl (i,b)) (sourceRateDerivative s n Q u i (b,j))
  let V (k l : ReducedRate) := T (.inr (j,k,l))
    (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l))
  have hAcc : cylinderReducedAcceleration P s n Q a u j = (∑ i, ∑ b, U i b) + ∑ k, ∑ l, V k l := rfl
  have hTerms {ι κ : Type} [Fintype ι] [Fintype κ] (W : ι → κ → RateSource) :
      F (∑ i, ∑ b, W i b) = ∑ i, ∑ b, F (W i b) :=
    (map_sum F _ _).trans (Finset.sum_congr rfl fun i _ => map_sum F _ _)
  have hExpand : F ((∑ i, ∑ b, U i b) + ∑ k, ∑ l, V k l) =
      (∑ i, ∑ b, F (U i b)) + ∑ k, ∑ l, F (V k l) :=
    (F.map_add _ _).trans (congrArg₂ (· + ·) (hTerms U) (hTerms V))
  have hPrincipal : (∑ i, ∑ b, F (U i b)) =
      ∑ i : Axis, ∑ b : Index, ((reducedPrincipal 0 i b : ℂ) • D i b +
        cylinderConvolution (C (.inl (i,b))) (D i b)) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro b _
    have hDv : accelerationToCylinder s (sourceRateDerivative s n Q u i (b,j)) = D i b :=
      (accelerationToCylinder_cutToRate s n (D i b)).trans (cylinderCut_cutDerivative Q n i _)
    exact (hF (.inl (i,b)) _).trans (congrArg (fun v : CylinderL2 =>
      (reducedPrincipal 0 i b : ℂ) • v + cylinderConvolution (C (.inl (i,b))) v) hDv)
  have hQuadratic : (∑ k, ∑ l, F (V k l)) =
      ∑ k : ReducedRate, ∑ l : ReducedRate, ((reducedQuadratic c 0 j k l : ℂ) • L k l +
        cylinderConvolution (C (.inr (j,k,l))) (L k l)) :=
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => hF (.inr (j,k,l)) _
  exact ((hBefore.trans (congrArg F hAcc)).trans hExpand).trans (congrArg₂ (· + ·) hPrincipal hQuadratic)

end QG.Scalar.Geometry.AuxiliaryPrice
