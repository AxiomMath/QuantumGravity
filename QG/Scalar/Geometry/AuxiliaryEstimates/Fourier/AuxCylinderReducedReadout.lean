import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout

/-! The unprojected acceleration reconstructed from the weighted source
products agrees with the physical reduced acceleration. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxHeartbeats 1000000

local instance cylinderReducedReadoutLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem normL1_finite (s : ℕ) (f : HarmonicLp 1) :
    modeSourceNorm s 1 (sourceDensity s f) < ∞ := by
  rw [modeSourceNorm_sourceDensity]
  exact enorm_lt_top

private def sourceEval (s : ℕ) (Q θ : ℝ) (x : Space3) : HarmonicLp 1 →ₗ[ℂ] ℂ where
  toFun f := evalMode Q (sourceDensity s f) θ x
  map_add' f g := by
    rw [evalMode_congr_ae Q θ x (sourceDensity_add s f g)]
    let F : Fin 2 → ModeDensity := ![sourceDensity s f, sourceDensity s g]
    have hf (i : Fin 2) (l : ℤ) : AEStronglyMeasurable (F i l) volume := by
      fin_cases i
      · exact (sourceDensity_measurable s f l).aestronglyMeasurable
      · exact (sourceDensity_measurable s g l).aestronglyMeasurable
    have hc (i : Fin 2) : modeSourceNorm s 1 (F i) < ∞ := by
      fin_cases i
      · exact normL1_finite s f
      · exact normL1_finite s g
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, F]
      using evalMode_sum F Q θ x hf hc
  map_smul' a f := by
    rw [evalMode_congr_ae Q θ x (sourceDensity_smul s a f)]
    exact evalMode_const_mul Q θ x a (sourceDensity s f)

private def rateEval (s : ℕ) (Q θ : ℝ) (x : Space3) : RateSource →ₗ[ℂ] ℂ :=
  (sourceEval s Q θ x).comp (firstSourceCLM 2).toLinearMap

private theorem multiplyCoefficient_eval (s : ℕ) (Q θ : ℝ) (x : Space3)
    (a : HarmonicLp 1) (v : RateSource) :
    rateEval s Q θ x (multiplyCoefficient s a v) =
      sourceEval s Q θ x a * rateEval s Q θ x v := by
  change evalMode Q (intersectionDensity s
    (mixedSourceProductCLM s (normalizedModeYoung_L2 s) (diagonalSourceCLM a) v)) θ x = _
  rw [evalMode_congr_ae Q θ x (intersectionDensity_mixedSourceProductCLM s
    (normalizedModeYoung_L2 s) (diagonalSourceCLM a) v)]
  exact normalizedModeProduct_eval Q θ x (fun l => (sourceDensity_measurable s a l).aestronglyMeasurable)
    (fun l => (intersectionDensity_measurable s v l).aestronglyMeasurable)
    (normL1_finite s a) (normL1_finite s v.val.1)

private theorem rateProduct_eval (s : ℕ) (Q θ : ℝ) (x : Space3) (v w : RateSource) :
    rateEval s Q θ x (rateProductL2 s v w) = rateEval s Q θ x v * rateEval s Q θ x w := by
  change evalMode Q (intersectionDensity s (rateProductL2 s v w)) θ x = _
  rw [evalMode_congr_ae Q θ x (rateProductL2_density s v w)]
  exact normalizedModeProduct_eval Q θ x
    (fun l => (intersectionDensity_measurable s v l).aestronglyMeasurable)
    (fun l => (intersectionDensity_measurable s w l).aestronglyMeasurable)
    (normL1_finite s v.val.1) (normL1_finite s w.val.1)

private theorem coefficientTail_eval {c : Constants} (P : ReducedTaylorData c) (s : ℕ)
    (Q θ : ℝ) (x : Space3) {a : ReducedComponent → HarmonicLp 1} (ha : P.Fits s a)
    (z : ReducedComponent → ℝ) (hread : ∀ j, sourceEval s Q θ x (a j) = (z j : ℂ))
    (i : ReducedCoefficient) (hz : z ∈ eball (0 : ReducedComponent → ℝ) (P.radius i)) :
    (reducedCoefficient c i 0 : ℂ) + sourceEval s Q θ x (coefficientTail P s a i) =
      (reducedCoefficient c i z : ℂ) := by
  let f (j : ReducedComponent) := sourceDensity s (a j)
  have hrad := (P.inner_lt i).trans_le (P.hasSeries i).r_le
  have hmajor := coordinateTaylorMajorant_lt_top s (P.series i) (f := f) (h := ‖a‖ₑ)
    (fun j => by
      rw [show f j = sourceDensity s (a j) from rfl, modeSourceNorm_sourceDensity]
      exact enorm_le_iff_norm_le.mpr (norm_le_pi_norm a j))
    enorm_lt_top (ha i).le (P.inner_pos i) hrad
  have he := (sourceTaylorSum_smooth_and_density s (P.series i) a (P.inner_pos i) hrad (ha i)).2
  change (reducedCoefficient c i 0 : ℂ) + evalMode Q (sourceDensity s
    ((sourceTaylorExpansion s (coordinateTaylorCoefficient (P.series i))).sum a)) θ x = _
  rw [evalMode_congr_ae Q θ x he]
  exact evalMode_formalTaylor s (P.hasSeries i) hz Q θ x
    (fun j => sourceDensity_measurable s (a j)) (fun j => normL1_finite s (a j)) hread hmajor

private theorem applyCoefficient_eval {c : Constants} (P : ReducedTaylorData c) (s : ℕ)
    (Q θ : ℝ) (x : Space3) {a : ReducedComponent → HarmonicLp 1} (ha : P.Fits s a)
    (z : ReducedComponent → ℝ) (hread : ∀ j, sourceEval s Q θ x (a j) = (z j : ℂ))
    (i : ReducedCoefficient) (hz : z ∈ eball (0 : ReducedComponent → ℝ) (P.radius i)) (v : RateSource) :
    rateEval s Q θ x (applyCoefficient P s a i v) =
      (reducedCoefficient c i z : ℂ) * rateEval s Q θ x v := by
  let E := rateEval s Q θ x
  let C : ℂ := reducedCoefficient c i 0
  let T := coefficientTail P s a i
  let M := multiplyCoefficient s T v
  change E (C • v + M) = _
  calc
    E (C • v + M) = C * E v + E M := by simp
    _ = (C + sourceEval s Q θ x T) * E v := by
      rw [show E M = sourceEval s Q θ x T * E v from multiplyCoefficient_eval s Q θ x T v, add_mul]
    _ = _ := congrArg (fun A : ℂ => A * E v) (coefficientTail_eval P s Q θ x ha z hread i hz)

/-- Before the outer projection, the density for the velocity equation
reconstructs precisely the pointwise reduced Einstein–scalar acceleration. -/
theorem eval_cylinderReducedAcceleration {c : Constants} (P : ReducedTaylorData c)
    (s n : ℕ) (Q θ : ℝ) (x : Space3) (a : ReducedComponent → HarmonicLp 1)
    (u : CylinderReducedState) (j : ReducedComponent)
    (z : ReducedComponent → ℝ) (w : ReducedRate → ℝ) (m : Axis → Index → ℝ)
    (ha : P.Fits s (configurationSources s n a u))
    (hz : ∀ i, z ∈ eball (0 : ReducedComponent → ℝ) (P.radius i))
    (hval : ∀ j, evalMode Q (sourceDensity s (configurationSources s n a u j)) θ x = (z j : ℂ))
    (hrate : ∀ k, evalMode Q (intersectionDensity s (sourceRate s n u k)) θ x = (w k : ℂ))
    (hderiv : ∀ i b, evalMode Q (intersectionDensity s (sourceRateDerivative s n Q u i (b, j))) θ x =
      (m i b : ℂ)) :
    evalMode Q (intersectionDensity s (cylinderReducedAcceleration P s n Q a u j)) θ x =
      (reducedAcceleration c z j w m : ℂ) := by
  have hv (j : ReducedComponent) : sourceEval s Q θ x (configurationSources s n a u j) = (z j : ℂ) := hval j
  have hw (k : ReducedRate) : rateEval s Q θ x (sourceRate s n u k) = (w k : ℂ) := hrate k
  have hm (i : Axis) (b : Index) :
      rateEval s Q θ x (sourceRateDerivative s n Q u i (b, j)) = (m i b : ℂ) := hderiv i b
  change rateEval s Q θ x (cylinderReducedAcceleration P s n Q a u j) = _
  simp only [cylinderReducedAcceleration, map_add, map_sum, reducedAcceleration, Complex.ofReal_add,
    Complex.ofReal_sum, Complex.ofReal_mul]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by
      rw [applyCoefficient_eval P s Q θ x ha z hv _ (hz _), hm]
      rfl
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
      rw [applyCoefficient_eval P s Q θ x ha z hv _ (hz _), rateProduct_eval, hw, hw]
      rfl

private theorem cylinderMassTail_eval (M : ReducedMassTaylor) (s : ℕ)
    (Q θ : ℝ) (x : Space3) {a : ReducedComponent → HarmonicLp 1} (ha : M.Fits s a)
    (z : ReducedComponent → ℝ) (hread : ∀ j, sourceEval s Q θ x (a j) = (z j : ℂ))
    (hz : z ∈ eball (0 : ReducedComponent → ℝ) M.radius) :
    sourceEval s Q θ x ((sourceTaylorExpansion s (coordinateTaylorCoefficient M.series)).sum a) =
      (reducedMassPerturbation z : ℂ) := by
  let f (j : ReducedComponent) := sourceDensity s (a j)
  have hrad := M.inner_lt.trans_le M.hasSeries.r_le
  have hmajor := coordinateTaylorMajorant_lt_top s M.series (f := f) (h := ‖a‖ₑ)
    (fun j => by
      rw [show f j = sourceDensity s (a j) from rfl, modeSourceNorm_sourceDensity]
      exact enorm_le_iff_norm_le.mpr (norm_le_pi_norm a j))
    enorm_lt_top ha.le M.inner_pos hrad
  have he := (sourceTaylorSum_smooth_and_density s M.series a M.inner_pos hrad ha).2
  change evalMode Q (sourceDensity s ((sourceTaylorExpansion s
    (coordinateTaylorCoefficient M.series)).sum a)) θ x = _
  rw [evalMode_congr_ae Q θ x he]
  simpa only [reducedMassPerturbation_zero, Complex.ofReal_zero, zero_add] using
    evalMode_formalTaylor s M.hasSeries hz Q θ x (fun j => sourceDensity_measurable s (a j))
      (fun j => normL1_finite s (a j)) hread hmajor

/-- Before projection the numerator of the compressed velocity equation
reconstructs the pointwise undivided reduced source. -/
theorem eval_cylinderBeforeDivision {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (s n : ℕ) (Q θ : ℝ) (x : Space3)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent)
    (z : ReducedComponent → ℝ) (w : ReducedRate → ℝ) (m : Axis → Index → ℝ)
    (ha : P.Fits s (configurationSources s n a u))
    (hm : M.Fits s (configurationSources s n a u))
    (hz : ∀ i, z ∈ eball (0 : ReducedComponent → ℝ) (P.radius i))
    (hzM : z ∈ eball (0 : ReducedComponent → ℝ) M.radius)
    (hval : ∀ k, evalMode Q (sourceDensity s (configurationSources s n a u k)) θ x = (z k : ℂ))
    (hrate : ∀ k, evalMode Q (intersectionDensity s (sourceRate s n u k)) θ x = (w k : ℂ))
    (hderiv : ∀ i b, evalMode Q (intersectionDensity s (sourceRateDerivative s n Q u i (b, j))) θ x =
      (m i b : ℂ)) :
    ∃ f : RateSource, cylinderBeforeDivision P M s n Q a u j = accelerationToCylinder s f ∧
      evalMode Q (intersectionDensity s f) θ x =
        ((-reducedInverse z 0 0 * reducedAcceleration c z j w m : ℝ) : ℂ) := by
  let f := cylinderReducedAcceleration P s n Q a u j
  let b := (sourceTaylorExpansion s (coordinateTaylorCoefficient M.series)).sum
    (configurationSources s n a u)
  let E := rateEval s Q θ x
  refine ⟨f + multiplyCoefficient s b f, cylinderBeforeDivision_eq_source P M s n Q a u j, ?_⟩
  have hF : E f = (reducedAcceleration c z j w m : ℂ) :=
    eval_cylinderReducedAcceleration P s n Q θ x a u j z w m ha hz hval hrate hderiv
  have hM : sourceEval s Q θ x b = (reducedMassPerturbation z : ℂ) :=
    cylinderMassTail_eval M s Q θ x hm z hval hzM
  change E (f + multiplyCoefficient s b f) = _
  rw [map_add, multiplyCoefficient_eval, hF, hM, reducedMassPerturbation]
  push_cast
  ring

end QG.Scalar.Geometry.AuxiliaryPrice
