import QG.Scalar.Integration.Calibration.RegisteredCalibrationEnergy
import QG.Scalar.Integration.Calibration.RegisteredCalibrationBranch
import QG.Scalar.Geometry.Normalization.FixedCalibration
import QG.Scalar.Geometry.Normalization.RecenterWeighted

/-! The physical recentering budget applies to the already selected receiver. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness QG.Approximation
open Canonical.BH.Calibration QG.Scalar.Geometry QG.Scalar.Geometry.DifferenceProof

set_option autoImplicit false

set_option maxHeartbeats 1000000 in
/-- The selected native difference has one weighted physical recentering
bound at each fixed label order and stage on a compact date set. The blank branch
has zero recentering, and the bound holds at every positive radius. -/
theorem nativeRecentering_weighted_uniform {c : Constants} (x : Realized c)
    {S : ScalarModel.BH.Shape} {width J : ℝ} {g : ScalarModel.BH.Geometry S width}
    (A : Canonical.BH.Continuation g J) (n : ℕ)
    (K : Set ℝ) (hK : IsCompact K) (j : ℕ)
    (iso : ∀ a, normAmp (A.y a) = 0 →
      ∀ f, Amplitude f → normAmp ((A.tangent a prior.date).direct f) = normAmp f)
    (reg : ∀ a, normAmp (A.y a) ≠ 0 → ∀ j : Fin (prior.count n),
      SmoothEnergy (toEnergy units ((A.tangent a prior.date).inverse (prior.e j))) ∧
      SmoothEnergy (toEnergy units ((A.tangent a prior.date).inverse (Complex.I • prior.e j)))) :
    ∃ C ≥ (0 : ℝ), ∀ a ∈ K, ∀ R > (0 : ℝ), ∀ s : Amp,
      recentered (nativeCalibrationDifference A prior a n (iso a) (reg a)) x R s →
        normAmp (weightAmp (labelWeight j) (dilate (length c R) s)) ≤ C := by
  obtain ⟨L, _, hInv⟩ := continuation_prior_inverse_norm A hK
  obtain ⟨C, hC, hBound⟩ := recentered_weighted_norm_budget x j
  let N := (2 + (prior.count n : ℝ) * L ^ 2) * L
  refine ⟨C * (prior.count n : ℝ) * N ^ 2, by positivity, fun a ha R hR s hs => ?_⟩
  have hLength : 0 < length c R := mul_pos hR (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))
  let D := nativeCalibrationDifference A prior a n (iso a) (reg a)
  refine (hBound D hLength hs).trans ?_
  have hSum : (∑ i, |D.weight i| * normAmp (D.dir i) ^ 2) ≤ (prior.count n : ℝ) * N ^ 2 := by
    by_cases hBlank : normAmp (A.y a) = 0
    · have hD : D = isometricCovarianceDifference prior n (A.tangent a prior.date) (iso a hBlank) := by
        unfold D nativeCalibrationDifference
        rw [dite_eq_left hBlank]
      rw [hD]
      simp only [isometricCovarianceDifference]
      positivity
    · let V := covarianceDifference prior n (A.tangent a prior.date) (reg a hBlank)
      have hD : D = V := by
        unfold D V nativeCalibrationDifference
        rw [dite_eq_right hBlank]
      rw [hD]
      have hDir : ∀ i : Fin V.size, normAmp (V.dir i) ≤ N :=
        covarianceDifference_amplitudeBound prior n (A.tangent a prior.date) (reg a hBlank)
          (fun i => hInv a ha i)
      change (∑ i, |V.weight i| * normAmp (V.dir i) ^ 2) ≤ (prior.count n : ℝ) * N ^ 2
      calc
        _ ≤ ∑ i, |V.weight i| * N ^ 2 := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hDir i) 2)
            (abs_nonneg _)
        _ = _ := by rw [← Finset.sum_mul, covarianceDifference_totalWeight]
  exact (mul_le_mul_of_nonneg_left hSum hC.le).trans_eq (by ring)

set_option maxHeartbeats 1200000 in
/-- One recentering price applies to both selected controls, for every
positive physical radius at the original fixed stage. -/
theorem RegisteredPair.pairedGaussianRecentering_weighted_uniform_native
    {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
    {F : FactorFamily (elementaryBoundary c)}
    {p : CutPlan F.finalLaws P m} {q : CutPlan F.stopLaws P k}
    {o s : OperatingData completedHilbert} {J : ℝ} {barrier : Barrier}
    (B : Canonical.BH.System (Fields.field F.finalLaws p o) (registeredFactors F p o) J barrier)
    (h : RegisteredPair F p q o s)
    (iso : ∀ i a, normAmp ((B.pair.ref i).evolution.y a) = 0 →
      ∀ f, Amplitude f → normAmp (((B.pair.ref i).evolution.tangent a prior.date).direct f) = normAmp f)
    (reg : ∀ i a n, normAmp ((B.pair.ref i).evolution.y a) ≠ 0 → ∀ j : Fin (prior.count n),
      SmoothEnergy (toEnergy units (((B.pair.ref i).evolution.tangent a prior.date).inverse (prior.e j))) ∧
      SmoothEnergy (toEnergy units (((B.pair.ref i).evolution.tangent a prior.date).inverse
        (Complex.I • prior.e j))))
    (M : ∀ i a, ℕ → Branch ((B.pair.ref i).evolution.y a) ((B.pair.ref i).evolution.a a))
    (v : Bool → ℝ → ℕ → Amp)
    (hScale : ∀ i a n, scaleGen (toAmp units ((B.pair.ref i).evolution.y a)) (v i a n))
    (hSmooth : ∀ i a n, SmoothEnergy (toEnergy units (v i a n)))
    (K : Bool → Set ℝ) (hK : ∀ i, IsCompact (K i)) (n j : ℕ) :
    let D := fun i a n => nativeCalibrationDifference (B.pair.ref i).evolution prior a n (iso i a) (reg i a n)
    ∃ C ≥ (0 : ℝ), ∀ i a, a ∈ K i → ∀ R > (0 : ℝ),
      normAmp (weightAmp (labelWeight j) (dilate (length c R)
        (RegisteredPair.pairedGaussianRecentering B h D M v hScale hSmooth i a n R))) ≤ C := by
  intro D
  let x := finalCut F p o
  obtain ⟨Bf, hBf, hf⟩ := nativeRecentering_weighted_uniform x (B.pair.ref false).evolution
    n (K false) (hK false) j (iso false) (fun a => reg false a n)
  obtain ⟨Bt, hBt, ht⟩ := nativeRecentering_weighted_uniform x (B.pair.ref true).evolution
    n (K true) (hK true) j (iso true) (fun a => reg true a n)
  refine ⟨max Bf Bt, hBf.trans (le_max_left _ _), fun i a ha R hR => ?_⟩
  have hRec := RegisteredPair.pairedGaussianRecentering_spec B h D M v hScale hSmooth hR i a n
  cases i
  · exact (hf a ha R hR _ hRec).trans (le_max_left _ _)
  · exact (ht a ha R hR _ hRec).trans (le_max_right _ _)

end QG.Scalar.Integration
