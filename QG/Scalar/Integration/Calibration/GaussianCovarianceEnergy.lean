import QG.Scalar.Integration.Calibration.NativeGaussianInputPower
import QG.Scalar.Integration.Calibration.RegisteredCalibrationBranch

/-! The vacuum-subtracted quadrature trace and weighted norms on the
original signed covariance directions. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness Canonical.BH.Calibration
open QG.Scalar.Geometry QG.Scalar.Geometry.DifferenceProof QG.Scalar.Geometry.PriorGaussian

set_option autoImplicit false

/-- The two quadratures remove the vacuum exactly. The remaining test
is a signed sum of squared complex overlaps of the actual directions. -/
theorem gaussian_quadratureExcess_eq_covarianceRays {p : Prior} {n : ℕ} {S : Tangent}
    (D : Difference p n S) {g : Amp} (hg : Amplitude g) :
    (gaussian p n S g + gaussian p n S (Complex.I • g) - 2 * normAmp g ^ 2) / 4 =
      ∑ i, D.weight i * ‖pairAmp (D.dir i) g‖ ^ 2 := by
  have hgI := amplitude_smul Complex.I hg
  have hNormI : normAmp (Complex.I • g) = normAmp g := by
    rw [← ampLp_norm hgI, ampLp_smul _ hg, norm_smul, Complex.norm_I, one_mul, ampLp_norm hg]
  have hCorr : ∀ i : Fin D.size,
      (signal (D.dir i) g ^ 2 + signal (D.dir i) (Complex.I • g) ^ 2) / 4 =
        ‖pairAmp (D.dir i) g‖ ^ 2 := by
    intro i
    simp only [signal, pair_smul_right, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul,
      one_mul, zero_add]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  calc
    _ = ((gaussian p n S g - normAmp g ^ 2) +
        (gaussian p n S (Complex.I • g) - normAmp (Complex.I • g) ^ 2)) / 4 := by
      rw [hNormI]
      ring
    _ = _ := by
      rw [D.square g hg, D.square (Complex.I • g) hgI, ← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_add, mul_div_assoc, hCorr i]

/-- The absolutely weighted one-body trace bound before physical dilation.
It uses the actual signed directions, including when their span loses rank. -/
def covarianceRayOccupation {p : Prior} {n : ℕ} {S : Tangent}
    (D : Difference p n S) (ħ : ℝ) (m : ℕ) : ℝ≥0∞ :=
  ∑ i, ENNReal.ofReal |D.weight i| *
    ∫⁻ k : Space3, ENNReal.ofReal ((ħ * ‖k‖) ^ (2 * (2 * m + 1)) * ScalarModel.sq (D.dir i) k)

private theorem rayEnergyMoment_le_xNorm {f : Amp} (hf : SmoothEnergy (toEnergy units f))
    {ħ : ℝ} (hħ : 0 ≤ ħ) (j : ℕ) (hj : 0 < j) :
    (∫⁻ k : Space3, ENNReal.ofReal ((ħ * ‖k‖) ^ (2 * j) * ScalarModel.sq f k)) ≤
      ENNReal.ofReal (ħ ^ (2 * j) * xNorm j (toEnergy units f) ^ 2) := by
  let v := xWeight j (toEnergy units f)
  have hv : Amplitude v := hf j
  have hSq (k : Space3) : ScalarModel.sq v k = bracket k ^ (2 * j) * (‖k‖ * ScalarModel.sq f k) := by
    simp only [v, ScalarModel.sq, xWeight, toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum]
    change (bracket k ^ j) ^ 2 * ((Real.sqrt (1 * ‖k‖)) ^ 2 * ∑ i, ‖f k i‖ ^ 2) = _
    rw [one_mul, Real.sq_sqrt (norm_nonneg _), ← pow_mul, Nat.mul_comm j 2]
  have hI : Integrable (ScalarModel.sq v) volume :=
    integrable_finsetSum _ (fun i _ => Recognition.sqInt (hv.1 i))
  have hReal : (∫ k, ScalarModel.sq v k) = xNorm j (toEnergy units f) ^ 2 := by
    change (∫ k, ScalarModel.sq v k) = normAmp v ^ 2
    rw [← pairSelfRe hv]
    simp only [pairAmp, ScalarModel.sq, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
      integral_complex_ofReal, Complex.ofReal_re]
  have hP : 0 ≤ ħ ^ (2*j) := pow_nonneg hħ _
  have hIp := hI.const_mul (ħ ^ (2*j))
  rw [← hReal, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal hIp
    (ae_of_all _ fun k => mul_nonneg hP (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
  apply lintegral_mono
  intro k
  have hbr : ‖k‖ ≤ bracket k := by
    rw [bracket, Real.le_sqrt (norm_nonneg _) (by positivity)]
    linarith
  have hbr₁ : 1 ≤ bracket k := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hpow : ‖k‖ ^ (2*j) ≤ ‖k‖ * bracket k ^ (2*j) := by
    nth_rw 1 [show 2*j = (2*j-1)+1 by omega, pow_succ, mul_comm (‖k‖ ^ (2*j-1))]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hbr _).trans
      (pow_le_pow_right₀ hbr₁ (by omega))) (norm_nonneg _)
  apply ENNReal.ofReal_le_ofReal
  rw [hSq, mul_pow]
  calc
    _ ≤ ħ ^ (2*j) * ((‖k‖ * bracket k ^ (2*j)) * ScalarModel.sq f k) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hpow (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hP
    _ = _ := by ring

/-- Uniform regularity of the original rays yields a bound on their
weighted trace without controlling normalized vectors in their span. -/
theorem covarianceRayOccupation_le_of_dirNorm {p : Prior} {n : ℕ} {S : Tangent}
    (D : Difference p n S) {ħ C E : ℝ} (hħ : 0 ≤ ħ) (m : ℕ)
    (hWeight : (∑ i, |D.weight i|) ≤ C)
    (hDir : ∀ i, xNorm (2*m+1) (toEnergy units (D.dir i)) ≤ E) :
    covarianceRayOccupation D ħ m ≤ ENNReal.ofReal (C * (ħ ^ (2 * (2*m+1)) * E ^ 2)) := by
  unfold covarianceRayOccupation
  calc
    _ ≤ ∑ i, ENNReal.ofReal |D.weight i| * ENNReal.ofReal (ħ ^ (2 * (2*m+1)) * E ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left ?_ zero_le
      refine (rayEnergyMoment_le_xNorm (D.regular i).2 hħ (2*m+1) (by omega)).trans ?_
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hDir i) 2) (pow_nonneg hħ _))
    _ = ENNReal.ofReal ((∑ i, |D.weight i|) * (ħ ^ (2 * (2*m+1)) * E ^ 2)) := by
      simp_rw [← ENNReal.ofReal_mul (abs_nonneg _)]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (abs_nonneg (D.weight i))
        (mul_nonneg (pow_nonneg hħ _) (sq_nonneg E))), Finset.sum_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hWeight (mul_nonneg (pow_nonneg hħ _) (sq_nonneg E)))

/-- The native continuation gives one trace price on a compact date set
from uniform high weighted energy bounds on its inverse prior modes. -/
theorem nativeCalibration_covarianceRayOccupation_uniform {J : ℝ} {P : ScalarModel.BH.Shape}
    {δ : ℝ} {G : ScalarModel.BH.Geometry P δ} (A : Canonical.BH.Continuation G J)
    (K : Set ℝ) (hK : IsCompact K) (n m : ℕ) {ħ E : ℝ} (hħ : 0 ≤ ħ)
    (iso : ∀ a, normAmp (A.y a) = 0 →
      ∀ g, Amplitude g → normAmp ((A.tangent a prior.date).direct g) = normAmp g)
    (reg : ∀ a, normAmp (A.y a) ≠ 0 → ∀ i : Fin (prior.count n),
      SmoothEnergy (toEnergy units ((A.tangent a prior.date).inverse (prior.e i))) ∧
      SmoothEnergy (toEnergy units ((A.tangent a prior.date).inverse (Complex.I • prior.e i))))
    (hInverse : ∀ a ∈ K, normAmp (A.y a) ≠ 0 → ∀ i : Fin (prior.count n),
      xNorm (2*m+1) (toEnergy units ((A.tangent a prior.date).inverse (prior.e i))) ≤ E ∧
      xNorm (2*m+1) (toEnergy units ((A.tangent a prior.date).inverse (Complex.I • prior.e i))) ≤ E) :
    ∃ B ≥ (0 : ℝ), ∀ a ∈ K,
      covarianceRayOccupation (nativeCalibrationDifference A prior a n (iso a) (reg a)) ħ m ≤
        ENNReal.ofReal B := by
  obtain ⟨L, hL, hInv⟩ := continuation_prior_inverse_norm A hK
  let U := (2 + (prior.count n : ℝ) * L ^ 2) * E
  let B := (prior.count n : ℝ) * (ħ ^ (2 * (2*m+1)) * U ^ 2)
  refine ⟨B, by dsimp only [B]; positivity, fun a ha => ?_⟩
  by_cases hZero : normAmp (A.y a) = 0
  · rw [nativeCalibrationDifference, dite_eq_left hZero]
    unfold covarianceRayOccupation
    refine (le_of_eq ?_).trans (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal B)
    exact Finset.sum_eq_zero (s := Finset.univ) (M := ℝ≥0∞)
      (fun (i : Fin 0) _ => Fin.elim0 i)
  · rw [nativeCalibrationDifference, dite_eq_right hZero]
    exact covarianceRayOccupation_le_of_dirNorm _ hħ m
      (covarianceDifference_totalWeight prior n _ (reg a hZero)).le
      (covarianceDifference_directionBound prior n (2*m+1) _ (reg a hZero)
        (fun i => hInv a ha i) (hInverse a ha hZero))

/-- A one-way comparison of the actual native Gaussian occupation with
the absolute covariance trace is sufficient. This comparison is needed
only in the positive physical test weight at the selected order. -/
theorem gaussianWeightedOccupationBound_of_rayTrace {H : Hilbert} {ħ : ℝ} (F : Fock H ħ)
    {p : Prior} {n : ℕ} {S : Bool → ℝ → Tangent} (D : ∀ i a, Difference p n (S i a))
    (K : Bool → Set ℝ) (m : ℕ) {B : ℝ}
    (hPrice : ∀ i a, a ∈ K i → covarianceRayOccupation (D i a) ħ m ≤ ENNReal.ofReal B)
    (hTrace : ∀ i a, a ∈ K i → ∀ (κ : Density (fockCarrier F (carrier (D i a)))),
      (∀ g, Amplitude g → ampLp g ∈ carrier (D i a) →
        κ.read (carrierWeyl F (carrier (D i a)) g) =
          Complex.exp (-(gaussian p n (S i a) g / 2 : ℝ) : ℂ)) →
      weightedOccupation F ⟨fun j => (κ.vec j : H.E), κ.trace_one⟩
        (fun k => (ħ * ‖k‖) ^ (2 * (2*m+1))) ≤ covarianceRayOccupation (D i a) ħ m) :
    GaussianWeightedOccupationBound F D K m B := by
  intro i a ha κ hκ
  exact (hTrace i a ha κ hκ).trans (hPrice i a ha)

end QG.Scalar.Integration
