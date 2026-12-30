import QG.Scalar.Integration.Calibration.GaussianCovarianceEnergy
import QG.Scalar.Fields.Probes.Moments.ResponseEnergyModeParseval

/-! Parseval for the signed covariance trace on the physical one-particle space. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration
open QG.Scalar.Geometry PriorGaussian
open private pair_move_weight from QG.Scalar.Fields.Probes.Moments.ResponseEnergyModeParseval

set_option autoImplicit false

private theorem weightAmp_sqrt_twice {w : Space3 → ℝ} (hw : ∀ k, 0 ≤ w k) (f : Amp) :
    weightAmp (fun k => Real.sqrt (w k)) (weightAmp (fun k => Real.sqrt (w k)) f) =
      weightAmp w f := by
  funext k i
  simp only [weightAmp, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (hw k)]

/-- The test sequence uses a fixed complete physical basis. The data
amplitudes need not be real or belong to the covariance carrier. -/
theorem weightedPriorBasis_pair_hasSum (q : Prior) {w : Space3 → ℝ} (hw : ∀ k, 0 ≤ w k)
    {f g : Amp}
    (hf : Amplitude (weightAmp (fun k => Real.sqrt (w k)) f))
    (hg : Amplitude (weightAmp (fun k => Real.sqrt (w k)) g)) :
    let b (i : ℕ) := weightAmp (fun k => Real.sqrt (w k)) (q.e i)
    HasSum (fun i => conj (pairAmp (b i) f) * pairAmp (b i) g)
      (pairAmp f (weightAmp w g)) := by
  intro b
  obtain ⟨B, hB⟩ := priorBasis q
  have h := B.hasSum_inner_mul_inner (amplitudePoint hf) (amplitudePoint hg)
  rw [amplitudePoint_inner hf hg, pair_move_weight, weightAmp_sqrt_twice hw] at h
  refine h.congr_fun fun i => ?_
  rw [hB i, ← inner_conj_symm, amplitudePoint_inner, amplitudePoint_inner]
  simp only [b, pair_move_weight]

private theorem weightedPriorBasis_norm_hasSum (q : Prior) {w : Space3 → ℝ}
    (hw : ∀ k, 0 ≤ w k) {f : Amp}
    (hf : Amplitude (weightAmp (fun k => Real.sqrt (w k)) f)) :
    HasSum (fun i => ‖pairAmp f (weightAmp (fun k => Real.sqrt (w k)) (q.e i))‖ ^ 2)
      (∫ k, w k * ScalarModel.sq f k) := by
  have h := Complex.hasSum_re (weightedPriorBasis_pair_hasSum q hw hf hf)
  have hIntegral : (pairAmp f (weightAmp w f)).re = ∫ k, w k * ScalarModel.sq f k := by
    unfold pairAmp ScalarModel.sq
    have he (k : Space3) : (∑ a, conj (f k a) * weightAmp w f k a) =
        ((w k * ∑ a, ‖f k a‖ ^ 2 : ℝ) : ℂ) := by
      simp only [weightAmp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sum]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [mul_left_comm, Complex.conj_mul', Complex.ofReal_pow]
    simp_rw [he, integral_complex_ofReal, Complex.ofReal_re]
  rw [hIntegral] at h
  refine h.congr_fun fun i => ?_
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
    ← pair_conj (weightAmp _ _) f, Complex.norm_conj]

/-- The summed excess of the two ordinary quadrature variances is the
signed weighted contraction of the original rays. The finite trace is
allowed to have size zero. -/
theorem gaussian_quadratureTrace_hasSum {p : Prior} {n : ℕ} {S : Tangent}
    (D : Difference p n S) (q : Prior) {w : Space3 → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hTest : ∀ i, Amplitude (weightAmp (fun k => Real.sqrt (w k)) (q.e i)))
    (hDir : ∀ i, Amplitude (weightAmp (fun k => Real.sqrt (w k)) (D.dir i))) :
    let b (i : ℕ) := weightAmp (fun k => Real.sqrt (w k)) (q.e i)
    HasSum (fun i => (gaussian p n S (b i) + gaussian p n S (Complex.I • b i) -
        2 * normAmp (b i) ^ 2) / 4)
      (∑ j, D.weight j * ∫ k, w k * ScalarModel.sq (D.dir j) k) := by
  intro b
  have h (j : Fin D.size) := (weightedPriorBasis_norm_hasSum q hw (hDir j)).mul_left (D.weight j)
  have hSum := hasSum_sum (s := Finset.univ) (fun j _ => h j)
  exact hSum.congr_fun fun i => gaussian_quadratureExcess_eq_covarianceRays D (hTest i)

end QG.Scalar.Integration
