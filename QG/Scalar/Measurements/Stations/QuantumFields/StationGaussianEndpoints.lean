import QG.Scalar.Measurements.Stations.QuantumFields.StationGaussianSum

/-! Gaussian averaging of the endpoint difference of a finite character sum. -/

noncomputable section

open MeasureTheory
open QG.Boson GaussianPolynomial

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {n : ℕ}

private theorem stationGaussianChar_smul (s : ℝ) (p x : Fin n → ℝ) :
    gaussChar p (s • x) = gaussChar (s • p) x := by
  simp only [gaussChar, Pi.smul_apply, smul_eq_mul, mul_left_comm, mul_assoc]

private theorem stationGaussianEnvelope_sqrt_three (p : Fin n → ℝ) :
    envelope (Real.sqrt 3 • p) = envelope p ^ 3 := by
  unfold envelope
  rw [← Complex.exp_nat_mul]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ)),
    ← Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_ofNat, Nat.cast_ofNat]
  ring

/-- The endpoint difference after three Gaussian averages is controlled
by the pointwise difference from the original endpoint. -/
theorem stationGaussianEndpoint_norm_le
    {ι E V : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (v : Fin n → E) (p : ι → Fin n → ℝ) (a : ι → V) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t, ‖(∑ i, gaussChar (p i) t • a i) - ∑ i, a i‖ ≤
      K * ‖∑ j, t j • v j‖) :
    ‖(∑ i, (envelope (p i)) ^ 3 • a i) - ∑ i, a i‖ ≤
      3 * K * Real.sqrt (∑ j, ‖v j‖ ^ 2) := by
  let q (i : ι) := Real.sqrt 3 • p i
  let f (x : Fin n → ℝ) : V := (∑ i, gaussChar (q i) x • a i) - ∑ i, a i
  have hterm (i : ι) : Integrable (fun x => gaussChar (q i) x • a i) (gaussLaw 0) := by
    obtain ⟨hm, M, hM⟩ := gaussBB (q i)
    have hchar : Integrable (gaussChar (q i)) (gaussLaw 0) :=
      (integrable_const M).mono' hm.aestronglyMeasurable (ae_of_all _ hM)
    exact hchar.smul_const _
  have hsum : Integrable (fun x => ∑ i, gaussChar (q i) x • a i) (gaussLaw 0) :=
    integrable_finsetSum _ fun i _ => hterm i
  have hf : Integrable f (gaussLaw 0) := hsum.sub (integrable_const _)
  have hmean : (∫ x, f x ∂gaussLaw 0) =
      (∑ i, (envelope (p i)) ^ 3 • a i) - ∑ i, a i := by
    unfold f
    rw [integral_sub hsum (integrable_const _), integral_finsetSum _ (fun i _ => hterm i)]
    simp_rw [integral_smul_const, char_zero_mean, q, stationGaussianEnvelope_sqrt_three]
    simp
  have hpoint (x : Fin n → ℝ) :
      ‖f x‖ ≤ (K * Real.sqrt 3) * ‖∑ j, x j • v j‖ := by
    have hprobe : (∑ j, (Real.sqrt (3 : ℝ) • x) j • v j) =
        Real.sqrt 3 • ∑ j, x j • v j := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
    simpa only [f, q, stationGaussianChar_smul, hprobe, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc] using hbound (Real.sqrt 3 • x)
  obtain ⟨hprobe, hnorm⟩ := stationGaussianVector_integrable_bound v
  have hcoef : K * Real.sqrt 3 ≤ 3 * K := by
    rw [mul_comm 3 K]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr (by norm_num)) hK
  calc
    _ = ‖∫ x, f x ∂gaussLaw 0‖ := by rw [hmean]
    _ ≤ ∫ x, ‖f x‖ ∂gaussLaw 0 := norm_integral_le_integral_norm f
    _ ≤ ∫ x : Fin n → ℝ, (K * Real.sqrt 3) * ‖∑ j, x j • v j‖ ∂gaussLaw 0 :=
      integral_mono hf.norm (hprobe.norm.const_mul _) hpoint
    _ = (K * Real.sqrt 3) * (∫ x : Fin n → ℝ, ‖∑ j, x j • v j‖ ∂gaussLaw 0) :=
      integral_const_mul _ _
    _ ≤ (K * Real.sqrt 3) * Real.sqrt (∑ j, ‖v j‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hnorm (mul_nonneg hK (Real.sqrt_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)

end QG.Scalar.Measurements.Stations
