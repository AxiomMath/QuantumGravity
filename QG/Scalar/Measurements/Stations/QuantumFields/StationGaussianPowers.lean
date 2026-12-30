import QG.Scalar.Measurements.Stations.QuantumFields.StationGaussianSum

/-! Three Gaussian averages of the first three curried real multilinear terms. -/

noncomputable section

open MeasureTheory
open QG.Boson GaussianPolynomial

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {n : ℕ} {ι E V : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

private theorem stationGaussianChar_add (a x t : Fin n → ℝ) :
    gaussChar a (x + t) = gaussChar a x * gaussChar a t := by
  simp only [gaussChar, Pi.add_apply, mul_add, Finset.sum_add_distrib,
    Complex.ofReal_add, Complex.exp_add]

private theorem stationGaussianPower_mul (e c : ℂ) (r : ℕ) :
    e * (c * e ^ r) = c * e ^ (r + 1) := by
  rw [pow_succ', mul_left_comm]

private theorem stationGaussianPower_step (v : Fin n → E) (p : ι → Fin n → ℝ)
    (A : ι → E →ₗ[ℝ] V) (r : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ x z, ‖∑ i, gaussChar (p i) x • (envelope (p i)) ^ r • A i z‖ ≤
      K * ‖z‖) (t : Fin n → ℝ) :
    ‖∑ i, gaussChar (p i) t • (envelope (p i)) ^ (r + 1) •
      A i (∑ j, p i j • v j)‖ ≤ K * Real.sqrt (∑ j, ‖v j‖ ^ 2) := by
  let A' (i : ι) : E →ₗ[ℝ] V := (gaussChar (p i) t * envelope (p i) ^ r) • A i
  have hA' (x : Fin n → ℝ) (z : E) :
      ‖∑ i, gaussChar (p i) x • A' i z‖ ≤ K * ‖z‖ := by
    simpa only [A', LinearMap.smul_apply, stationGaussianChar_add, smul_smul, mul_assoc]
      using hbound (x + t) z
  simpa only [A', LinearMap.smul_apply, smul_smul, stationGaussianPower_mul]
    using stationGaussianSum_norm_le v p A' hK hA'

private theorem stationGaussianPower_average (p : ι → Fin n → ℝ)
    (b : ι → V) (r : ℕ) {K : ℝ}
    (hbound : ∀ x, ‖∑ i, gaussChar (p i) x • (envelope (p i)) ^ r • b i‖ ≤ K)
    (t : Fin n → ℝ) :
    ‖∑ i, gaussChar (p i) t • (envelope (p i)) ^ (r + 1) • b i‖ ≤ K := by
  let c (i : ι) : V := (gaussChar (p i) t * envelope (p i) ^ r) • b i
  let f (x : Fin n → ℝ) : V := ∑ i, gaussChar (p i) x • c i
  have hint (i : ι) : Integrable (fun x => gaussChar (p i) x • c i) (gaussLaw 0) := by
    obtain ⟨hm, M, hM⟩ := gaussBB (p i)
    have hchar : Integrable (gaussChar (p i)) (gaussLaw 0) :=
      (integrable_const M).mono' hm.aestronglyMeasurable (ae_of_all _ hM)
    exact hchar.smul_const _
  calc
    _ = ‖∫ x, f x ∂gaussLaw 0‖ := by
      unfold f
      rw [integral_finsetSum _ (fun i _ => hint i)]
      simp_rw [integral_smul_const, char_zero_mean]
      simp only [c, smul_smul, stationGaussianPower_mul]
    _ ≤ ∫ x, ‖f x‖ ∂gaussLaw 0 := norm_integral_le_integral_norm f
    _ ≤ ∫ _ : Fin n → ℝ, K ∂gaussLaw 0 :=
      integral_mono (integrable_finsetSum _ fun i _ => hint i).norm (integrable_const _)
        fun x => by
          simpa only [f, c, stationGaussianChar_add, smul_smul, mul_assoc] using hbound (x + t)
    _ = K := by simp

/-- The linear term from three Gaussian averages. -/
theorem stationGaussianPower_one_norm_le (v : Fin n → E) (p : ι → Fin n → ℝ)
    (A : ι → E →ₗ[ℝ] V) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ x z, ‖∑ i, gaussChar (p i) x • A i z‖ ≤ K * ‖z‖) :
    ‖∑ i, (envelope (p i)) ^ 3 • A i (∑ j, p i j • v j)‖ ≤
      K * (Real.sqrt (∑ j, ‖v j‖ ^ 2)) ^ 1 := by
  have h₁ := stationGaussianPower_step v p A 0 hK (by simpa only [pow_zero, one_smul] using hbound)
  let b (i : ι) := A i (∑ j, p i j • v j)
  have h₂ := stationGaussianPower_average p b 1 h₁
  have h₃ := stationGaussianPower_average p b 2 h₂
  simpa [b, gaussChar] using h₃ (0 : Fin n → ℝ)

/-- The bilinear term from three Gaussian averages. -/
theorem stationGaussianPower_two_norm_le (v : Fin n → E) (p : ι → Fin n → ℝ)
    (A : ι → E →ₗ[ℝ] E →ₗ[ℝ] V) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ x z₁ z₂, ‖∑ i, gaussChar (p i) x • A i z₁ z₂‖ ≤ K * ‖z₁‖ * ‖z₂‖) :
    ‖∑ i, (envelope (p i)) ^ 3 • A i (∑ j, p i j • v j) (∑ j, p i j • v j)‖ ≤
      K * (Real.sqrt (∑ j, ‖v j‖ ^ 2)) ^ 2 := by
  let y (i : ι) := ∑ j, p i j • v j
  let B := Real.sqrt (∑ j, ‖v j‖ ^ 2)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have h₁ (t : Fin n → ℝ) (z₂ : E) :
      ‖∑ i, gaussChar (p i) t • (envelope (p i)) ^ 1 • A i (y i) z₂‖ ≤
        (K * B) * ‖z₂‖ := by
    have h := stationGaussianPower_step v p (fun i => (LinearMap.applyₗ z₂).comp (A i))
      0 (mul_nonneg hK (norm_nonneg z₂)) (fun x z => by
        simpa only [pow_zero, one_smul, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
          mul_right_comm K] using hbound x z z₂) t
    change ‖∑ i, gaussChar (p i) t • (envelope (p i)) ^ 1 • A i (y i) z₂‖ ≤
      (K * ‖z₂‖) * B at h
    simpa only [mul_right_comm K ‖z₂‖ B] using h
  have h₂ := stationGaussianPower_step v p (fun i => A i (y i)) 1 (mul_nonneg hK hB) h₁
  have h₃ := stationGaussianPower_average p (fun i => A i (y i) (y i)) 2 h₂
  simpa [y, B, gaussChar, pow_two, mul_assoc] using h₃ (0 : Fin n → ℝ)

/-- The trilinear term from three Gaussian averages. -/
theorem stationGaussianPower_three_norm_le (v : Fin n → E) (p : ι → Fin n → ℝ)
    (A : ι → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] V) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ x z₁ z₂ z₃, ‖∑ i, gaussChar (p i) x • A i z₁ z₂ z₃‖ ≤
      K * ‖z₁‖ * ‖z₂‖ * ‖z₃‖) :
    ‖∑ i, (envelope (p i)) ^ 3 • A i (∑ j, p i j • v j) (∑ j, p i j • v j)
      (∑ j, p i j • v j)‖ ≤ K * (Real.sqrt (∑ j, ‖v j‖ ^ 2)) ^ 3 := by
  let y (i : ι) := ∑ j, p i j • v j
  let B := Real.sqrt (∑ j, ‖v j‖ ^ 2)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have h₁ (t : Fin n → ℝ) (z₂ z₃ : E) :
      ‖∑ i, gaussChar (p i) t • (envelope (p i)) ^ 1 • A i (y i) z₂ z₃‖ ≤
        (K * B) * ‖z₂‖ * ‖z₃‖ := by
    have h := stationGaussianPower_step v p
      (fun i => (LinearMap.applyₗ z₃).comp ((LinearMap.applyₗ z₂).comp (A i)))
      0 (mul_nonneg (mul_nonneg hK (norm_nonneg z₂)) (norm_nonneg z₃)) (fun x z => by
        simpa only [pow_zero, one_smul, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
          mul_assoc, mul_left_comm, mul_comm] using hbound x z z₂ z₃) t
    change ‖∑ i, gaussChar (p i) t • (envelope (p i)) ^ 1 • A i (y i) z₂ z₃‖ ≤
      (K * ‖z₂‖ * ‖z₃‖) * B at h
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h
  have h₂ (t : Fin n → ℝ) (z₃ : E) :
      ‖∑ i, gaussChar (p i) t • (envelope (p i)) ^ 2 • A i (y i) (y i) z₃‖ ≤
        (K * B * B) * ‖z₃‖ := by
    have h := stationGaussianPower_step v p
      (fun i => (LinearMap.applyₗ z₃).comp (A i (y i))) 1
      (mul_nonneg (mul_nonneg hK hB) (norm_nonneg z₃)) (fun x z => by
        simpa only [LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, mul_right_comm (K * B)]
          using h₁ x z z₃) t
    change ‖∑ i, gaussChar (p i) t • (envelope (p i)) ^ 2 • A i (y i) (y i) z₃‖ ≤
      ((K * B) * ‖z₃‖) * B at h
    simpa only [mul_right_comm (K * B) ‖z₃‖ B] using h
  have h₃ := stationGaussianPower_step v p (fun i => A i (y i) (y i)) 2
    (mul_nonneg (mul_nonneg hK hB) hB) h₂
  simpa [y, B, gaussChar, pow_succ, mul_assoc] using h₃ (0 : Fin n → ℝ)

end QG.Scalar.Measurements.Stations
