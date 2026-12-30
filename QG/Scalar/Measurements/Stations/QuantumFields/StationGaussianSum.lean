import QG.Boson.Gaussian.Polynomial

/-! Gaussian integration of a finite character sum on a common real linear probe. -/

noncomputable section

open MeasureTheory
open QG.Boson
open scoped BigOperators ENNReal RealInnerProductSpace

namespace QG.Scalar.Measurements.Stations

open private coordinate_mem coordinate_int coordinate_mul_int coordinate_integral_mul
  weighted_integrable from QG.Boson.Gaussian.Polynomial

set_option autoImplicit false

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem stationGaussianVector_memLp (v : Fin n → E) :
    MemLp (fun x : Fin n → ℝ => ∑ j, x j • v j) 2 (gaussLaw 0) := by
  exact memLp_finsetSum _ fun j _ =>
    ((1 : ℝ →L[ℝ] ℝ).smulRight (v j)).comp_memLp' (coordinate_mem j)

private theorem stationGaussianVector_secondMoment (v : Fin n → E) :
    (∫ x : Fin n → ℝ, ‖∑ j, x j • v j‖ ^ 2 ∂gaussLaw 0) = ∑ j, ‖v j‖ ^ 2 := by
  have hexpand (x : Fin n → ℝ) :
      ‖∑ j, x j • v j‖ ^ 2 =
        ∑ i, ∑ j, (x i * x j) * ⟪v j, v i⟫ := by
    simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, mul_assoc]
  have hint (i j : Fin n) :
      Integrable (fun x => (x i * x j) * ⟪v j, v i⟫) (gaussLaw 0) :=
    (coordinate_mul_int i j).mul_const _
  simp_rw [hexpand]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hint _ j), integral_mul_const,
    coordinate_integral_mul]
  simp [ite_mul]

/-- A finite real linear probe is integrable for the standard Gaussian
product law, with mean norm at most its root mean square norm. -/
theorem stationGaussianVector_integrable_bound (v : Fin n → E) :
    Integrable (fun x : Fin n → ℝ => ∑ j, x j • v j) (gaussLaw 0) ∧
      (∫ x : Fin n → ℝ, ‖∑ j, x j • v j‖ ∂gaussLaw 0) ≤
        Real.sqrt (∑ j, ‖v j‖ ^ 2) := by
  have hv := stationGaussianVector_memLp v
  refine ⟨hv.integrable (by norm_num), ?_⟩
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hone : MemLp (fun _ : Fin n → ℝ => (1 : ℝ)) 2 (gaussLaw 0) := memLp_const 1
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => zero_le_one)
    (htwo.symm ▸ hv.norm) (htwo.symm ▸ hone)
  simpa [Real.sqrt_eq_rpow, Real.rpow_two,
    stationGaussianVector_secondMoment v] using h

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℂ V]

private theorem stationGaussianSum_expand
    (p : ι → Fin n → ℝ) (A : ι → E →ₗ[ℝ] V) (v : Fin n → E) (x : Fin n → ℝ) :
    (∑ i, gaussChar (p i) x • A i (∑ j, x j • v j)) =
      ∑ i, ∑ j, (gaussChar (p i) x * (x j : ℂ)) • A i (v j) := by
  simp only [map_sum, map_smul, Finset.smul_sum,
    RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  rfl

omit [Fintype ι] in
private theorem stationGaussianSum_term_integrable (p : ι → Fin n → ℝ)
    (A : ι → E →ₗ[ℝ] V) (v : Fin n → E) (i : ι) (j : Fin n) :
    Integrable (fun x => (gaussChar (p i) x * (x j : ℂ)) • A i (v j)) (gaussLaw 0) :=
  (weighted_integrable (p i) (coordinate_int j)).smul_const _

/-- A pointwise bound for the character sum controls the integral of its
norm after evaluating it on the same real linear Gaussian probe. -/
theorem stationGaussianSum_integrable_bound (v : Fin n → E)
    (p : ι → Fin n → ℝ) (A : ι → E →ₗ[ℝ] V) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ x y, ‖∑ i, gaussChar (p i) x • A i y‖ ≤ K * ‖y‖) :
    Integrable (fun x => ∑ i, gaussChar (p i) x • A i (∑ j, x j • v j)) (gaussLaw 0) ∧
      (∫ x, ‖∑ i, gaussChar (p i) x • A i (∑ j, x j • v j)‖ ∂gaussLaw 0) ≤
        K * Real.sqrt (∑ j, ‖v j‖ ^ 2) := by
  have hsum : Integrable (fun x => ∑ i, gaussChar (p i) x • A i (∑ j, x j • v j))
      (gaussLaw 0) := by
    simp_rw [stationGaussianSum_expand p A v]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      stationGaussianSum_term_integrable p A v i j
  obtain ⟨hprobe, hnorm⟩ := stationGaussianVector_integrable_bound v
  refine ⟨hsum, ?_⟩
  calc
    _ ≤ ∫ x : Fin n → ℝ, K * ‖∑ j, x j • v j‖ ∂gaussLaw 0 :=
      integral_mono hsum.norm (hprobe.norm.const_mul K) (fun x => hbound x _)
    _ = K * (∫ x : Fin n → ℝ, ‖∑ j, x j • v j‖ ∂gaussLaw 0) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm hK

/-- The first Gaussian character moment gives the envelope-weighted
sum at the frequencies, with the same bound as the integrated probe. -/
theorem stationGaussianSum_norm_le [CompleteSpace V] (v : Fin n → E)
    (p : ι → Fin n → ℝ) (A : ι → E →ₗ[ℝ] V) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ x y, ‖∑ i, gaussChar (p i) x • A i y‖ ≤ K * ‖y‖) :
    ‖∑ i, GaussianPolynomial.envelope (p i) • A i (∑ j, p i j • v j)‖ ≤
      K * Real.sqrt (∑ j, ‖v j‖ ^ 2) := by
  have hmoment :
      (∫ x, ∑ i, gaussChar (p i) x • A i (∑ j, x j • v j) ∂gaussLaw 0) =
        (-Complex.I) • ∑ i, GaussianPolynomial.envelope (p i) •
          A i (∑ j, p i j • v j) := by
    simp_rw [stationGaussianSum_expand p A v]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
      stationGaussianSum_term_integrable p A v i j))]
    simp_rw [integral_finsetSum _ (fun j _ => stationGaussianSum_term_integrable p A v _ j),
      integral_smul_const, GaussianPolynomial.char_coord]
    simp only [map_sum, map_smul, Finset.smul_sum, RCLike.real_smul_eq_coe_smul (K := ℂ),
      smul_smul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_left_comm (-Complex.I)]
    rfl
  calc
    _ = ‖∫ x, ∑ i, gaussChar (p i) x • A i (∑ j, x j • v j) ∂gaussLaw 0‖ := by
      rw [hmoment, norm_smul, norm_neg, Complex.norm_I, one_mul]
    _ ≤ ∫ x, ‖∑ i, gaussChar (p i) x • A i (∑ j, x j • v j)‖ ∂gaussLaw 0 :=
      norm_integral_le_integral_norm _
    _ ≤ _ := (stationGaussianSum_integrable_bound v p A hK hbound).2

end QG.Scalar.Measurements.Stations
