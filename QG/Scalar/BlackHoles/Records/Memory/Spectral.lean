import QG.ScalarModel.Information
import QG.Witness.Split

noncomputable section
open InnerProductSpace
open scoped Classical InnerProductSpace ComplexConjugate ENNReal

namespace QG.Scalar.Records
open QG.ScalarModel QG.Witness

variable {H : Hilbert}

/-- The positive operator represented by a normal state's square presentation. -/
def densityOperator (ρ : State H) : Op H :=
  ∑' j, rankOne ℂ (ρ.vec j) (ρ.vec j)

private theorem summable_densityOperator (ρ : State H) :
    Summable (fun j => rankOne ℂ (ρ.vec j) (ρ.vec j)) := by
  apply Summable.of_norm
  simpa only [norm_rankOne, ← pow_two] using ρ.trace_one.summable

theorem densityOperator_entry (ρ : State H) (x y : H.E) :
    ⟪y, densityOperator ρ x⟫_ℂ = ρ.read (outer x y) := by
  let entry : Op H →L[ℂ] ℂ := (innerSL ℂ y).comp (ContinuousLinearMap.apply ℂ H.E x)
  change entry (∑' j, rankOne ℂ (ρ.vec j) (ρ.vec j)) = _
  rw [entry.map_tsum (summable_densityOperator ρ)]
  apply tsum_congr
  intro j
  change ⟪y, rankOne ℂ (ρ.vec j) (ρ.vec j) x⟫_ℂ =
    ⟪ρ.vec j, rankOne ℂ x y (ρ.vec j)⟫_ℂ
  simp only [inner_right_rankOne_apply, mul_comm]

theorem densityOperator_positive (ρ : State H) : (densityOperator ρ).IsPositive := by
  apply (LinearMap.isPositive_iff_complex (densityOperator ρ).toLinearMap).mpr
  intro x
  have h : ⟪x, densityOperator ρ x⟫_ℂ =
      ((∑' i, ‖⟪x, ρ.vec i⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [densityOperator_entry, Density.read, Complex.ofReal_tsum]
    exact tsum_congr (fun i => diagonalSquares x (ρ.vec i))
  have h' : ⟪densityOperator ρ x, x⟫_ℂ =
      ((∑' i, ‖⟪x, ρ.vec i⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm, h, Complex.conj_ofReal]
  change ((⟪densityOperator ρ x, x⟫_ℂ).re : ℂ) = ⟪densityOperator ρ x, x⟫_ℂ ∧
    0 ≤ (⟪densityOperator ρ x, x⟫_ℂ).re
  rw [h', Complex.ofReal_re]
  exact ⟨rfl, tsum_nonneg (fun _ => sq_nonneg _)⟩

private def weightedBasisVec {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ H.E)
    (p : Fin n → ℝ) (i : Fin n) : H.E :=
  (Real.sqrt (p i) : ℂ) • b i

private theorem weightedBasisVec_read {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ H.E)
    (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (i : Fin n) (T : Op H) :
    ⟪weightedBasisVec b p i, T (weightedBasisVec b p i)⟫_ℂ =
      (p i : ℂ) * ⟪b i, T (b i)⟫_ℂ := by
  rw [weightedBasisVec, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp i)]

private theorem weightedBasisVec_norm_sq {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ H.E)
    (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (i : Fin n) :
    ‖weightedBasisVec b p i‖ ^ 2 = p i := by
  rw [weightedBasisVec, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    b.norm_eq_one, mul_one, Real.sq_sqrt (hp i)]

theorem finiteSpectral [FiniteDimensional ℂ H.E] (ρ : State H) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ H.E)) ℂ H.E)
      (p : Fin (Module.finrank ℂ H.E) → ℝ),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
        ∀ T : Op H, ρ.read T = ∑ i, (p i : ℂ) * ⟪b i, T (b i)⟫_ℂ := by
  let D := densityOperator ρ
  have hD : D.toLinearMap.IsPositive := (densityOperator_positive ρ).toLinearMap
  let b := hD.isSymmetric.eigenvectorBasis rfl
  let p := hD.isSymmetric.eigenvalues rfl
  have hp : ∀ i, 0 ≤ p i := hD.nonneg_eigenvalues rfl
  let w := weightedBasisVec b p
  have heigen (i : Fin (Module.finrank ℂ H.E)) : D (b i) = (p i : ℂ) • b i :=
    hD.isSymmetric.apply_eigenvectorBasis rfl i
  have hdecomp : D = ∑ i, rankOne ℂ (w i) (w i) := by
    apply ContinuousLinearMap.ext
    intro x
    calc
      D x = D (∑ i, ⟪b i, x⟫_ℂ • b i) := by rw [b.sum_repr']
      _ = ∑ i, (⟪b i, x⟫_ℂ * (p i : ℂ)) • b i := by
        simp only [map_sum, map_smul, heigen, smul_smul]
      _ = _ := by
        simp only [sum_apply, rankOne_apply, w, weightedBasisVec, inner_smul_left,
          Complex.conj_ofReal, smul_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_right_comm (Real.sqrt (p i) : ℂ) ⟪b i, x⟫_ℂ, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (hp i), mul_comm]
  have hrank (x y : H.E) :
      HasSum (fun i => ⟪w i, rankOne ℂ x y (w i)⟫_ℂ) (ρ.read (outer x y)) := by
    rw [← densityOperator_entry]
    change HasSum _ ⟪y, D x⟫_ℂ
    rw [hdecomp]
    simp only [sum_apply, inner_sum, inner_right_rankOne_apply]
    simpa only [mul_comm] using hasSum_fintype (fun i => ⟪w i, x⟫_ℂ * ⟪y, w i⟫_ℂ)
  have hrank' (x y : H.E) :
      HasSum (fun i => ⟪w i, rankOne ℂ x y (w i)⟫_ℂ)
        (∑' j, ⟪ρ.vec j, rankOne ℂ x y (ρ.vec j)⟫_ℂ) :=
    hrank x y
  refine ⟨b, p, hp, ?_, fun T => ?_⟩
  · have hm := (QG.Witness.squareMass ρ.trace_one.summable (w := w)
      (fun x => hrank' x x)).tsum_eq
    rw [ρ.trace_one.tsum_eq, tsum_fintype] at hm
    exact (Finset.sum_congr rfl fun i _ => (weightedBasisVec_norm_sq b p hp i).symm).trans hm
  · have ht := (testSquares ρ.trace_one.summable (hasSum_fintype _).summable hrank' T).tsum_eq
    rw [tsum_fintype] at ht
    exact ht.symm.trans (Finset.sum_congr rfl fun i _ => weightedBasisVec_read b p hp i T)

/-- The weighted basis in the first `n` slots, followed by zero vectors. -/
def paddedBasisVec {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ H.E)
    (p : Fin n → ℝ) (j : ℕ) : H.E :=
  if h : j < n then weightedBasisVec b p ⟨j, h⟩ else 0

private theorem paddedBasisVec_hasSum {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ H.E)
    (p : Fin n → ℝ) {V : Type} [AddCommMonoid V] [TopologicalSpace V]
    (f : H.E → V) (hf : f 0 = 0) :
    HasSum (fun j => f (paddedBasisVec b p j)) (∑ i, f (weightedBasisVec b p i)) := by
  apply (Fin.val_injective.hasSum_iff (fun j hj => ?_)).mp
  · refine (hasSum_fintype _).congr_fun fun i => ?_
    simp only [Function.comp_apply, paddedBasisVec, dite_eq_left i.isLt, Fin.eta]
  · have hj' : ¬ j < n := fun h => hj ⟨⟨j, h⟩, rfl⟩
    simp only [paddedBasisVec, dite_eq_right hj', hf]

theorem diagonalizes_of_basis {n : ℕ} (ρ : State H)
    (b : OrthonormalBasis (Fin n) ℂ H.E) (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (ht : (∑ i, p i) = 1)
    (hr : ∀ T : Op H, ρ.read T = ∑ i, (p i : ℂ) * ⟪b i, T (b i)⟫_ℂ) :
    ∃ σ : State H, σ.vec = paddedBasisVec b p ∧ Diagonalizes ρ σ ∧
      (∑' i, ENNReal.ofReal (entropyWeight (wt σ i))) =
        ENNReal.ofReal (∑ i, entropyWeight (p i)) := by
  let σ : State H :=
    ⟨paddedBasisVec b p, by
      have hm : (∑ i, ‖weightedBasisVec b p i‖ ^ 2) = 1 :=
        (Finset.sum_congr rfl fun i _ => weightedBasisVec_norm_sq b p hp i).trans ht
      rw [← hm]
      exact paddedBasisVec_hasSum b p (fun v => ‖v‖ ^ 2) (by simp)⟩
  refine ⟨σ, rfl, ⟨fun T => ?_, fun i j hij => ?_⟩, ?_⟩
  · rw [hr T]
    exact ((paddedBasisVec_hasSum b p (fun v => ⟪v, T v⟫_ℂ) (by simp)).tsum_eq.trans
      (Finset.sum_congr rfl fun i _ => weightedBasisVec_read b p hp i T)).symm
  · change ⟪paddedBasisVec b p i, paddedBasisVec b p j⟫_ℂ = 0
    by_cases hi : i < n <;> by_cases hj : j < n
    · have hne : (⟨i, hi⟩ : Fin n) ≠ ⟨j, hj⟩ :=
        fun h => hij (congrArg Fin.val h)
      simp only [paddedBasisVec, dite_eq_left hi, dite_eq_left hj, weightedBasisVec,
        inner_smul_left, inner_smul_right, b.inner_eq_zero hne, mul_zero]
    · simp [paddedBasisVec, hj]
    · simp [paddedBasisVec, hi]
    · simp [paddedBasisVec, hi]
  · have hentropy (i : Fin n) : 0 ≤ entropyWeight (p i) := by
      have hle : p i ≤ 1 := by
        rw [← ht]
        exact Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hp i)) (Real.log_nonpos (hp i) hle)
    change (∑' i, ENNReal.ofReal (entropyWeight (‖paddedBasisVec b p i‖ ^ 2))) = _
    calc
      _ = ∑ i, ENNReal.ofReal (entropyWeight (‖weightedBasisVec b p i‖ ^ 2)) :=
        (paddedBasisVec_hasSum b p (fun v => ENNReal.ofReal (entropyWeight (‖v‖ ^ 2)))
          (by simp [entropyWeight])).tsum_eq
      _ = ∑ i, ENNReal.ofReal (entropyWeight (p i)) := by
        exact Finset.sum_congr rfl fun i _ =>
          congrArg (ENNReal.ofReal ∘ entropyWeight) (weightedBasisVec_norm_sq b p hp i)
      _ = _ := (ENNReal.ofReal_sum_of_nonneg (fun i _ => hentropy i)).symm

theorem finiteDiagonalizes [FiniteDimensional ℂ H.E] (ρ : State H) :
    ∃ σ, Diagonalizes ρ σ := by
  obtain ⟨b, p, hp, ht, hr⟩ := finiteSpectral ρ
  obtain ⟨σ, _, hσ, _⟩ := diagonalizes_of_basis ρ b p hp ht hr
  exact ⟨σ, hσ⟩

end QG.Scalar.Records
