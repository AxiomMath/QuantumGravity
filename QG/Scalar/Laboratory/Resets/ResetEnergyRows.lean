import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteEnergyGram
import QG.Scalar.Laboratory.Resets.PhaseDifferentialRows

/-! Factor the physical finite energy Gram into scalar rows for the phase estimate. -/

noncomputable section
open Set Submodule
open scoped ComplexConjugate InnerProductSpace
namespace QG.Scalar.Laboratory

open ScalarModel Boson

private theorem finiteGram_factor {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (e : Fin n → E) :
    ∃ (r : ℕ) (C : Fin r → Fin n → ℂ), ∀ i j, ⟪e i, e j⟫_ℂ = ∑ k, conj (C k i) * C k j := by
  let V := span ℂ (range e)
  let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (finite_range e)
  let e' (i : Fin n) : V := ⟨e i, subset_span (mem_range_self i)⟩
  let B := stdOrthonormalBasis ℂ V
  refine ⟨Module.finrank ℂ V, fun k i => B.repr (e' i) k, ?_⟩
  intro i j
  change ⟪e' i, e' j⟫_ℂ = _
  rw [← B.repr.inner_map_map (e' i) (e' j), PiLp.inner_apply]
  simp only [RCLike.inner_apply']

/-- Each full finite physical energy Gram admits a finite row factorization
on the complex span of the weighted one-particle modes. -/
theorem cylinderEnergyGram_factor {n : ℕ} (b : WhiteBasis) {hbar : ℝ} (hh : 0 ≤ hbar)
    (he : ∀ i : Fin n, b i.val ∈ whiteWeightedDomain (whiteGraphWeight hbar)) :
    ∃ (r : ℕ) (C : Fin r → Fin n → ℂ),
      ∀ i j, cylinderEnergyGram b hbar i j = ∑ k, conj (C k i) * C k j := by
  obtain ⟨r,C,hC⟩ := finiteGram_factor
    (fun i => whiteEnergyMap hbar ⟨b i.val, he i⟩)
  exact ⟨r, C, fun i j => (cylinderEnergyGram_eq_whiteEnergy b hh i j (he i) (he j)).trans (hC i j)⟩

/-- A finite Gram factorization evaluates the energy of Hilbert-valued
columns as the sum of squared row norms. -/
theorem resetEnergyRows_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n r : ℕ} (G : Fin n → Fin n → ℂ) (C : Fin r → Fin n → ℂ)
    (hC : ∀ i j, G i j = ∑ k, conj (C k i) * C k j) (v : Fin n → E) :
    (∑ i, ∑ j, G i j * ⟪v i, v j⟫_ℂ).re =
      ∑ k, ‖∑ i, C k i • v i‖ ^ 2 := by
  have hSwap (M : Fin n → Fin n → Fin r → ℂ) :
      (∑ i, ∑ j, ∑ k, M i j k) = ∑ k, ∑ i, ∑ j, M i j k := by
    calc
      _ = ∑ i, ∑ k, ∑ j, M i j k := Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [show (∑ i, ∑ j, G i j * ⟪v i, v j⟫_ℂ) =
      ∑ i, ∑ j, ∑ k, (conj (C k i) * C k j) * ⟪v i, v j⟫_ℂ from by
        simp_rw [hC, Finset.sum_mul]]
  rw [hSwap, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : (∑ i, ∑ j, (conj (C k i) * C k j) * ⟪v i, v j⟫_ℂ) =
      ⟪∑ i, C k i • v i, ∑ j, C k j • v j⟫_ℂ := by
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [he]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

/-- The squared kernel mass that enters the arbitrary-vector phase bound
is exactly half the differentiated vacuum Wick energy of the same Gram. -/
theorem resetEnergyRows_kernelMass {n r : ℕ} (G : Fin n → Fin n → ℂ)
    (C : Fin r → Fin n → ℂ) (hC : ∀ i j, G i j = ∑ k, conj (C k i) * C k j)
    (B : CoordinateCubic n) (t : ℝ) :
    2 * (∑ k, wickKernelSq (cubicDerivativeKernel B t (C k))) =
      (∑ i, ∑ j, G i j *
        ((18 * t ^ 2 * ∑ a : Fin n, ∑ d : Fin n, B i a d * B j a d : ℝ) : ℂ)).re := by
  let row (a d : Fin n) (k : Fin r) := ∑ i, C k i * (B i a d : ℂ)
  have hk (k : Fin r) (a d : Fin n) :
      ‖cubicDerivativeKernel B t (C k) (a,d)‖ ^ 2 = 9 * t ^ 2 * ‖row a d k‖ ^ 2 := by
    have he : cubicDerivativeKernel B t (C k) (a,d) = (3 * Complex.I * (t : ℂ)) * row a d k := by
      simp only [cubicDerivativeKernel, row, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [he, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
    norm_num
  have hL : 2 * (∑ k, wickKernelSq (cubicDerivativeKernel B t (C k))) =
      (18 * t ^ 2) * ∑ a, ∑ d, ∑ k, ‖row a d k‖ ^ 2 := by
    simp only [wickKernelSq, Fintype.sum_prod_type, hk, ← Finset.mul_sum]
    rw [← mul_assoc, show (2 : ℝ) * (9 * t^2) = 18*t^2 by ring]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_comm
  let T (i j a d : Fin n) := G i j * ⟪(B i a d : ℂ), (B j a d : ℂ)⟫_ℂ
  have hs (i j : Fin n) :
      G i j * ((18 * t ^ 2 * ∑ a : Fin n, ∑ d : Fin n, B i a d * B j a d : ℝ) : ℂ) =
        (18 * t ^ 2 : ℂ) * ∑ a, ∑ d, T i j a d := by
    push_cast
    simp only [Finset.mul_sum, T, RCLike.inner_apply', Complex.conj_ofReal]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by ring
  have hSwap : (∑ i, ∑ j, ∑ a, ∑ d, T i j a d) = ∑ a, ∑ d, ∑ i, ∑ j, T i j a d := by
    calc
      _ = ∑ i, ∑ a, ∑ d, ∑ j, T i j a d := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ d, ∑ j, T i j a d := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [hL]
  simp_rw [hs, ← Finset.mul_sum]
  rw [hSwap, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  simp only [Complex.re_sum, T, resetEnergyRows_norm G C hC, row, smul_eq_mul]


end QG.Scalar.Laboratory
