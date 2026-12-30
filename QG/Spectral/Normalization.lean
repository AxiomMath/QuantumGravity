import QG.Spectral.MatrixForms

/-! Matrix normalization by the positive square root of a diagonal weight. -/

noncomputable section
open scoped BigOperators ComplexConjugate

namespace QG.Spectral

variable {ι : Type}

/-- Rescale both arguments of the matrix form by the inverse square root. -/
def normalizedEntry (T : ι → ι → ℂ) (d : ι → ℝ) (i j : ι) : ℂ :=
  (↑(Real.sqrt (d i)) : ℂ)⁻¹ * T i j * (↑(Real.sqrt (d j)) : ℂ)⁻¹

theorem entry_ne_zero_of_normalizedEntry_ne_zero {T : ι → ι → ℂ} {d : ι → ℝ} {i j : ι}
    (h : normalizedEntry T d i j ≠ 0) : T i j ≠ 0 := by
  intro hz
  exact h (by simp [normalizedEntry, hz])

theorem normalizedEntry_hermitian {T : ι → ι → ℂ} (d : ι → ℝ)
    (hT : ∀ m n, conj (T m n) = T n m) (m n : ι) :
    conj (normalizedEntry T d m n) = normalizedEntry T d n m := by
  simp only [normalizedEntry, map_mul, map_inv₀, Complex.conj_ofReal, hT]
  ring

/-- Hermitian symmetry lets the column ratio bound control the normalized entries. -/
theorem norm_normalizedEntry_le {T : ι → ι → ℂ} {d : ι → ℝ} (hd : ∀ i, 1 ≤ d i)
    {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (hentry : ∀ m n, ‖T m n‖ ≤ C * d n)
    (hratio : ∀ m n, T m n ≠ 0 → d m ≤ L * d n)
    (hT : ∀ m n, conj (T m n) = T n m) (m n : ι) :
    ‖normalizedEntry T d m n‖ ≤ C * Real.sqrt L := by
  by_cases hmn : T m n = 0
  · simpa [normalizedEntry, hmn] using mul_nonneg hC (Real.sqrt_nonneg L)
  have hnm : T n m ≠ 0 := by
    intro h
    apply hmn
    rw [← hT n m, h, map_zero]
  have hd0 (i : ι) : 0 ≤ d i := zero_le_one.trans (hd i)
  have hpos (i : ι) : 0 < Real.sqrt (d i) := Real.sqrt_pos_of_pos (zero_lt_one.trans_le (hd i))
  have hratioSq : Real.sqrt (d n) ≤ Real.sqrt L * Real.sqrt (d m) := by
    rw [← Real.sqrt_mul hL]
    exact Real.sqrt_le_sqrt (hratio n m hnm)
  have hscalar : d n * (Real.sqrt (d n))⁻¹ = Real.sqrt (d n) := by
    apply mul_right_cancel₀ (hpos n).ne'
    rw [mul_assoc, inv_mul_cancel₀ (hpos n).ne', mul_one, ← sq, Real.sq_sqrt (hd0 n)]
  simp only [normalizedEntry, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ (Real.sqrt (d m))⁻¹ * (C * d n) * (Real.sqrt (d n))⁻¹ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hentry m n) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
        (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = C * ((Real.sqrt (d m))⁻¹ * (d n * (Real.sqrt (d n))⁻¹)) := by ring
    _ = C * (Real.sqrt (d n) / Real.sqrt (d m)) := by rw [hscalar, div_eq_inv_mul]
    _ ≤ C * Real.sqrt L :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ (hpos m)).mpr hratioSq) hC

/-- The normalized finite form has unit weight in the coercivity bound. -/
theorem normalizedEntry_coercive {T : ι → ι → ℂ} {d : ι → ℝ} (hd : ∀ i, 1 ≤ d i)
    {c : ℝ} (hcoerce : ∀ (s : Finset ι) (u : ι → ℂ),
      c * (∑ i ∈ s, d i * ‖u i‖ ^ 2) ≤ (finiteMatrixForm s T u u).re)
    (s : Finset ι) (u : ι → ℂ) :
    c * (∑ i ∈ s, ‖u i‖ ^ 2) ≤ (finiteMatrixForm s (normalizedEntry T d) u u).re := by
  let v (i : ι) := (↑(Real.sqrt (d i)) : ℂ)⁻¹ * u i
  have hform : finiteMatrixForm s T v v = finiteMatrixForm s (normalizedEntry T d) u u := by
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro n _
    simp only [v, normalizedEntry, map_mul, map_inv₀, Complex.conj_ofReal]
    ring
  have hnorm (i : ι) : d i * ‖v i‖ ^ 2 = ‖u i‖ ^ 2 := by
    have hd0 : 0 < d i := zero_lt_one.trans_le (hd i)
    simp only [v, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hd0.le]
    rw [← mul_assoc, mul_inv_cancel₀ hd0.ne', one_mul]
  simpa only [hnorm, hform] using hcoerce s v

end QG.Spectral
