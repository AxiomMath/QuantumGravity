import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatSymbol
import QG.Geometry.Constraints.Gauge

/-! The complex Fourier symbols of the vacuum auxiliary block in the
same slot order and with the same rotation as the real Dirichlet form. -/

noncomputable section
namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel

abbrev SymbolTuple := (ℂ × (Axis → ℂ)) × (ℂ × (Axis → ℂ))

def scalarInverseSymbol (k : Space3) (u : ℂ) : ℂ :=
  ((‖k‖ ^ 2 : ℝ) : ℂ)⁻¹ * u

def vacuumRotation (c : Constants) (p : SymbolTuple) : SymbolTuple :=
  (((-(c.gamma : ℂ)⁻¹) * p.1.1 + (-2/(c.gamma : ℂ)) * p.2.1,
    fun i => (2 * c.gamma : ℂ) * p.1.2 i + p.2.2 i),
    (-2/(c.gamma : ℂ)) * p.1.1, p.1.2)

def vacuumRotationInverse (c : Constants) (p : SymbolTuple) : SymbolTuple :=
  (((-c.gamma/2 : ℂ) * p.2.1, p.2.2),
    (-c.gamma/2 : ℂ) * p.1.1 + (c.gamma/4 : ℂ) * p.2.1,
    fun i => p.1.2 i - (2 * c.gamma : ℂ) * p.2.2 i)

theorem vacuumRotation_rightInverse (c : Constants) :
    Function.RightInverse (vacuumRotationInverse c) (vacuumRotation c) := by
  have hg : (c.gamma : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (QG.Geometry.gamma_pos c).ne'
  intro p
  refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) (Prod.ext ?_ rfl)
  · simp only [vacuumRotation, vacuumRotationInverse]
    field_simp
    ring
  · simp only [vacuumRotation, vacuumRotationInverse]
    ring
  · simp only [vacuumRotation, vacuumRotationInverse]
    field_simp

def vacuumAuxSymbol (c : Constants) (k : Space3) (p : SymbolTuple) : SymbolTuple :=
  let q := vacuumRotation c p
  ((((‖k‖ ^ 2 : ℝ) : ℂ) * q.1.1, vectorSymbol k q.1.2),
    ((‖k‖ ^ 2 : ℝ) : ℂ) * q.2.1, vectorSymbol k q.2.2)

def vacuumAuxInverseSymbol (c : Constants) (k : Space3) (p : SymbolTuple) : SymbolTuple :=
  vacuumRotationInverse c
    ((scalarInverseSymbol k p.1.1, vectorInverseSymbol k p.1.2),
      scalarInverseSymbol k p.2.1, vectorInverseSymbol k p.2.2)

theorem vacuumAuxSymbol_inverse (c : Constants) {k : Space3} (hk : k ≠ 0) :
    Function.RightInverse (vacuumAuxInverseSymbol c k) (vacuumAuxSymbol c k) := by
  have hn : ((‖k‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hk))
  intro p
  have hrot (q : SymbolTuple) : vacuumRotation c (vacuumRotationInverse c q) = q :=
    vacuumRotation_rightInverse c q
  simp only [vacuumAuxInverseSymbol, vacuumAuxSymbol, hrot,
    scalarInverseSymbol, ← mul_assoc, mul_inv_cancel₀ hn, one_mul, vectorSymbol_inverse hk]

theorem scalarInverseSymbol_norm (k : Space3) (u : ℂ) :
    ‖scalarInverseSymbol k u‖ = (‖k‖ ^ 2)⁻¹ * ‖u‖ := by
  rw [scalarInverseSymbol, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]

/-- Each scalar or vector output component is bounded by the same inverse
square kernel times the sum of the eight input component magnitudes. -/
theorem vacuumAuxInverseSymbol_norm_le (c : Constants) (k : Space3) (p : SymbolTuple) :
    let B := (1 + |c.gamma| / 2 + |c.gamma| / 4 + 2 * |c.gamma|) *
      ((‖k‖ ^ 2)⁻¹ * (‖p.1.1‖ + (∑ j, ‖p.1.2 j‖) + ‖p.2.1‖ + (∑ j, ‖p.2.2 j‖)))
    ‖(vacuumAuxInverseSymbol c k p).1.1‖ ≤ B ∧
    (∀ i, ‖(vacuumAuxInverseSymbol c k p).1.2 i‖ ≤ B) ∧
    ‖(vacuumAuxInverseSymbol c k p).2.1‖ ≤ B ∧
    ∀ i, ‖(vacuumAuxInverseSymbol c k p).2.2 i‖ ≤ B := by
  let r := (‖k‖ ^ 2)⁻¹
  let M := ‖p.1.1‖ + (∑ j, ‖p.1.2 j‖) + ‖p.2.1‖ + (∑ j, ‖p.2.2 j‖)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have n₁ : 0 ≤ ∑ j, ‖p.1.2 j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have n₂ : 0 ≤ ∑ j, ‖p.2.2 j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h1 : ‖p.1.1‖ ≤ M := by dsimp [M]; linarith only [norm_nonneg p.2.1, n₁, n₂]
  have h2 : ‖p.2.1‖ ≤ M := by dsimp [M]; linarith only [norm_nonneg p.1.1, n₁, n₂]
  have h3 : (∑ j, ‖p.1.2 j‖) ≤ M := by dsimp [M]; linarith only [norm_nonneg p.1.1, norm_nonneg p.2.1, n₂]
  have h4 : (∑ j, ‖p.2.2 j‖) ≤ M := by dsimp [M]; linarith only [norm_nonneg p.1.1, norm_nonneg p.2.1, n₁]
  have hγ : 0 ≤ |c.gamma| := abs_nonneg _
  have hlim : 0 ≤ r * M := mul_nonneg hr hM
  have hu₁ : ‖scalarInverseSymbol k p.1.1‖ ≤ r * M := by
    rw [scalarInverseSymbol_norm]
    exact mul_le_mul_of_nonneg_left h1 hr
  have hu₂ : ‖scalarInverseSymbol k p.2.1‖ ≤ r * M := by
    rw [scalarInverseSymbol_norm]
    exact mul_le_mul_of_nonneg_left h2 hr
  have hv₁ (i : Axis) : ‖vectorInverseSymbol k p.1.2 i‖ ≤ r * M :=
    (vectorInverseSymbol_norm_le k p.1.2 i).trans (mul_le_mul_of_nonneg_left h3 hr)
  have hv₂ (i : Axis) : ‖vectorInverseSymbol k p.2.2 i‖ ≤ r * M :=
    (vectorInverseSymbol_norm_le k p.2.2 i).trans (mul_le_mul_of_nonneg_left h4 hr)
  change _ ≤ _ * (r*M) ∧ (∀ i, _ ≤ _ * (r*M)) ∧ _ ≤ _ * (r*M) ∧ ∀ i, _ ≤ _ * (r*M)
  simp only [vacuumAuxInverseSymbol, vacuumRotationInverse]
  refine ⟨?_, fun i => ?_, ?_, fun i => ?_⟩
  · rw [norm_mul, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact (mul_le_mul_of_nonneg_left hu₂ (by positivity)).trans (by gcongr; linarith)
  · exact (hv₂ i).trans (le_mul_of_one_le_left hlim (by linarith))
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_div, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      show ‖(2 : ℂ)‖ = 2 by norm_num, show ‖(4 : ℂ)‖ = 4 by norm_num]
    calc
      _ ≤ (|c.gamma| / 2) * (r*M) + (|c.gamma| / 4) * (r*M) := by gcongr
      _ = (|c.gamma| / 2 + |c.gamma| / 4) * (r*M) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hlim
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc
      _ ≤ r*M + (2 * |c.gamma|) * (r*M) := by gcongr <;> first | exact hv₁ i | exact hv₂ i
      _ = (1 + 2 * |c.gamma|) * (r*M) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hlim

end QG.Scalar.Geometry.AuxiliaryPrice
