import QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorWeight

/-! Both transfer averages on the signed rising and falling Wick entries. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields
open ScalarModel
open private SplitPlane from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private cutDyad from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private gapTransfer gapSquareTransfer from QG.Scalar.Fields.Returns.Gap.RareReturnGapCompression

private def orderedAverage (ψ : ℝ → ℂ) (transfer : ℝ) (value : ℂ) : ℂ :=
  ∫ s : ℝ, (ψ s * Complex.exp ((s * transfer : ℝ) * Complex.I)) * value

private theorem orderedAverage_flat (ψ : ℝ → ℂ)
    (hψ : ∀ x : ℝ, |x| ≤ 1 → (∫ s : ℝ, ψ s * Complex.exp ((s*x : ℝ) * Complex.I)) = 1)
    {r : ℝ} (hr : |r| ≤ 1) (v : ℂ) : orderedAverage ψ r v = v := by
  rw [orderedAverage, integral_mul_const, hψ _ hr, one_mul]

private theorem orderedAverage_zero (ψ : ℝ → ℂ) (r : ℝ) :
    orderedAverage ψ r 0 = 0 := by simp [orderedAverage]

private theorem orderedAverages_of_support (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (z : SplitPlane) (a : ℂ) (ha : a ≠ 0 → rareReturn_gapShell cut D n z ≠ 0)
    (ψE ψSquare : ℝ → ℂ)
    (hE : ∀ x : ℝ, |x| ≤ 1 → (∫ s : ℝ, ψE s * Complex.exp ((s*x : ℝ) * Complex.I)) = 1)
    (hSquare : ∀ x : ℝ, |x| ≤ 1 → (∫ s : ℝ, ψSquare s * Complex.exp ((s*x : ℝ) * Complex.I)) = 1)
    {eWidth sWidth : ℝ} (he : 0 < eWidth) (hs : 0 < sWidth)
    (heWidth : 2 * c.hbar / cutDyad D.first n ≤ eWidth)
    (hsWidth : 2 * c.hbar^2 / (cutDyad D.first n)^2 ≤ sWidth) :
    let e := gapTransfer c z / eWidth
    let σ := gapSquareTransfer c z / sWidth
    orderedAverage ψSquare σ (orderedAverage ψE e a) = a ∧
      orderedAverage ψSquare (-σ) (orderedAverage ψE (-e) (conj a)) = conj a := by
  intro e σ
  by_cases h : a = 0
  · simp [h, orderedAverage_zero]
  have hz := ha h
  obtain ⟨hΔ, hΔSquare⟩ := rareReturn_gapShell_transfer c cut D n z hz
  have h₁ : |e| ≤ 1 := by
    dsimp only [e]
    rw [abs_div, abs_of_pos he, div_le_iff₀ he, one_mul]
    exact hΔ.trans heWidth
  have h₂ : |σ| ≤ 1 := by
    dsimp only [σ]
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, one_mul]
    exact hΔSquare.trans hsWidth
  rw [orderedAverage_flat ψE hE h₁, orderedAverage_flat ψSquare hSquare h₂,
    orderedAverage_flat ψE hE (by simpa only [abs_neg] using h₁),
    orderedAverage_flat ψSquare hSquare (by simpa only [abs_neg] using h₂)]
  exact ⟨rfl, rfl⟩

/-- The upward vertex has Stone coefficient `-i V c_r/δ`, and the
reverse entry has the conjugate coefficient and opposite transfers.
Both spectral averages fix each row. -/
theorem rareReturn_ordered_averages (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (z : SplitPlane) (V : SplitPlane → ℂ) (ψE ψSquare : ℝ → ℂ)
    (hE : ∀ x : ℝ, |x| ≤ 1 → (∫ s : ℝ, ψE s * Complex.exp ((s*x : ℝ) * Complex.I)) = 1)
    (hSquare : ∀ x : ℝ, |x| ≤ 1 → (∫ s : ℝ, ψSquare s * Complex.exp ((s*x : ℝ) * Complex.I)) = 1)
    {eWidth sWidth : ℝ} (he : 0 < eWidth) (hs : 0 < sWidth)
    (heWidth : 2 * c.hbar / cutDyad D.first n ≤ eWidth)
    (hsWidth : 2 * c.hbar^2 / (cutDyad D.first n)^2 ≤ sWidth) :
    let e := gapTransfer c z / eWidth
    let σ := gapSquareTransfer c z / sWidth
    let a := -Complex.I * rareReturn_gapVertexCoefficient cut D n V z
    orderedAverage ψSquare σ (orderedAverage ψE e a) = a ∧
      orderedAverage ψSquare (-σ) (orderedAverage ψE (-e) (conj a)) = conj a :=
  orderedAverages_of_support c cut D n z _ (fun ha hz =>
    ha (by simp [rareReturn_gapVertexCoefficient, hz])) ψE ψSquare hE hSquare he hs heWidth hsWidth

/-- The physical scalar-incoming mixed coefficient already includes
the rotation phase. The consecutive energy and squared-energy averages
fix that coefficient and the reverse entry. -/
theorem rareReturn_ordered_mixed_averages (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (z : SplitPlane) (i j : Axis) (ψE ψSquare : ℝ → ℂ)
    (hE : ∀ x : ℝ, |x| ≤ 1 → (∫ s : ℝ, ψE s * Complex.exp ((s*x : ℝ) * Complex.I)) = 1)
    (hSquare : ∀ x : ℝ, |x| ≤ 1 → (∫ s : ℝ, ψSquare s * Complex.exp ((s*x : ℝ) * Complex.I)) = 1)
    {eWidth sWidth : ℝ} (he : 0 < eWidth) (hs : 0 < sWidth)
    (heWidth : 2 * c.hbar / cutDyad D.first n ≤ eWidth)
    (hsWidth : 2 * c.hbar^2 / (cutDyad D.first n)^2 ≤ sWidth) :
    let e := gapTransfer c z / eWidth
    let σ := gapSquareTransfer c z / sWidth
    let a := -Complex.I * rareReturn_gapMixedCoefficient c cut D n i j z
    orderedAverage ψSquare σ (orderedAverage ψE e a) = a ∧
      orderedAverage ψSquare (-σ) (orderedAverage ψE (-e) (conj a)) = conj a :=
  orderedAverages_of_support c cut D n z _ (fun ha hz =>
    ha (by simp [rareReturn_gapMixedCoefficient, rareReturn_openingPairKernel, hz]))
    ψE ψSquare hE hSquare he hs heWidth hsWidth

end QG.Scalar.Fields
