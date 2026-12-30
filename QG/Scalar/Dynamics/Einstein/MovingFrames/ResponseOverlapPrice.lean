import QG.Scalar.Dynamics.Einstein.MovingFrames.Composition

/-! Comparing the overlap-weighted forward and inverse columns. -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

/-- Agreement up to a unit phase on the reference and test columns gives
agreement of their overlap-weighted products in both directions. -/
theorem response_overlap_price {H : Hilbert} {U V : Unitary H H} {o y v : H.E} {z : ℂ}
    (ho : ‖o‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) {δ : ℝ}
    (h₀ : ‖U o - z • V o‖ ≤ δ) (h₁ : ‖U v - z • V v‖ ≤ δ)
    (h₂ : ‖U.symm v - conj z • V.symm v‖ ≤ δ) :
    let a := ⟪U o,y⟫_ℂ
    let b := ⟪V o,y⟫_ℂ
    ‖a • U v - b • V v‖ ≤ δ * (1+‖v‖) ∧
    ‖conj a • U.symm v - conj b • V.symm v‖ ≤ δ * (1+‖v‖) := by
  intro a b
  have ha : ‖a‖ ≤ 1 := by
    simpa only [LinearIsometryEquiv.norm_map, ho, hy, mul_one] using norm_inner_le_norm (U o) y
  have hOverlap : ‖a - conj z * b‖ ≤ δ := by
    calc
      _ = ‖⟪U o - z • V o,y⟫_ℂ‖ := by
        rw [inner_sub_left, inner_smul_left]
      _ ≤ ‖U o - z • V o‖ * ‖y‖ := norm_inner_le_norm _ _
      _ ≤ _ := by simpa only [hy, mul_one] using h₀
  have hUnit : z * conj z = 1 := by rw [Complex.mul_conj', hz, Complex.ofReal_one, one_pow]
  have hCoeff : ‖a*z - b‖ ≤ δ := calc
    _ = ‖(a - conj z*b) * z‖ := by
      congr 1
      calc
        _ = a*z - (z*conj z)*b := by rw [hUnit, one_mul]
        _ = _ := by ring
    _ = ‖a - conj z*b‖ := by rw [norm_mul, hz, mul_one]
    _ ≤ _ := hOverlap
  have hBound {α β ζ : ℂ} {f g : H.E} (hα : ‖α‖ ≤ 1) (hfg : ‖f - ζ • g‖ ≤ δ)
      (hαβ : ‖α*ζ - β‖ ≤ δ) : ‖α • f - β • g‖ ≤ δ * (1+‖g‖) := by
    have hSplit : α • f - β • g = α • (f - ζ • g) + (α*ζ - β) • g := by
      simp only [smul_sub, smul_smul, sub_smul]
      abel
    rw [hSplit]
    calc
      _ ≤ ‖α • (f - ζ • g)‖ + ‖(α*ζ - β) • g‖ := norm_add_le _ _
      _ ≤ 1 * δ + δ * ‖g‖ := by
        rw [norm_smul, norm_smul]
        exact add_le_add (mul_le_mul hα hfg (norm_nonneg _) zero_le_one)
          (mul_le_mul_of_nonneg_right hαβ (norm_nonneg _))
      _ = _ := by ring
  constructor
  · simpa only [LinearIsometryEquiv.norm_map] using hBound ha h₁ hCoeff
  · have ha' : ‖conj a‖ ≤ 1 := by simpa only [Complex.norm_conj] using ha
    have hCoeff' : ‖conj a * conj z - conj b‖ ≤ δ := by
      have h := (Complex.norm_conj (a*z - b)).trans_le hCoeff
      simpa only [map_sub, map_mul] using h
    simpa only [LinearIsometryEquiv.norm_map] using hBound ha' h₂ hCoeff'

end QG.Scalar.Fields
