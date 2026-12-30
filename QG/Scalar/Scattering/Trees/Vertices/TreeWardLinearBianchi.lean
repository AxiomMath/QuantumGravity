import QG.Scalar.Scattering.Trees.Vertices.TreeWardLinearSymbol

/-! The contracted Bianchi identity at the flat symbol. -/

noncomputable section
open scoped Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel

private theorem flatTrace_linearRicci (p : Index → ℂ) (H : CTensor) :
    flatTrace (linearRicciSymbol p H) =
      wardDot p (flatDivergence p H) - waveSquare p * flatTrace H := by
  have h (i : Index) :
      wardSign i * linearRicciSymbol p H i i =
        wardSign i * p i * flatDivergence p H i -
          (2 : ℂ)⁻¹ * waveSquare p * (wardSign i * H i i) -
          (2 : ℂ)⁻¹ * flatTrace H * (wardSign i * p i * p i) := by
    simp only [linearRicciSymbol, Matrix.of_apply]
    ring
  change (∑ i, wardSign i * linearRicciSymbol p H i i) = _
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change wardDot p (flatDivergence p H) - (2 : ℂ)⁻¹ * waveSquare p * flatTrace H -
    (2 : ℂ)⁻¹ * flatTrace H * waveSquare p = _
  ring

private theorem flatDivergence_linearRicci (p : Index → ℂ) (H : CTensor) (j : Index) :
    flatDivergence p (linearRicciSymbol p H) j =
      (2 : ℂ)⁻¹ * p j * (wardDot p (flatDivergence p H) - waveSquare p * flatTrace H) := by
  have h (i : Index) :
      wardSign i * p i * linearRicciSymbol p H i j =
        (2 : ℂ)⁻¹ * (p j * (wardSign i * p i * flatDivergence p H i) -
          p j * flatTrace H * (wardSign i * p i * p i) +
          flatDivergence p H j * (wardSign i * p i * p i) -
          waveSquare p * (wardSign i * p i * H i j)) := by
    simp only [linearRicciSymbol, Matrix.of_apply]
    ring
  change (∑ i, wardSign i * p i * linearRicciSymbol p H i j) = _
  simp only [h, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  change (2 : ℂ)⁻¹ * (p j * wardDot p (flatDivergence p H) -
    p j * flatTrace H * waveSquare p + flatDivergence p H j * waveSquare p -
    waveSquare p * flatDivergence p H j) = _
  ring

theorem flatDivergence_linearEinstein (p : Index → ℂ) (H : CTensor) (j : Index) :
    flatDivergence p (flatTraceReverse (linearRicciSymbol p H)) j = 0 := by
  simp only [flatTraceReverse, flatDivergence_sub, flatDivergence_smul, flatDivergence_eta,
    flatDivergence_linearRicci, flatTrace_linearRicci]
  ring

theorem linearEulerSymbol_bianchi (p : Index → ℂ) (U : Mode) (j : Index) :
    (∑ i, p i * (linearEulerSymbol p U).1 i j) = 0 := by
  let F := flatTraceReverse (linearRicciSymbol p U.1)
  let J := flatRaise F
  have h := flatDivergence_linearEinstein p U.1 j
  rw [show flatTraceReverse (linearRicciSymbol p U.1) = flatRaise J by exact
    (flatRaise_involution F).symm, flatRaisedDivergence] at h
  have he : wardSign j ≠ 0 := by
    by_cases hj : j = 0 <;> simp [wardSign, hj]
  have hJ := (mul_eq_zero.mp h).resolve_left he
  change (∑ i, p i * (((-2 : ℂ) • J) i j)) = 0
  calc
    _ = (-2 : ℂ) * ∑ i, p i * J i j := by
      simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [hJ, mul_zero]

end QG.Scalar.Scattering
