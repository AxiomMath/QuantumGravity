import QG.Scalar.Scattering.DatedPackets.FieldJoinWave

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel

open private fieldJoinAppend fieldJoinAppend_preserving
  from QG.Scalar.Scattering.DatedPackets.FieldJoinWave

private theorem softMarkSquare_head (q y : Shell 2) :
    ![Fin.append q y 0, Fin.append q y 1] = q := by
  funext i
  fin_cases i <;> rfl

/-- The product of two copies of the marked profile at the same first pair. -/
def softMarkSquare (f : Shell 2 → Space3 → ℂ) (k : Shell 4) : ℂ :=
  f ![k 0, k 1] (k 2) * conj (f ![k 0, k 1] (k 3))

/-- Integrating the four-slot product gives the squared norm of the integrated profile. -/
theorem softMark_square {f : Shell 2 → Space3 → ℂ} (hi : Integrable (softMarkSquare f) volume) :
    Integrable (fun q => ‖∫ p, f q p‖ ^ 2) volume ∧
      (∫ k, softMarkSquare f k) = ((∫ q, ‖∫ p, f q p‖ ^ 2 : ℝ) : ℂ) := by
  let A := fieldJoinAppend 2 2
  have hA : MeasurePreserving A ((volume : Measure (Shell 2)).prod volume) volume :=
    fieldJoinAppend_preserving 2 2
  let G (z : Shell 2 × Shell 2) := f z.1 (z.2 0) * conj (f z.1 (z.2 1))
  have happ (z : Shell 2 × Shell 2) : softMarkSquare f (A z) = G z := by
    change softMarkSquare f (Fin.append z.1 z.2) = G z
    rw [softMarkSquare, softMarkSquare_head]
    rfl
  have hG : Integrable G ((volume : Measure (Shell 2)).prod volume) :=
    (hA.integrable_comp_of_integrable hi).congr (ae_of_all _ happ)
  have hPair (q : Shell 2) :
      (∫ y : Shell 2, G (q, y)) = ((‖∫ p, f q p‖ ^ 2 : ℝ) : ℂ) := by
    let e : Shell 2 ≃ᵐ Space3 × Space3 := MeasurableEquiv.finTwoArrow
    calc
      _ = ∫ y, f q y.1 * conj (f q y.2) ∂(volume : Measure Space3).prod volume :=
        (volume_preserving_finTwoArrow Space3).integral_comp e.measurableEmbedding
          (fun y => f q y.1 * conj (f q y.2))
      _ = _ := by
        rw [integral_prod_mul (f q) (fun p => conj (f q p)), integral_conj, Complex.mul_conj']
        norm_cast
  refine ⟨?_, ?_⟩
  · have hReal : Integrable (fun q => (∫ y, G (q, y)).re) volume := hG.integral_prod_left.re
    simpa only [hPair, Complex.ofReal_re] using hReal
  · calc
      _ = ∫ z, softMarkSquare f (A z) ∂(volume : Measure (Shell 2)).prod volume :=
        (hA.integral_comp A.measurableEmbedding (softMarkSquare f)).symm
      _ = ∫ z, G z ∂(volume : Measure (Shell 2)).prod volume :=
        integral_congr_ae (ae_of_all _ happ)
      _ = _ := by
        rw [integral_prod G hG]
        simp_rw [hPair, integral_complex_ofReal]

/-- A bound on the first pair stays integrable when the last two momenta lie in a bounded ball. -/
theorem softMark_box {B : Shell 2 → ℝ} (hb : Integrable B volume) (R : ℝ) :
    Integrable (fun k : Shell 4 => if ‖k 2‖ ≤ R ∧ ‖k 3‖ ≤ R then B ![k 0, k 1] else 0)
      volume := by
  let A := fieldJoinAppend 2 2
  have hA : MeasurePreserving A ((volume : Measure (Shell 2)).prod volume) volume :=
    fieldJoinAppend_preserving 2 2
  let C : Space3 → ℝ := (Metric.closedBall (0 : Space3) R).indicator (fun _ => 1)
  have hC : Integrable C volume :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  have hTail : Integrable (fun y : Shell 2 => C (y 0) * C (y 1)) volume :=
    (volume_preserving_finTwoArrow Space3).integrable_comp_of_integrable (hC.mul_prod hC)
  apply (hA.integrable_comp_emb A.measurableEmbedding).mp
  refine (hb.mul_prod hTail).congr (ae_of_all _ fun z => ?_)
  rcases z with ⟨q, y⟩
  change B q * (C (y 0) * C (y 1)) =
    if ‖Fin.append q y 2‖ ≤ R ∧ ‖Fin.append q y 3‖ ≤ R then
      B ![Fin.append q y 0, Fin.append q y 1] else 0
  rw [softMarkSquare_head]
  change B q * (C (y 0) * C (y 1)) =
    if ‖y 0‖ ≤ R ∧ ‖y 1‖ ≤ R then B q else 0
  by_cases h₀ : ‖y 0‖ ≤ R <;> by_cases h₁ : ‖y 1‖ ≤ R <;>
    simp [C, Metric.mem_closedBall, dist_zero_right, h₀, h₁]

end QG.Scalar.Scattering
