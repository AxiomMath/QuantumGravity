import QG.Scalar.Scattering.Products.OrderedExtension
import QG.Scalar.Scattering.Products.OrderedGram
import QG.Scalar.Scattering.Products.OrderedPower

/-! Complex extension of bounded real prescriptions on count one. -/

noncomputable section

open scoped BigOperators ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition
open private extendHilbertFamily from QG.Scalar.Scattering.Products.OrderedExtension

private theorem orderedPower_one_norm_sq {H : Hilbert} (S : Sectors H)
    {ι : Type} [Fintype ι] (u : ι → realFrameSpace) (z : ι → ℂ) :
    ‖∑ i, z i • orderedPower S 1 (u i)‖ ^ 2 =
      ‖∑ i, (z i).re • u i‖ ^ 2 + ‖∑ i, (z i).im • u i‖ ^ 2 := by
  have hEntry (i l : ι) :
      (conj (z i) * z l * ⟪orderedPower S 1 (u i), orderedPower S 1 (u l)⟫_ℂ).re =
        (z i).re * (z l).re * ⟪u i, u l⟫_ℝ + (z i).im * (z l).im * ⟪u i, u l⟫_ℝ := by
    rw [orderedPower_inner]
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  have hReal {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (v : ι → V) (t : ι → ℝ) :
      ‖∑ i, t i • v i‖ ^ 2 = ∑ i, ∑ l, t i * t l * ⟪v i, v l⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [real_inner_smul_right, mul_assoc]
  rw [← orderedForm_inner (fun i => orderedPower S 1 (u i)) z]
  erw [hReal u (fun i => (z i).re), hReal u (fun i => (z i).im)]
  simp_rw [orderedForm, Complex.re_sum, hEntry, Finset.sum_add_distrib]

/-- Extend a bounded real-linear prescription on the real frame powers to
a bounded complex-linear map supported on count one. -/
theorem orderedFrameExtension {H : Hilbert} (S : Sectors H)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (d : realFrameSpace → E) (ha : ∀ u v, d (u + v) = d u + d v)
    (hs : ∀ (t : ℝ) u, d (t • u) = t • d u)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ u, ‖d u‖ ≤ B * ‖u‖) :
    ∃ T : H.E →L[ℂ] E, (∀ u, T (orderedPower S 1 u) = d u) ∧
      (∀ v, T (orderedCount S 1 v) = T v) ∧ ‖T‖ ≤ 2 * B := by
  let D : realFrameSpace →ₗ[ℝ] E :=
    { toFun := d, map_add' := ha, map_smul' := hs }
  have hFinite (k : ℕ) (u : Fin k → realFrameSpace) (z : Fin k → ℂ) :
      ‖∑ i, z i • d (u i)‖ ≤ (2 * B) * ‖∑ i, z i • orderedPower S 1 (u i)‖ := by
    let a := ∑ i, (z i).re • u i
    let b := ∑ i, (z i).im • u i
    let w := ∑ i, z i • orderedPower S 1 (u i)
    have hSq : ‖w‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := orderedPower_one_norm_sq S u z
    have hA : ‖a‖ ≤ ‖w‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [hSq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have hB' : ‖b‖ ≤ ‖w‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [hSq]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have hSum : (∑ i, z i • d (u i)) = d a + Complex.I • d b := by
      change _ = D (∑ i, (z i).re • u i) + Complex.I • D (∑ i, (z i).im • u i)
      simp only [map_sum, map_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul,
        mul_comm Complex.I, Complex.re_add_im]
      rfl
    rw [hSum]
    calc
      _ ≤ ‖d a‖ + ‖d b‖ := by
        simpa only [norm_smul, Complex.norm_I, one_mul] using norm_add_le (d a) (Complex.I • d b)
      _ ≤ B * ‖a‖ + B * ‖b‖ := add_le_add (hb a) (hb b)
      _ ≤ B * ‖w‖ + B * ‖w‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hA hB) (mul_le_mul_of_nonneg_left hB' hB)
      _ = _ := by change _ = (2 * B) * ‖w‖; ring
  have h₂B : 0 ≤ 2 * B := mul_nonneg (by norm_num) hB
  obtain ⟨L, hL, hNorm⟩ := extendHilbertFamily (orderedPower S 1) d h₂B hFinite
  let P := orderedCount S 1
  have hPP (v : H.E) : P (P v) = P v := by
    change orderedCount S 1 (orderedCount S 1 v) = orderedCount S 1 v
    rw [orderedCount_count, ite_eq_left rfl]
  have hProj : IsStarProjection P :=
    ⟨ContinuousLinearMap.ext hPP, orderedCount_adjoint S 1⟩
  refine ⟨L ∘L P, ?_, ?_, ContinuousLinearMap.opNorm_le_bound _ h₂B ?_⟩
  · intro u
    change L (orderedCount S 1 (orderedPower S 1 u)) = d u
    rw [orderedCount_power, hL]
  · intro v
    change L (P (P v)) = L (P v)
    rw [hPP]
  · intro v
    have hP : ‖P v‖ ≤ ‖v‖ := by
      simpa only [one_mul] using P.le_of_opNorm_le (hProj.norm_le _) v
    exact (hNorm (P v)).trans (mul_le_mul_of_nonneg_left hP h₂B)

end QG.Scalar.Scattering
