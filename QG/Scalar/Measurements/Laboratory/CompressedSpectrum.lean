import QG.ScalarModel.LabCompression
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.BoundedBlockSpectrum

/-! Spectral graph, window and commutation for the compressed laboratory clock. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel
open QG.Scalar.Binding.BoundedBlockSpectrum

set_option autoImplicit false

private theorem compressed_shift_sa {H : Hilbert} (j : ℕ) {P A : Op H}
    (hp : IsStarProjection P) (hA : IsSelfAdjoint A) :
    IsSelfAdjoint ((physicalS j)⁻¹ • (P*A*P)) := by
  change star ((physicalS j)⁻¹ • (P*A*P)) = _
  simp only [star_smul, star_trivial, star_mul, hp.isSelfAdjoint.star_eq, hA.star_eq, mul_assoc]

/-- The compressed clock is self-adjoint on the full Hilbert space. -/
theorem compressed_sa {H : Hilbert} {j : ℕ} {P A : Op H}
    (hp : IsStarProjection P) (hA : IsSelfAdjoint A ∧ ‖A‖ ≤ physicalS j) :
    IsSelfAdjoint (Lab.compressed j P A) := by
  have hBase : IsSelfAdjoint (baseMass j • (1 : Op H)) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using
      IsSelfAdjoint.algebraMap (Op H) (star_trivial (baseMass j))
  exact hBase.add (compressed_shift_sa j hp hA.1)

/-- The spectral graph is everywhere defined, its unit cut has radius one,
and every measurable cut commutes with the laboratory projection. -/
theorem compressed_tests {H : Hilbert} {j : ℕ} {P A : Op H}
    (hp : IsStarProjection P) (hA : IsSelfAdjoint A ∧ ‖A‖ ≤ physicalS j) :
    let S := boundedSpectrum (Lab.compressed j P A) (compressed_sa hp hA)
    (∀ v, Graph S.operator v (Lab.compressed j P A v)) ∧
      S.P (Set.Icc (baseMass j - 1) (baseMass j + 1)) = 1 ∧
      ∀ B : Set ℝ, MeasurableSet B → Commute (S.P B) P := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro v
    rw [boundedSpectrum_operator, Recognition.everywhereGraph]
  · let X : Op H := (physicalS j)⁻¹ • (P*A*P)
    have hSX : IsSelfAdjoint X := compressed_shift_sa j hp hA.1
    have hS : 0 < physicalS j := by unfold physicalS; positivity
    have hP : ‖P‖ ≤ 1 := IsStarProjection.norm_le P hp
    have hPAP : ‖P*A*P‖ ≤ physicalS j := by
      calc
        _ ≤ ‖P*A‖ * ‖P‖ := norm_mul_le _ _
        _ ≤ (‖P‖ * ‖A‖) * ‖P‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg P)
        _ ≤ (1 * physicalS j) * 1 := by
          gcongr
          exact hA.2
        _ = _ := by rw [one_mul, mul_one]
    have hNorm : ‖X‖ ≤ 1 := by
      have hInv := inv_nonneg.mpr hS.le
      dsimp only [X]
      rw [norm_smul, Real.norm_of_nonneg hInv]
      exact (mul_le_mul_of_nonneg_left hPAP hInv).trans_eq (inv_mul_cancel₀ hS.ne')
    have hLower : algebraMap ℝ (Op H) (-1) ≤ X := by
      refine (algebraMap_mono (Op H) (neg_le_neg hNorm)).trans ?_
      simpa only [map_neg] using hSX.neg_algebraMap_norm_le_self
    have hUpper : X ≤ algebraMap ℝ (Op H) 1 :=
      hSX.le_algebraMap_norm_self.trans (algebraMap_mono (Op H) hNorm)
    apply boundedSpectrum_cut_Icc
    · calc
        algebraMap ℝ (Op H) (baseMass j - 1) =
            baseMass j • (1 : Op H) + algebraMap ℝ (Op H) (-1) := by
          simp only [sub_eq_add_neg, map_add, Algebra.algebraMap_eq_smul_one]
        _ ≤ Lab.compressed j P A := add_le_add_right hLower _
    · calc
        Lab.compressed j P A ≤ baseMass j • (1 : Op H) + algebraMap ℝ (Op H) 1 :=
          add_le_add_right hUpper _
        _ = algebraMap ℝ (Op H) (baseMass j + 1) := by
          simp only [map_add, Algebra.algebraMap_eq_smul_one]
  · intro B hB
    apply boundedSpectrum_commutes _ _ P hp ?_ hB
    have hPAP : Commute (P*A*P) P := by
      show (P*A*P)*P = P*(P*A*P)
      calc
        _ = (P*A)*(P*P) := mul_assoc _ _ _
        _ = P*A*P := by rw [hp.isIdempotentElem.eq]
        _ = (P*P)*A*P := by rw [hp.isIdempotentElem.eq]
        _ = _ := by simp only [mul_assoc]
    exact ((Commute.one_left P).smul_left (baseMass j)).add_left
      (hPAP.smul_left (physicalS j)⁻¹)

end QG.Scalar.Measurements.Laboratory
