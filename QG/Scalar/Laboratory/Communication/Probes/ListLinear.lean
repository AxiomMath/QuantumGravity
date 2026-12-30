import QG.Scalar.Laboratory.Communication.Probes.ListControl

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open private legConj_norm from QG.Scalar.Fields.SplitStress.LabSplitFubini
open private normalization_pos from QG.Scalar.Fields.SplitStress.LabSplitPhases

/-- Only the derivative slot can escape, and the other two legs then
cost at most four in the total signed momentum. -/
theorem listLinear (c : Constants) (R : Smoothing) :
    ∃ D ≥ (0 : ℝ), ∀ j a n (q : Shell 3) (b : Fin 3 → Bool), ‖q 1‖ ≤ 2 → ‖q 2‖ ≤ 2 →
      ‖labSplitLegConj a (labSplitY c 1 j (q 0) sc * labSplitProbeProfile R n (q 0))‖ ≤
        D * (1 + ‖signedVector b q‖)^5 * logTail (q 0) := by
  obtain ⟨A,hA,h⟩ := labSplitY_norm_le c
  let D := A * labSplitFourierNormalization
  have hD : 0 ≤ D := mul_nonneg hA normalization_pos.le
  refine ⟨D * 5^5, by positivity, ?_⟩
  intro j a n q b h₁ h₂
  let u (i : Fin 3) := -(reflectLeg (b i) (q i))
  have norm_u (i) : ‖u i‖ = ‖q i‖ := by simp only [u, norm_neg, norm_reflectLeg]
  have eq : signedVector b q - (u 1 + u 2) = u 0 := by
    change (∑ i, u i) - _ = _
    rw [Fin.sum_univ_three]
    abel
  have hs : 1 + ‖q 0‖ ≤ 5 * (1 + ‖signedVector b q‖) := by
    have hb := norm_sub_le (signedVector b q) (u 1 + u 2)
    rw [eq, norm_u] at hb
    have hc := norm_add_le (u 1) (u 2)
    rw [norm_u, norm_u] at hc
    linarith [norm_nonneg (signedVector b q)]
  have hx : Real.sqrt ‖q 0‖ ≤ 1 + ‖q 0‖ := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith [norm_nonneg (q 0)]
  have hn : ‖labSplitProbeProfile R n (q 0)‖ ≤ labSplitFourierNormalization :=
    labSplitFourierProfile_norm_le R _
  rw [legConj_norm, norm_mul]
  calc
    _ ≤ (A * Real.sqrt ‖q 0‖) * labSplitFourierNormalization :=
      mul_le_mul (h 1 Matrix.PosDef.one (by intros; norm_num) j (q 0) sc) hn
        (norm_nonneg _) (by positivity)
    _ = D * Real.sqrt ‖q 0‖ := by unfold D; ring
    _ ≤ D * (1 + ‖q 0‖) := mul_le_mul_of_nonneg_left hx hD
    _ = D * (1 + ‖q 0‖)^5 * radialTail (q 0) := by
      unfold radialTail
      field_simp
    _ ≤ D * (5 * (1 + ‖signedVector b q‖))^5 * logTail (q 0) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs _) hD)
        (logTail_ge _) (radialTail_pos _).le (by positivity)
    _ = _ := by rw [mul_pow, ← mul_assoc]

end QG.Scalar.Measurements.Laboratory
