import QG.ScalarModel.Fock

/-! The two internal and five external momenta of a three-cubic tree. -/

noncomputable section

namespace QG.Scalar.Scattering

open ScalarModel

/-- The seven tree momenta in the two internal and two external coordinates.
The last momentum is the external leg at the middle vertex. -/
def fastTreeLeg : Fin 7 → Shell 4 →ₗ[ℝ] Space3 :=
  let coord (i : Fin 4) : Shell 4 →ₗ[ℝ] Space3 := LinearMap.proj i
  ![coord 0, coord 1, coord 2, coord 0 - coord 2, coord 3, coord 1 - coord 3,
    -(coord 0 + coord 1)]

theorem fastTreeLeg_apply (i : Fin 7) (k : Shell 4) :
    fastTreeLeg i k = ![k 0, k 1, k 2, k 0 - k 2, k 3, k 1 - k 3, -(k 0 + k 1)] i := by
  fin_cases i <;> rfl

theorem fastTreeLeg_surjective (i : Fin 7) : Function.Surjective (fastTreeLeg i) := by
  intro q
  fin_cases i
  · exact ⟨![q, 0, 0, 0], rfl⟩
  · exact ⟨![0, q, 0, 0], rfl⟩
  · exact ⟨![0, 0, q, 0], rfl⟩
  · refine ⟨![q, 0, 0, 0], ?_⟩
    change q - 0 = q
    exact sub_zero q
  · exact ⟨![0, 0, 0, q], rfl⟩
  · refine ⟨![0, q, 0, 0], ?_⟩
    change q - 0 = q
    exact sub_zero q
  · refine ⟨![-q, 0, 0, 0], ?_⟩
    change -(-q + 0) = q
    rw [add_zero, neg_neg]

/-- A nonzero set of weights gives a nonzero combination of the leg norms
on some collinear packet. -/
theorem fastTreeLeg_witness {w : Fin 7 → ℝ} (hw : w ≠ 0) :
    ∃ v : Shell 4, (∑ i, w i * ‖fastTreeLeg i v‖) ≠ 0 := by
  by_contra! hzero
  let e : Space3 := EuclideanSpace.single 0 (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have hLine (a b c d : ℝ) :
      w 0 * |a| + w 1 * |b| + w 2 * |c| + w 3 * |a - c| +
        w 4 * |d| + w 5 * |b - d| + w 6 * |a + b| = 0 := by
    have h := hzero ![a • e, b • e, c • e, d • e]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
    change w 0 * ‖a • e‖ + (w 1 * ‖b • e‖ + (w 2 * ‖c • e‖ +
      (w 3 * ‖a • e - c • e‖ + (w 4 * ‖d • e‖ +
        (w 5 * ‖b • e - d • e‖ + w 6 * ‖-(a • e + b • e)‖))))) = 0 at h
    simpa only [← sub_smul, ← add_smul, norm_neg, norm_smul, Real.norm_eq_abs, he, mul_one,
      add_assoc] using h
  have h0 := hLine 1 0 0 0
  have h1 := hLine 0 1 0 0
  have h2 := hLine 0 0 1 0
  have h3 := hLine 0 0 0 1
  have h02 := hLine 1 0 1 0
  have h13 := hLine 0 1 0 1
  have h01 := hLine 1 (-1) 0 0
  norm_num at h0 h1 h2 h3 h02 h13 h01
  apply hw
  funext i
  change w i = 0
  fin_cases i
  · change w 0 = 0
    linarith only [h0, h1, h2, h02, h01]
  · change w 1 = 0
    linarith only [h0, h1, h3, h13, h01]
  · change w 2 = 0
    linarith only [h0, h2, h02]
  · change w 3 = 0
    linarith only [h0, h2, h02]
  · change w 4 = 0
    linarith only [h1, h3, h13]
  · change w 5 = 0
    linarith only [h1, h3, h13]
  · change w 6 = 0
    linarith only [h0, h1, h01]

end QG.Scalar.Scattering
