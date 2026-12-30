import QG.Scalar.Fields.Transfers.MovingOrderedWaitSoft

/-! Column estimates for the ordered slack gate. -/

noncomputable section

open scoped Polynomial

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

private theorem slack_column_mul {H : Hilbert} {A B : Op H} {a b eA eB : ℝ} {u : H.E}
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hb : |b| ≤ 1)
    (heA : ‖A u - a • u‖ ≤ eA) (heB : ‖B u - b • u‖ ≤ eB) :
    ‖A * B‖ ≤ 1 ∧ ‖(A * B) u - (a * b) • u‖ ≤ eA + eB := by
  refine ⟨(norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hA).trans hB), ?_⟩
  have hsplit : (A * B) u - (a * b) • u = A (B u - b • u) + b • (A u - a • u) := by
    rw [map_sub, ContinuousLinearMap.map_smul_of_tower, smul_sub, smul_smul, mul_comm b a]
    change A (B u) - _ = _
    abel
  rw [hsplit]
  calc
    _ ≤ ‖A (B u - b • u)‖ + ‖b • (A u - a • u)‖ := norm_add_le _ _
    _ ≤ eB + eA := by
      refine add_le_add ((A.le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hA).trans heB)) ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans heA
    _ = eA + eB := add_comm _ _

/-- The sine square and the ordered cosine-step-polynomial product charge
one column error for each occurrence of a factor. -/
theorem newton_slack_column {H : Hilbert} (p : ℝ[X]) {M J K U : Op H}
    {j k t v δ ε : ℝ} {u : H.E} (hJ : ‖J‖ ≤ 1) (hK : ‖K‖ ≤ 1) (hU : ‖U‖ ≤ 1)
    (hP : ‖Polynomial.aeval M p‖ ≤ 1) (hj : |j| ≤ 1) (hk : |k| ≤ 1)
    (ht : |t| ≤ 1) (hv : |v| ≤ 1)
    (heJ : ‖J u - j • u‖ ≤ δ) (heK : ‖K u - k • u‖ ≤ δ) (heU : ‖U u - t • u‖ ≤ δ)
    (heP : ‖(Polynomial.aeval M p) u - v • u‖ ≤ ε) :
    ‖movingOrderedWait_slackGate p M J K U u - (j^2 + k*t*v*t*k) • u‖ ≤ 6*δ + ε := by
  obtain ⟨_, heJJ⟩ := slack_column_mul hJ hJ hj heJ heJ
  obtain ⟨hKU, heKU⟩ := slack_column_mul hK hU ht heK heU
  obtain ⟨hKUP, heKUP⟩ := slack_column_mul hKU hP hv heKU heP
  obtain ⟨hKUPU, heKUPU⟩ := slack_column_mul hKUP hU ht heKUP heU
  obtain ⟨_, heKUPUK⟩ := slack_column_mul hKUPU hK hk heKUPU heK
  rw [movingOrderedWait_slackGate, pow_two, pow_two, add_apply, add_smul, add_sub_add_comm]
  exact ((norm_add_le _ _).trans (add_le_add heJJ heKUPUK)).trans_eq (by ring)

/-- The scalar slack gate lies in the unit interval on the trigonometric
identity when the step is contractive and the polynomial value is in that interval. -/
theorem newton_slack_scalar {j k t v : ℝ} (hTrig : j^2 + k^2 = 1) (ht : |t| ≤ 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) : j^2 + k*t*v*t*k ∈ Set.Icc (0 : ℝ) 1 := by
  have ht₂ : t^2 ≤ 1 := (sq_le_one_iff_abs_le_one t).mpr ht
  have htv : t^2 * v ≤ 1 := (mul_le_of_le_one_left hv.1 ht₂).trans hv.2
  have hform : j^2 + k*t*v*t*k = j^2 + k^2 * (t^2 * v) := by ring
  rw [hform]
  refine ⟨add_nonneg (sq_nonneg j) (mul_nonneg (sq_nonneg k) (mul_nonneg (sq_nonneg t) hv.1)), ?_⟩
  calc
    _ ≤ j^2 + k^2 * 1 := add_le_add le_rfl (mul_le_mul_of_nonneg_left htv (sq_nonneg k))
    _ = 1 := by simpa only [mul_one] using hTrig

end QG.Scalar.Fields
