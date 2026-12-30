import QG.Scalar.Fields.Probes.Moments.ResponseUncoveredReturn

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Spectral
open ScalarModel.BH (r)
open private response_graph_geometric_series from QG.Scalar.Fields.Probes.Moments.ResponseUncoveredReturn

set_option autoImplicit false

/-- Interpolating the norm and order-`2*p` graph prices gives a summable order-`p` graph price. -/
theorem response_power_errors {H : Hilbert} (E : Spectrum H) (hE : E.nonnegative)
    {p q B D P : ℝ} (hp : 0 ≤ p) (hB : 0 ≤ B) (hD : 0 ≤ D) (hP : 0 ≤ P) (e : ℕ → H.E)
    (hNorm : ∀ j, ‖e j‖ ≤ B * r j ^ (-q - 2) * P)
    (hTop : ∀ j, E.graphBound (2*p) (e j) (D * r j ^ q * P)) :
    ∃ u, HasSum e u ∧ E.graphBound p u (2 * Real.sqrt (B * D) * P) := by
  let K := Real.sqrt (B * D) * P
  have hRow (j : ℕ) : E.graphBound p (e j) (K * (1 / 2 : ℝ)^j) := by
    obtain ⟨z, hz, hzN⟩ := hTop j
    have hZero : Graph (E.power 0) (e j) (e j) := by rw [powerZero]
    obtain ⟨w, hw, hwN⟩ := powerMidpoint hE (by positivity : (0 : ℝ) ≤ 2*p) hZero hz
    rw [show ((0 : ℝ) + 2*p)/2 = p by ring] at hw
    have hr : 0 < r j := by unfold r; positivity
    have hInverse : (r j)⁻¹ = (1 / 2 : ℝ)^j := by
      rw [r, div_pow, one_pow, one_div]
    have hPower : r j ^ (-q - 2) * r j ^ q = ((1 / 2 : ℝ)^j)^2 := by
      rw [← Real.rpow_add hr, show -q - 2 + q = -2 by ring, Real.rpow_neg hr.le,
        Real.rpow_two, ← inv_pow, hInverse]
    refine ⟨w, hw, ?_⟩
    apply (sq_le_sq₀ (norm_nonneg w) (by dsimp only [K]; positivity)).mp
    calc
      ‖w‖^2 ≤ ‖e j‖ * ‖z‖ := hwN
      _ ≤ (B * r j ^ (-q - 2) * P) * (D * r j ^ q * P) :=
        mul_le_mul (hNorm j) hzN (norm_nonneg _) (by positivity)
      _ = (B * D) * P^2 * (r j ^ (-q - 2) * r j ^ q) := by ring
      _ = (K * (1 / 2 : ℝ)^j)^2 := by
        dsimp only [K]
        rw [hPower, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hB hD)]
  obtain ⟨u, hu, hGraph⟩ := response_graph_geometric_series E hE hp
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num) e hRow
  have hSum : K / (1 - (1 / 2 : ℝ)) = 2 * Real.sqrt (B * D) * P := by
    dsimp only [K]
    ring
  exact ⟨u, hu, hSum ▸ hGraph⟩

/-- The midpoint of the norm and second-graph prices is summable
in the first energy graph at the original dyadic index. -/
theorem response_group_error {H : Hilbert} (E : Spectrum H) (hE : E.nonnegative)
    {q B D P : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (hP : 0 ≤ P) (e : ℕ → H.E)
    (hNorm : ∀ j, ‖e j‖ ≤ B * r j ^ (-q - 2) * P)
    (hTop : ∀ j, E.graphBound 2 (e j) (D * r j ^ q * P)) :
    ∃ u, HasSum e u ∧ E.graphBound 1 u (2 * Real.sqrt (B * D) * P) := by
  have h : ∀ j, E.graphBound (2*1) (e j) (D * r j ^ q * P) := by
    simpa only [mul_one] using hTop
  exact response_power_errors E hE zero_le_one hB hD hP e hNorm h

end QG.Scalar.Fields
