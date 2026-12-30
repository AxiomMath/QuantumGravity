import QG.Scalar.BlackHoles.Binding.MovingFibres.HardLargeShell

/-! The full ordinary hard test includes the actual inserted carrier legs. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PolygonView QG.Canonical.BodyPlacement
open scoped Classical Topology

namespace QG.Scalar.Binding.HardLarge

variable {c : Constants} {b : Radius} {s : IdleLaw.Setting}
variable {μ : Measure Mat3} {shape : Shape41 → Order}
variable {n : ℕ} {k : Shell n}

private theorem scaledFrequency (c : Constants) (v : Space3) :
    frequency c (c.length⁻¹ • v) = ‖v‖ := by
  have h : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  rw [frequency, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h),
    ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]

/-- In the actual chart the carrier contributes exactly the row energy,
including its scalar leg when present. -/
theorem insert_energy {A : Chart s μ shape} {odd : Bool} {a : Row}
    (ha : a ∈ A.domain odd) (c : Constants) (k : Shell n) :
    Body.energy c (insertMomenta c odd (A.momenta a) k) = a.energy + Body.energy c k := by
  have h := A.regular odd a ha
  have hScalar := h.2.2.2.2.1
  have hHeight := h.2.2.2.2.2.2.2.2.2.1
  change height (shape a.shape) a (A.scale a) = a.energy - ‖a.scalar‖ at hHeight
  unfold Body.energy insertMomenta
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, scaledFrequency]
  change height (shape a.shape) a (A.scale a) +
    (∑ _ : Fin (scalarCount odd), ‖a.scalar‖) + (∑ i, frequency c (k i)) = _
  rw [hHeight]
  cases odd
  · have hzero : a.scalar = 0 := by simpa only [Bool.false_eq_true, ↓reduceIte] using hScalar
    simp [scalarCount, hzero]
  · change a.energy - ‖a.scalar‖ + (∑ _ : Fin 1, ‖a.scalar‖) +
      (∑ i, frequency c (k i)) = a.energy + (∑ i, frequency c (k i))
    rw [Fin.sum_univ_one, sub_add_cancel]

/-- Adding the carrier preserves a lower bound on any frequency-band sum. -/
theorem bandSum_le_insert (odd : Bool) (q : CarrierMomenta) (k : Shell n) (I : Set ℝ) :
    Body.bandSum c k I ≤ Body.bandSum c (insertMomenta c odd q k) I := by
  unfold Body.bandSum insertMomenta
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  apply le_add_of_nonneg_left
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact frequency_nonneg _ _
  · exact le_rfl

/-- The chart energy of the carrier is at most five times the dyad radius
on the active mass interval. -/
theorem chart_energy_le {A : Chart s μ shape} {odd : Bool} {a : Row}
    (ha : a ∈ A.domain odd) (hR : 9 ≤ r s.1)
    (hMass : s.2.1 ∈ Icc (0.45 * r s.1) (2.1 * r s.1)) :
    a.energy ≤ 5 * r s.1 := by
  have hm0 : 0 < s.2.1 := (by linarith : 0 < 0.45 * r s.1).trans_le hMass.1
  have hLog : 1 ≤ Real.log s.2.1 :=
    (Real.le_log_iff_exp_le hm0).mpr
      (Real.exp_one_lt_three.le.trans ((by linarith : 3 ≤ 0.45 * r s.1).trans hMass.1))
  have hDen := Real.one_le_sqrt.mpr hLog
  have hReserve : reserve s ≤ s.2.1 := div_le_self hm0.le hDen
  have hEnergy := (A.regular odd a ha).2.1.2
  linarith only [hReserve, hEnergy, hMass.2, hR]

/-- The ordinary hard-window and high kinetic-energy multipliers have
empty intersection on inserted tuples with the canonical high residual test. -/
theorem eventually_inserted_high_joint_empty (p : Body.Calibration b) {ε K B : ℝ}
    (hε : 0 < ε) (hK : 0 ≤ K) (hB : 0 ≤ B) :
    ∃ δ > (0 : ℝ), δ < 1 ∧ ∀ᶠ m : ℝ in atTop,
      ∀ {s : IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order}
        {A : Chart s μ shape} {odd : Bool} {a : Row} {n : ℕ} {k : Shell n}
        {σ : Spins n} {e M τ C : ℝ},
        a ∈ A.domain odd → a.energy ≤ B * r s.1 →
        threshold s < M → C ≤ K * r s.1 ^ (1 / 10 : ℝ) → τ ≤ 1 / 2048 →
        EmissionRest.High c p s e M τ C k σ →
        |Body.bandSum c (insertMomenta c odd (A.momenta a) k) (Ioi (m ^ (1 / 4 : ℝ))) - m| ≤
          m * δ →
        Body.energy c (insertMomenta c odd (A.momenta a) k) ≤
          (1 + ε) * (Body.kappa p true) ^ (-8 / 3 : ℝ) * m ^ (5 / 3 : ℝ) := by
  obtain ⟨δ, hδ, hδ1, h⟩ := eventually_high_excess (c := c) p hε hK hB
  refine ⟨δ, hδ, hδ1, ?_⟩
  filter_upwards [h] with m hm
  intro s μ shape A odd a n k σ e M τ C ha hA hs hC hτ hHigh hwin
  by_contra! hbad
  have hE : Body.energy c (insertMomenta c odd (A.momenta a) k) ≤ Body.energy c k + B * r s.1 := by
    rw [insert_energy ha]
    linarith only [hA]
  obtain ⟨_, _, _, _, hHard⟩ := hm s e M τ C _ hs hC hτ hHigh hE hbad
  have hInsert := bandSum_le_insert (c := c) odd (A.momenta a) k (Ioi (m ^ (1 / 4 : ℝ)))
  linarith only [hHard, hInsert, (abs_le.mp hwin).2]

end QG.Scalar.Binding.HardLarge
