import QG.Scalar.BlackHoles.Records.Histories.ThermalRetainedWindow

/-! Predictable entropy along a trajectory inside the mass tracking window. -/

noncomputable section
open Filter
open scoped Classical Topology

namespace QG.Scalar.Records
open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

theorem massLevel_sub_thermalReference (hR : 0 < R) (m s : ℕ) :
    massLevel d R s / R - t.flow (thermalPrefixDate t m) =
      (d.δ * (s : ℝ) - thermalPrefixReference t m) / R ^ 2 := by
  unfold massLevel gap thermalPrefixReference
  field_simp [hR.ne']

theorem thermalWindowTest_logDimension {m floor : ℕ} {radius a b : ℝ} {π : Path t}
    (hR : 0 < R) (hπ : thermalWindowTest t m floor radius a b π) :
    let mass := R * t.flow (thermalPrefixDate t m)
    |Real.log (D d R (prior t π m) : ℝ) - d.rate * mass ^ 2| ≤
      Real.log 2 + d.rate * (radius / R * (2 * |mass| + radius / R)) := by
  dsimp only
  apply log_dimension_window_of_mass
  rw [show massLevel d R (prior t π m) - R * t.flow (thermalPrefixDate t m) =
      (d.δ * (prior t π m : ℝ) - thermalPrefixReference t m) / R by
    unfold massLevel gap thermalPrefixReference
    field_simp [hR.ne']]
  rw [abs_div, abs_of_pos hR]
  exact div_le_div_of_nonneg_right hπ.2.1 hR.le

/-- The mass comparison and quadrature price a full predictable entropy
prefix, with only the discrepancy of the actual finite contact entropies
from their geometric limits left as a separate additive term. -/
theorem thermalPredictable_compare_uniform {x M B : ℝ}
    (hx : 0 < x) (hM : d.θ ≤ M) (hB : 0 ≤ B) :
    ∃ K Q : ℝ, 0 ≤ K ∧ 0 ≤ Q ∧ ∀ᶠ R : ℝ in atTop,
      ∀ {s₀ : ℕ} (t : Schedule F d R s₀), massLevel d R s₀ / R ≤ M →
        (t.rounds : ℝ) ≤ B * R ^ 2 → ∀ {m : ℕ}, m ≤ t.slots * t.rounds →
        thermalPrefixDate t m ≤ t.endDate → ∀ {radius E : ℝ},
        ∀ π : Path t, ¬ thermalHistoryMassBad t m (thermalMassFloor d x R) radius π →
        |contactMeanPrefix t (contactSurprisalIncrement t) π m -
          thermalEntropyPrefix t (fun u => massLevel d R (prior t π u.val) / R) m| ≤ E →
        |contactMeanPrefix t (contactSurprisalIncrement t) π m - thermalEntropyReference t m| ≤
          E + Q + K * radius := by
  let x₀ := min x d.θ
  have hx₀ : 0 < x₀ := lt_min hx d.positive.2.2.2.1.1
  obtain ⟨A, hA, hA₀, hcomparison⟩ :=
    thermalEntropyPrefix_parent_comparison d F hx₀ (min_le_right _ _) hM
  obtain ⟨Q, hQ, hquadrature⟩ := thermalEntropyPrefix_quadrature_uniform d F hM hB
  let W := (d.list.card : ℝ) * ∑' j, A j
  have hW : 0 ≤ W := mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg hA₀)
  refine ⟨(B + 1) * W, Q, by positivity, hQ, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hquadrature] with R hR₁ hquad
  intro s₀ t hstart hround m hm hdate radius E π hquiet hfinite
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  have hR₂ : 0 < R ^ 2 := sq_pos_of_pos hR
  have hR₂' : 1 ≤ R ^ 2 := by nlinarith only [hR₁, sq_nonneg (R - 1)]
  have hmass (j : ℕ) (hj : j ≤ m) :=
    not_or.mp (fun h => hquiet ⟨⟨j, Nat.lt_succ_of_le hj⟩, h⟩)
  have hradius : 0 ≤ radius := (abs_nonneg _).trans (le_of_not_gt (hmass 0 (Nat.zero_le _)).2)
  have hfloor (u : t.Port) (hu : u.val < m) :
      x₀ ≤ massLevel d R (prior t π u.val) / R := by
    have h := le_of_not_gt (hmass u.val hu.le).1
    exact (min_le_left x d.θ).trans ((thermalMassFloor_bounds d hx.le hR).1.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
        (div_nonneg d.positive.2.1.le hR.le)) hR.le))
  have hdiff (u : t.Port) (hu : u.val < m) :
      |massLevel d R (prior t π u.val) / R - t.flow (thermalPrefixDate t u.val)| ≤ radius / R ^ 2 := by
    rw [massLevel_sub_thermalReference t hR, abs_div, abs_of_pos hR₂]
    exact div_le_div_of_nonneg_right (le_of_not_gt (hmass u.val hu.le).2) hR₂.le
  have hn : (↑(m / t.slots) : ℝ) ≤ B * R ^ 2 := by
    exact (Nat.cast_le.mpr (Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hm))).trans hround
  have hw := thermalEntropyPrefix_weights_le t A hA hA₀ hm
  have hw' : (∑ u : t.Port, if u.val < m then A (t.freq u - 1) else 0) ≤ ((B + 1) * R ^ 2) * W := by
    refine hw.trans (mul_le_mul_of_nonneg_right ?_ hW)
    linarith only [hn, hR₂', show (B + 1) * R ^ 2 = B * R ^ 2 + R ^ 2 by ring]
  have hs := (hcomparison t hR hstart π hdate hfloor hdiff).trans
    (mul_le_mul_of_nonneg_left hw' (div_nonneg hradius hR₂.le))
  rw [show radius / R ^ 2 * (((B + 1) * R ^ 2) * W) = (B + 1) * W * radius by
    field_simp [hR.ne']] at hs
  have hsecond := (abs_sub_le _ _ _).trans (add_le_add hs (hquad t hstart hm hdate hn))
  exact (abs_sub_le _ _ _).trans ((add_le_add hfinite hsecond).trans_eq (by ring))

end QG.Scalar.Records
