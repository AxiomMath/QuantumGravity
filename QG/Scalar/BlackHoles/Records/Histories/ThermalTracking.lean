import QG.Scalar.BlackHoles.Records.Histories.CanonicalThermalLipschitz
import QG.Scalar.BlackHoles.Records.Histories.FiniteDriftRate
import QG.Scalar.BlackHoles.Records.Histories.ThermalQuadrature
import QG.Scalar.BlackHoles.Records.Histories.ThermalRate

/-! Uniform deterministic drift comparison up to the physical stopping date. -/

noncomputable section
open Filter
open scoped Classical Topology

namespace QG.Scalar.Records
open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

theorem thermalContactLipschitzWeight_nonneg {A : ℕ → ℝ} (hA : ∀ j, 0 ≤ A j) (i : ℕ) :
    0 ≤ thermalContactLipschitzWeight t A i := by
  unfold thermalContactLipschitzWeight
  split
  · exact div_nonneg (hA _) (sq_nonneg _)
  · rfl

/-- Each of the actual frequency weights is divided by the number-scale
`R²`. The total over all ports is bounded by the round count times
the fixed mesh sum, including when the last round is incomplete. -/
theorem thermalContactLipschitzWeight_sum_le {A : ℕ → ℝ} (hA : Summable A)
    (hA₀ : ∀ j, 0 ≤ A j) {m : ℕ} (hm : m ≤ t.slots * t.rounds) :
    (∑ i ∈ Finset.range m, thermalContactLipschitzWeight t A i) ≤
      (t.rounds : ℝ) / R ^ 2 * ((d.list.card : ℝ) * ∑' j, A j) := by
  calc
    _ ≤ ∑ i ∈ Finset.range (t.slots * t.rounds), thermalContactLipschitzWeight t A i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hm)
        (fun i _ _ => thermalContactLipschitzWeight_nonneg t hA₀ i)
    _ = (∑ u : t.Port, A (t.freq u - 1)) / R ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range (thermalContactLipschitzWeight t A), Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [thermalContactLipschitzWeight, dite_eq_left u.isLt, Fin.eta]
    _ = (t.rounds : ℝ) / R ^ 2 * (∑ a ∈ d.list, ∑ j ∈ Finset.range (jMax d R), A j) := by
      rw [thermalPorts_sum t (fun _ j => A j)]
      ring
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left (hA.sum_le_tsum _ (fun j _ => hA₀ j)) (Nat.cast_nonneg _)

/-- For a bounded initial fraction and a quadratic number of rounds, the
actual predictable drift has a bounded deterministic defect after subtracting
the thermal trajectory and the weighted discrepancy at earlier slots. -/
theorem thermalContactTracking_uniform
    {x₀ M B : ℝ} (hx₀ : 0 < x₀) (hxθ : x₀ ≤ d.θ) (hM : d.θ ≤ M) (hB : 0 ≤ B) :
    ∃ A : ℕ → ℝ, (∀ j, 0 ≤ A j) ∧ ∃ ε W : ℝ, 0 ≤ ε ∧ 0 ≤ W ∧
      ∀ᶠ R : ℝ in atTop, ∀ {s₀ : ℕ} (t : Schedule F d R s₀),
        massLevel d R s₀ / R ≤ M → (t.rounds : ℝ) ≤ B * R ^ 2 →
        ∀ {m : ℕ}, m ≤ t.slots * t.rounds → thermalPrefixDate t m ≤ t.endDate →
          (∑ i ∈ Finset.range m, thermalContactLipschitzWeight t A i) ≤ W ∧
          ∀ (floor : ℕ) (π : Path t),
            1 < D d R floor → x₀ ≤ massLevel d R floor / R →
            (∀ i < m, floor ≤ prior t π i) →
            |d.δ * s₀ + contactMeanPrefix t (contactLevelIncrement t d.δ) π m -
              thermalPrefixReference t m| ≤
              ε + ∑ i ∈ Finset.range m, thermalContactLipschitzWeight t A i *
                |d.δ * (prior t π i : ℝ) - thermalPrefixReference t i| := by
  have hθ := d.positive.2.2.2.1.1
  have hδ := d.positive.2.1
  have hτ : 0 < τ₀ d := by
    have hv := d.positive.2.2.2.2.1.1
    unfold τ₀
    positivity
  obtain ⟨A, hA, hA₀, hline⟩ := thermalSummand_lipschitz_envelope d F hx₀
  obtain ⟨L, hL⟩ := drift_lipschitzOnWith_of_thermalSummand_envelope d F hx₀ hA hA₀ hline
  obtain ⟨C, hC₀, hC⟩ := scheduleFlow_uniform_bound (d := d) (F := F) hM
  obtain ⟨P, hP, hmag⟩ := drift_series_uniform d F hθ
  have hP₀ (j : ℕ) := (norm_nonneg _).trans (hmag monopole j (le_rfl : d.θ ≤ d.θ))
  let A₁ := (d.list.card : ℝ) * ∑' j, A j
  let P₁ := (d.list.card : ℝ) * ∑' j, P j
  have hA₁ : 0 ≤ A₁ := mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg hA₀)
  have hP₁ : 0 ≤ P₁ := mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg hP₀)
  let Q := C * τ₀ d * A₁ + 1 + ((L : ℝ) * C) * (τ₀ d) ^ 2
  have hQ : 0 ≤ Q := by
    dsimp only [Q]
    positivity
  obtain ⟨K, hK, hfinite⟩ := contactMeanPrefix_thermal_eventually_bounded
    (d := d) (F := F) hx₀ (hθ.le.trans hM) hB
  let J := B * Q + (P₁ + C * τ₀ d)
  refine ⟨A, hA₀, K + J, B * A₁, by dsimp only [J]; positivity, mul_nonneg hB hA₁, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hfinite,
    frozenThermalRound_error_rapid d F hθ 2 zero_lt_one] with R hR hfin htail
  intro s₀ t hsize hround m hm hdate
  have hR₂ := sq_pos_of_pos hR
  have hround' : (t.rounds : ℝ) / R ^ 2 ≤ B := (div_le_iff₀ hR₂).mpr hround
  refine ⟨(thermalContactLipschitzWeight_sum_le t hA hA₀ hm).trans
    (mul_le_mul_of_nonneg_right hround' hA₁), ?_⟩
  intro floor π hd hfloor halive
  refine contactMeanPrefix_compare_thermalReference_on_positiveFloor t hR hxθ
    A hline π hm hdate hfloor halive (hfin t hsize hround floor π m hd hfloor fun u hu => halive _ hu) ?_
  have hvar : ∀ i : Fin t.slots, ∀ x ∈ Set.Icc d.θ M, ∀ y ∈ Set.Icc d.θ M,
      |thermalSlotIncrement t i x - thermalSlotIncrement t i y| ≤ A (t.j i - 1) * |x - y| := by
    intro i x hx y hy
    rw [thermalSlotIncrement_eq, thermalSlotIncrement_eq]
    exact hline _ (t.whole.mapsTo (Set.mem_univ i)).1 _ (hxθ.trans hx.1) (hxθ.trans hy.1)
  have hmag' : ∀ i : Fin t.slots, ∀ x ∈ Set.Icc d.θ M,
      |thermalSlotIncrement t i x| ≤ P (t.j i - 1) := by
    intro i x hx
    rw [thermalSlotIncrement_eq, ← Real.norm_eq_abs, neg_mul, norm_neg, mul_comm d.δ]
    exact hmag _ _ hx.1
  have hfrozen : ∀ r : Fin t.rounds, ∀ x ∈ Set.Icc d.θ M,
      |(∑ i : Fin t.slots, frozenThermalContact t x (thermalRoundPort t r i)) -
        (-(τ₀ d) * drift d F x)| ≤ 1 / R ^ 2 := by
    intro r x hx
    apply (le_div_iff₀ hR₂).mpr
    simpa only [Real.rpow_two, mul_comm] using (htail s₀ t r x hx.1).le
  have hquadrature := thermalPrefixReference_quadrature t hR hm hdate hsize hC
    (hL.mono (fun _ hx => hxθ.trans hx.1)) A P hA hA₀ hP hP₀ hvar hmag' hfrozen
  have hn : (m / t.slots : ℕ) ≤ t.rounds :=
    Nat.div_le_of_le_mul (by simpa only [Nat.mul_comm] using hm)
  refine hquadrature.trans ?_
  change (m / t.slots : ℕ) * _ + (P₁ + C * τ₀ d) ≤ J
  have hlocal :
      C * (τ₀ d / R ^ 2) * A₁ + 1 / R ^ 2 +
        R ^ 2 * ((L : ℝ) * C) * (τ₀ d / R ^ 2) ^ 2 = Q / R ^ 2 := by
    dsimp only [Q]
    field_simp [hR.ne']
  change (↑(m / t.slots) : ℝ) * (C * (τ₀ d / R ^ 2) * A₁ + 1 / R ^ 2 +
    R ^ 2 * ((L : ℝ) * C) * (τ₀ d / R ^ 2) ^ 2) + (P₁ + C * τ₀ d) ≤ J
  rw [hlocal, ← mul_div_assoc, mul_comm (↑(m / t.slots) : ℝ), mul_div_assoc, mul_comm Q]
  exact add_le_add (mul_le_mul_of_nonneg_right
    ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) hR₂.le).trans hround') hQ) le_rfl

end QG.Scalar.Records
