import QG.Scalar.BlackHoles.Records.Histories.ThermalQuadrature
import QG.Scalar.BlackHoles.Records.Histories.ThermalRate
import QG.Scalar.BlackHoles.Records.Histories.ThermalProduction

/-! Entropy quadrature on the physical thermal schedule. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Classical NNReal Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- The thermal entropy contribution of the actual mode and frequency at a port. -/
def thermalEntropyContact (x : ℝ) (u : t.Port) : ℝ :=
  boson (nThermal d F x (t.lineAt u) (t.freq u - 1))

/-- Sum the entropy increments before the prefix at the supplied fractional incoming masses. -/
def thermalEntropyPrefix (x : t.Port → ℝ) (m : ℕ) : ℝ :=
  ∑ u : t.Port, if u.val < m then thermalEntropyContact t (x u) u else 0

/-- The deterministic entropy trajectory at a prefix, in unscaled entropy units. -/
def thermalEntropyReference (m : ℕ) : ℝ :=
  R ^ 2 * ∫ z in (120 : ℝ)..thermalPrefixDate t m, production d F (t.flow z)

private def entropySlot (j : ℕ) : Fin t.slots := ⟨j % t.slots, Nat.mod_lt _ t.nonempty⟩

private theorem entropySlot_round {r i : ℕ} (hi : i < t.slots) :
    entropySlot t (i + t.slots * r) = ⟨i, hi⟩ := by
  apply Fin.ext
  exact (Nat.add_mul_mod_self_left i t.slots r).trans (Nat.mod_eq_of_lt hi)

private def entropySlotValue (i : Fin t.slots) (x : ℝ) : ℝ :=
  boson (nThermal d F x (t.line i) (t.j i - 1))

private theorem entropyPeriod_pos (d : Mesh) : 0 < τ₀ d := by
  have hδ := d.positive.2.1
  have hv := d.positive.2.2.2.2.1.1
  unfold τ₀
  positivity

/-- The frozen entropy sum over the actual slot menu misses only the prescribed
high-frequency tail of the normalized production rate. -/
theorem thermalEntropySlots_frozen_error (d : Mesh) (F : Barrier) {M : ℝ} (hM : d.θ ≤ M) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ E : ℝ, 0 ≤ E ∧
      ∀ {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀) {x : ℝ}, x ∈ Icc d.θ M →
        |(∑ i : Fin t.slots, boson (nThermal d F x (t.line i) (t.j i - 1))) -
          τ₀ d * production d F x| ≤ E * q ^ jMax d R := by
  have hθ := d.positive.2.2.2.1.1
  obtain ⟨q, hq, hq₁, B, hB, hpoint, htail⟩ := thermalProduction_geometric_tail d F hθ hM
  have hsumq := (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hq.le hq₁)
  refine ⟨q, hq, hq₁, (d.list.card : ℝ) * (B * q / (1 - q)), by positivity, ?_⟩
  intro R s₀ t x hx
  let g (i : ModeIndex) (j : ℕ) := boson (nThermal d F x i j)
  let n := jMax d R
  have hline (i : ModeIndex) (hi : i ∈ d.list) :
      |(∑ j ∈ Finset.range n, g i j) - (∑' j, g i j)| ≤ B * q ^ (n + 1) / (1 - q) := by
    have hiS := production_summable d F (hθ.trans_le hx.1) i
    have hnorm : Summable (fun j => ‖g i j‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hpoint i hi j hx)
        (hsumq.mul_left B)
    rw [← hiS.sum_add_tsum_nat_add n, sub_add_cancel_left, abs_neg, ← Real.norm_eq_abs]
    have hnormTail : Summable (fun j : ℕ => ‖g i (j + n)‖) := (summable_nat_add_iff n).mpr hnorm
    exact (norm_tsum_le_tsum_norm hnormTail).trans (by
      simpa only [Nat.add_comm n] using htail i hi n hx)
  have hp : τ₀ d * production d F x = ∑ i ∈ d.list, ∑' j, g i j := by
    unfold production
    rw [← mul_div_assoc, mul_comm (τ₀ d), mul_div_cancel_right₀ _ (entropyPeriod_pos d).ne']
  rw [thermalSlots_sum t g, hp, ← Finset.sum_sub_distrib]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hline)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, pow_succ]
  dsimp only [n]
  ring

private theorem entropyRate_continuousOn :
    ContinuousOn (fun z => production d F (t.flow z)) (Icc 120 t.endDate) := by
  apply (production_continuousOn d F).comp
  · exact fun z hz => (t.solution.2.2.2 z hz).2.continuousWithinAt
  · exact fun z hz => d.positive.2.2.2.1.1.trans_le (t.solution.2.2.2 z hz).1

private theorem entropyRate_intervalIntegrable {a b : ℝ}
    (ha : a ∈ Icc 120 t.endDate) (hb : b ∈ Icc 120 t.endDate) (hab : a ≤ b) :
    IntervalIntegrable (fun z => production d F (t.flow z)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact (entropyRate_continuousOn t).mono (Icc_subset_Icc ha.1 hb.2)

/-- The entropy integral from the initial date has the exact interval increment. -/
theorem thermalEntropyReference_sub (hR : 0 < R) {a b : ℕ} (hab : a ≤ b)
    (hb : thermalPrefixDate t b ≤ t.endDate) :
    thermalEntropyReference t b - thermalEntropyReference t a =
      R ^ 2 * ∫ z in thermalPrefixDate t a..thermalPrefixDate t b, production d F (t.flow z) := by
  have hdateA := thermalPrefixDate_mem t hR hab hb
  have hdateB := thermalPrefixDate_mem t hR le_rfl hb
  have hdate₀ : (120 : ℝ) ∈ Icc 120 t.endDate := ⟨le_rfl, t.solution.1.le⟩
  have hdates := thermalPrefixDate_monotone t hR hab
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (entropyRate_intervalIntegrable t hdate₀ hdateA hdateA.1)
    (entropyRate_intervalIntegrable t hdateA hdateB hdates)
  unfold thermalEntropyReference
  rw [← hadd]
  ring

private theorem entropyRate_integral_error {M C : ℝ} {L : ℝ≥0} {a b : ℝ}
    (hM : massLevel d R s₀ / R ≤ M)
    (hC : ∀ x ∈ Icc d.θ M, |drift d F x| ≤ C)
    (hC₀ : 0 ≤ C) (hL : LipschitzOnWith L (production d F) (Icc d.θ M))
    (ha : a ∈ Icc 120 t.endDate) (hb : b ∈ Icc 120 t.endDate) (hab : a ≤ b) :
    |(∫ z in a..b, production d F (t.flow z)) - (b - a) * production d F (t.flow a)| ≤
      ((L : ℝ) * C) * (b - a) ^ 2 := by
  let g (z : ℝ) := production d F (t.flow z)
  have hbound : ∀ z ∈ uIcc a b, ‖g z - g a‖ ≤ (L : ℝ) * C * (b - a) := by
    rw [uIcc_of_le hab]
    intro z hz
    have hzdate : z ∈ Icc 120 t.endDate := ⟨ha.1.trans hz.1, hz.2.trans hb.2⟩
    have hfa := scheduleFlow_mem_massInterval t hM ha
    have hfz := scheduleFlow_mem_massInterval t hM hzdate
    have hdz := hL.dist_le_mul _ hfz _ hfa
    rw [Real.dist_eq, Real.dist_eq] at hdz
    rw [Real.norm_eq_abs]
    apply hdz.trans
    rw [mul_assoc]
    have hflow := scheduleFlow_abs_sub_le t hM hC ha hzdate
    rw [abs_of_nonneg (sub_nonneg.mpr hz.1)] at hflow
    exact mul_le_mul_of_nonneg_left
      (hflow.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hz.2 _) hC₀)) L.coe_nonneg
  have herror := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun z hz => hbound z (uIoc_subset_uIcc hz))
  have hgi : IntervalIntegrable g volume a b := entropyRate_intervalIntegrable t ha hb hab
  rw [intervalIntegral.integral_sub hgi intervalIntegrable_const,
    intervalIntegral.integral_const, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at herror
  simpa only [g, smul_eq_mul, pow_two, ← mul_assoc] using herror

private theorem thermalEntropyPrefix_quadrature_of_bounds (hR : 0 < R) {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) (hdate : thermalPrefixDate t m ≤ t.endDate)
    {M C D err : ℝ} {L : ℝ≥0} (hM : massLevel d R s₀ / R ≤ M)
    (hC : ∀ x ∈ Icc d.θ M, |drift d F x| ≤ C)
    (hD : ∀ x ∈ Icc d.θ M, |production d F x| ≤ D)
    (hL : LipschitzOnWith L (production d F) (Icc d.θ M))
    (A B : ℕ → ℝ) (hA : Summable A) (hA₀ : ∀ j, 0 ≤ A j)
    (hB : Summable B) (hB₀ : ∀ j, 0 ≤ B j)
    (hvar : ∀ i ∈ d.list, ∀ (j : ℕ) {x y : ℝ}, x ∈ Icc d.θ M → y ∈ Icc d.θ M →
        |boson (nThermal d F x i j) - boson (nThermal d F y i j)| ≤ A j * |x - y|)
    (hmag : ∀ (i : ModeIndex) (j : ℕ) {x : ℝ}, d.θ ≤ x → ‖boson (nThermal d F x i j)‖ ≤ B j)
    (hfrozen : ∀ x ∈ Icc d.θ M,
        |(∑ i : Fin t.slots, entropySlotValue t i x) - τ₀ d * production d F x| ≤ err) :
    let step := τ₀ d / R ^ 2
    |thermalEntropyPrefix t (fun u => t.flow (thermalPrefixDate t u.val)) m -
        thermalEntropyReference t m| ≤
      (m / t.slots : ℕ) * (C * step * ((d.list.card : ℝ) * ∑' j, A j) + err +
        R ^ 2 * ((L : ℝ) * C) * step ^ 2) +
      ((d.list.card : ℝ) * ∑' j, B j + D * τ₀ d) := by
  let step := τ₀ d / R ^ 2
  let time := thermalPrefixDate t
  let flow := fun j => t.flow (time j)
  let ref := thermalEntropyReference t
  let f (j : ℕ) := entropySlotValue t (entropySlot t j) (flow j)
  have hstep : 0 < step := div_pos (entropyPeriod_pos d) (sq_pos_of_pos hR)
  have hslots : 0 < (t.slots : ℝ) := Nat.cast_pos.mpr t.nonempty
  have htime (j : ℕ) (hj : j ≤ m) : time j ∈ Icc 120 t.endDate :=
    thermalPrefixDate_mem t hR hj hdate
  have hflow (j : ℕ) (hj : j ≤ m) : flow j ∈ Icc d.θ M :=
    scheduleFlow_mem_massInterval t hM (htime j hj)
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC _ (hflow 0 (Nat.zero_le m)))
  have hspan {r i : ℕ} (hi : i ≤ t.slots) :
      |time (i + t.slots * r) - time (t.slots * r)| ≤ step := by
    rw [show time (i + t.slots * r) = time (t.slots * r) + (i : ℝ) / t.slots * step
      from thermalPrefixDate_round t r i, add_sub_cancel_left,
      abs_of_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hslots.le) hstep.le)]
    exact mul_le_of_le_one_left hstep.le ((div_le_one hslots).mpr (Nat.cast_le.mpr hi))
  have hdecomp := Nat.mod_add_div m t.slots
  have hcomplete : t.slots * (m / t.slots) ≤ m := by omega
  have hb (r : ℕ) (hr : r < m / t.slots) : t.slots * (r+1) ≤ m :=
    (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hr)).trans hcomplete
  have hzero : ref 0 = 0 := by
    simp [ref, thermalEntropyReference, thermalPrefixDate]
  have hf_eq (u : t.Port) : f u.val = thermalEntropyContact t (flow u.val) u := rfl
  change |(∑ u : t.Port, if u.val < m then thermalEntropyContact t (flow u.val) u else 0) -
    ref m| ≤ _
  simp_rw [← hf_eq]
  have hinitial : (∑ u : t.Port, if u.val < m then f u.val else 0) =
      ref 0 + (∑ u : t.Port, if u.val < m then f u.val else 0) := by rw [hzero, zero_add]
  rw [hinitial]
  let motion := C * step * ((d.list.card : ℝ) * ∑' j, A j)
  let localError := motion + err + R ^ 2 * ((L : ℝ) * C) * step ^ 2
  have hp := thermalPrefix_quadrature t f ref hm (fun _ => localError)
    ((d.list.card : ℝ) * ∑' j, B j + D * τ₀ d)
  refine (hp ?_ ?_).trans_eq ?_
  · intro r hr
    have hr₀ : t.slots * r ≤ m := (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (hb r hr)
    let a := t.slots * r
    let b := t.slots * (r + 1)
    let frozen := ∑ i : Fin t.slots, entropySlotValue t i (flow a)
    let actual := ∑ i : Fin t.slots, f (i.val + a)
    let rate := τ₀ d * production d F (flow a)
    have hmotion : |actual - frozen| ≤ motion := by
      dsimp only [actual, frozen]
      rw [← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ i : Fin t.slots, |f (i.val + a) - entropySlotValue t i (flow a)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin t.slots, (C * step) * A (t.j i - 1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hi : i.val + a ≤ m := by
            dsimp only [a]
            exact (Nat.add_le_add_right i.isLt.le _).trans (by
              simpa only [Nat.mul_succ, Nat.add_comm] using hb r hr)
          rw [show f (i.val + a) = entropySlotValue t i (flow (i.val + a)) by
            simp only [f, a, entropySlot_round t i.isLt]]
          have hv := hvar (t.line i) (t.whole.mapsTo (Set.mem_univ i)).1
            (t.j i - 1) (hflow _ hi) (hflow _ hr₀)
          have hf := scheduleFlow_abs_sub_le t hM hC (htime _ hr₀) (htime _ hi)
          calc
            _ ≤ A (t.j i - 1) * |flow (i.val + a) - flow a| := hv
            _ ≤ (C * step) * A (t.j i - 1) := by
              rw [mul_comm (C * step)]
              exact mul_le_mul_of_nonneg_left
                (hf.trans (mul_le_mul_of_nonneg_left (hspan i.isLt.le) hC₀)) (hA₀ _)
        _ ≤ motion := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (thermalSlots_sum_le t A hA hA₀) (mul_nonneg hC₀ hstep.le)
    have hfroz : |frozen - rate| ≤ err := hfrozen _ (hflow _ hr₀)
    have hdelta : time b - time a = step := thermalPrefixDate_step t r
    have hab : a ≤ b := Nat.mul_le_mul_left _ (Nat.le_succ _)
    have hderiv := entropyRate_integral_error t hM hC hC₀ hL (htime a hr₀)
      (htime b (hb r hr)) (thermalPrefixDate_monotone t hR hab)
    have hdiff := thermalEntropyReference_sub t hR hab (htime b (hb r hr)).2
    change ref b - ref a = R ^ 2 * ∫ z in time a..time b, production d F (t.flow z) at hdiff
    change |(∫ z in time a..time b, production d F (t.flow z)) -
      (time b - time a) * production d F (flow a)| ≤ _ at hderiv
    rw [show time b - time a = step from hdelta] at hderiv
    have hEuler : |rate - (ref b - ref a)| ≤ R ^ 2 * ((L : ℝ) * C) * step ^ 2 := by
      rw [abs_sub_comm, hdiff, show rate = R ^ 2 * (step * production d F (flow a)) by
        dsimp only [rate, step]
        field_simp [hR.ne'], ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_left hderiv (sq_nonneg R)).trans_eq (by ring)
    change |actual - (ref b - ref a)| ≤ localError
    rw [show actual - (ref b - ref a) = (actual - frozen) + (frozen - rate) +
      (rate - (ref b - ref a)) by ring]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hmotion hfroz)) hEuler)
  · let r := m / t.slots
    let a := t.slots * r
    have htail : |(∑ i ∈ Finset.range (m % t.slots), f (i + a))| ≤ (d.list.card : ℝ) * ∑' j, B j := by
      let g (k : ℕ) := if hk : k < t.slots then B (t.j ⟨k, hk⟩ - 1) else 0
      calc
        _ ≤ ∑ i ∈ Finset.range (m % t.slots), |f (i + a)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range (m % t.slots), g i := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' := Finset.mem_range.mp hi
          have hs := hi'.trans (Nat.mod_lt m t.nonempty)
          have hia : i + a ≤ m := by dsimp only [a, r]; omega
          simpa only [g, dite_eq_left hs, f, a, entropySlot_round t hs, entropySlotValue,
            Real.norm_eq_abs] using hmag (t.line ⟨i, hs⟩) (t.j ⟨i, hs⟩ - 1) (hflow _ hia).1
        _ ≤ ∑ i : Fin t.slots, B (t.j i - 1) := by
          calc
            _ ≤ ∑ k ∈ Finset.range t.slots, g k :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_subset_range.mpr (Nat.mod_lt m t.nonempty).le)
                (fun k hk _ => by
                  unfold g
                  rw [dite_eq_left (Finset.mem_range.mp hk)]
                  exact hB₀ _)
            _ = ∑ k : Fin t.slots, B (t.j k - 1) := by
              rw [← Fin.sum_univ_eq_sum_range g]
              exact Finset.sum_congr rfl fun k _ => by simp only [g, Fin.isLt, dite_true, Fin.eta]
        _ ≤ _ := thermalSlots_sum_le t B hB hB₀
    have href : |ref m - ref a| ≤ D * τ₀ d := by
      have hdate' : |time m - time a| ≤ step := by
        conv_lhs => rw [← hdecomp]
        exact hspan (Nat.mod_lt m t.nonempty).le
      have ham := thermalPrefixDate_monotone t hR hcomplete
      have hbound : ∀ z ∈ uIoc (time a) (time m), ‖production d F (t.flow z)‖ ≤ D := by
        rw [uIoc_of_le ham]
        intro z hz
        rw [Real.norm_eq_abs]
        exact hD _ (scheduleFlow_mem_massInterval t hM
          ⟨(htime a hcomplete).1.trans hz.1.le, hz.2.trans hdate⟩)
      have hI := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      have hD₀ := (abs_nonneg _).trans (hD _ (hflow a hcomplete))
      rw [show ref m - ref a = R ^ 2 * ∫ z in time a..time m, production d F (t.flow z)
        from thermalEntropyReference_sub t hR hcomplete hdate,
        abs_mul, abs_of_nonneg (sq_nonneg _), ← Real.norm_eq_abs]
      exact ((mul_le_mul_of_nonneg_left
        (hI.trans (mul_le_mul_of_nonneg_left hdate' hD₀)) (sq_nonneg R))).trans_eq
        (by dsimp only [step]; field_simp [hR.ne'])
    exact (abs_sub _ _).trans (add_le_add htail href)
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, localError, motion, step]

/-- At fixed mesh and compact positive mass range, the entropy prefix
quadrature error in unscaled entropy units is bounded uniformly in the
scale, schedule, and partial round. The round budget concerns completed
rounds in the prefix itself. -/
theorem thermalEntropyPrefix_quadrature_uniform (d : Mesh) (F : Barrier) {M T : ℝ}
    (hM : d.θ ≤ M) (hT : 0 ≤ T) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ᶠ R : ℝ in atTop,
      ∀ {s₀ : ℕ} (t : Schedule F d R s₀), massLevel d R s₀ / R ≤ M →
        ∀ {m : ℕ}, m ≤ t.slots * t.rounds → thermalPrefixDate t m ≤ t.endDate →
          ((m / t.slots : ℕ) : ℝ) ≤ T * R ^ 2 →
            |thermalEntropyPrefix t (fun u => t.flow (thermalPrefixDate t u.val)) m -
              thermalEntropyReference t m| ≤ Q := by
  have hθ := d.positive.2.2.2.1.1
  have hτ := entropyPeriod_pos d
  obtain ⟨C, hC₀, hC⟩ := scheduleFlow_uniform_bound (d := d) (F := F) hM
  obtain ⟨L, hL⟩ := production_lipschitzOnWith d F hθ hM
  obtain ⟨A, hA, hA₀, hvar⟩ := thermalProduction_lipschitz_envelope d F hθ hM
  obtain ⟨B, hB, hmag⟩ := production_series_uniform d F hθ
  have hB₀ (j : ℕ) : 0 ≤ B j := (norm_nonneg _).trans (hmag monopole j le_rfl)
  have hcont := (production_continuousOn d F).mono
    (show Icc d.θ M ⊆ Ioi (0 : ℝ) from fun _ hx => hθ.trans_le hx.1)
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc d.θ M).Nonempty from ⟨d.θ, le_rfl, hM⟩) hcont
  let D := production d F x
  have hD₀ : 0 < D := production_pos d F (hθ.trans_le hx.1)
  have hD (z : ℝ) (hz : z ∈ Icc d.θ M) : |production d F z| ≤ D := by
    rw [abs_of_pos (production_pos d F (hθ.trans_le hz.1))]
    exact hmax hz
  obtain ⟨q, hq, hq₁, E, hE, htail⟩ := thermalEntropySlots_frozen_error d F hM
  let SA := (d.list.card : ℝ) * ∑' j, A j
  let SB := (d.list.card : ℝ) * ∑' j, B j
  have hSA : 0 ≤ SA := mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg hA₀)
  have hSB : 0 ≤ SB := mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg hB₀)
  let Q := T * (C * τ₀ d * SA + (L : ℝ) * C * (τ₀ d) ^ 2 + 1) + (SB + D * τ₀ d)
  refine ⟨Q, by dsimp only [Q]; positivity, ?_⟩
  have hlim := (jMax_geometric_rapid d hq hq₁ 2).const_mul E
  rw [mul_zero] at hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with R hR hrapid s₀ t hstart m hm hdate hn
  let step := τ₀ d / R ^ 2
  let err := E * q ^ jMax d R
  have herr : 0 ≤ err := mul_nonneg hE (pow_nonneg hq.le _)
  have hrapid' : R ^ 2 * err ≤ 1 := by
    have hp : R ^ (2 : ℝ) = R ^ (2 : ℕ) := Real.rpow_natCast R 2
    calc
      _ = E * (R ^ (2 : ℝ) * q ^ jMax d R) := by rw [hp]; dsimp only [err]; ring
      _ ≤ 1 := hrapid.le
  have hquad := thermalEntropyPrefix_quadrature_of_bounds t hR hm hdate hstart hC hD hL
    A B hA hA₀ hB hB₀ hvar hmag (fun y hy => htail t hy)
  change |thermalEntropyPrefix t (fun u => t.flow (thermalPrefixDate t u.val)) m -
    thermalEntropyReference t m| ≤
      ((m / t.slots : ℕ) : ℝ) * (C * step * SA + err + R ^ 2 * ((L : ℝ) * C) * step ^ 2) +
        (SB + D * τ₀ d) at hquad
  refine hquad.trans (add_le_add_left ?_ _)
  calc
    _ ≤ (T * R ^ 2) * (C * step * SA + err + R ^ 2 * ((L : ℝ) * C) * step ^ 2) :=
      mul_le_mul_of_nonneg_right hn (by dsimp only [step]; positivity)
    _ = T * (C * τ₀ d * SA + (L : ℝ) * C * (τ₀ d) ^ 2 + R ^ 2 * err) := by
      dsimp only [step]
      field_simp [hR.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right hrapid' _) hT

/-- Substitution of the actual incoming levels costs at most the supremum
fractional-mass discrepancy times the scheduled sum of frequency weights. -/
theorem thermalEntropyPrefix_parent_comparison (d : Mesh) (F : Barrier) {x₀ M : ℝ}
    (hx₀ : 0 < x₀) (hθ : x₀ ≤ d.θ) (hM : d.θ ≤ M) :
    ∃ A : ℕ → ℝ, Summable A ∧ (∀ j, 0 ≤ A j) ∧
      ∀ {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀), 0 < R →
        massLevel d R s₀ / R ≤ M → ∀ (π : Path t) {m : ℕ},
        thermalPrefixDate t m ≤ t.endDate → ∀ {η : ℝ},
        (∀ u : t.Port, u.val < m → x₀ ≤ massLevel d R (prior t π u.val) / R) →
        (∀ u : t.Port, u.val < m →
          |massLevel d R (prior t π u.val) / R - t.flow (thermalPrefixDate t u.val)| ≤ η) →
        |thermalEntropyPrefix t (fun u => massLevel d R (prior t π u.val) / R) m -
          thermalEntropyPrefix t (fun u => t.flow (thermalPrefixDate t u.val)) m| ≤
          η * ∑ u : t.Port, if u.val < m then A (t.freq u - 1) else 0 := by
  obtain ⟨A, hA, hA₀, hbound⟩ := thermalProduction_lipschitz_envelope d F hx₀ (hθ.trans hM)
  refine ⟨A, hA, hA₀, ?_⟩
  intro R s₀ t hR hstart π m hdate η hfloor hdiff
  let f (u : t.Port) := thermalEntropyContact t (massLevel d R (prior t π u.val) / R) u
  let g (u : t.Port) := thermalEntropyContact t (t.flow (thermalPrefixDate t u.val)) u
  change |(∑ u : t.Port, if u.val < m then f u else 0) -
    (∑ u : t.Port, if u.val < m then g u else 0)| ≤ _
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  split_ifs with hu
  · have hparent : massLevel d R (prior t π u.val) / R ∈ Icc x₀ M := by
      have hlevel : prior t π u.val ≤ s₀ := Nat.sub_le _ _
      have hgap : 0 ≤ gap d R := div_nonneg d.positive.2.1.le hR.le
      refine ⟨hfloor u hu, ?_⟩
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlevel) hgap) hR.le).trans hstart
    have href := scheduleFlow_mem_massInterval t hstart
      (thermalPrefixDate_mem t hR hu.le hdate)
    have hslot := hbound (t.lineAt u) (t.whole.mapsTo (Set.mem_univ (t.index u))).1
      (t.freq u - 1) hparent ⟨hθ.trans href.1, href.2⟩
    exact hslot.trans (by rw [mul_comm η]; exact mul_le_mul_of_nonneg_left (hdiff u hu) (hA₀ _))
  · simp

/-- A prefix uses at most its completed rounds and one more copy of the
summable frequency weights, with the actual angular multiplicity. -/
theorem thermalEntropyPrefix_weights_le (A : ℕ → ℝ) (hA : Summable A)
    (hA₀ : ∀ j, 0 ≤ A j) {m : ℕ} (hm : m ≤ t.slots * t.rounds) :
    (∑ u : t.Port, if u.val < m then A (t.freq u - 1) else 0) ≤
      (((m / t.slots : ℕ) : ℝ) + 1) * ((d.list.card : ℝ) * ∑' j, A j) := by
  let g (j : ℕ) := A (t.j (entropySlot t j) - 1)
  let W := ∑ i : Fin t.slots, A (t.j i - 1)
  change (∑ u : t.Port, if u.val < m then g u.val else 0) ≤ _
  rw [thermalPrefix_sum_rounds t g m hm]
  have hround (r : ℕ) : (∑ i : Fin t.slots, g (i.val + t.slots * r)) = W := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g, entropySlot_round t i.isLt, Fin.eta]
  have htail : (∑ i ∈ Finset.range (m % t.slots), g (i + t.slots * (m / t.slots))) ≤ W := by
    let h (j : ℕ) := if hj : j < t.slots then A (t.j ⟨j, hj⟩ - 1) else 0
    calc
      _ = ∑ i ∈ Finset.range (m % t.slots), h i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hs := (Finset.mem_range.mp hi).trans (Nat.mod_lt m t.nonempty)
        simp only [g, h, entropySlot_round t hs, dite_eq_left hs]
      _ ≤ ∑ i ∈ Finset.range t.slots, h i :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr (Nat.mod_lt m t.nonempty).le)
          (fun i hi _ => by simpa only [h, dite_eq_left (Finset.mem_range.mp hi)] using hA₀ (t.j ⟨i, Finset.mem_range.mp hi⟩ - 1))
      _ = W := by
        rw [← Fin.sum_univ_eq_sum_range h]
        exact Finset.sum_congr rfl fun i _ => by simp only [h, Fin.isLt, dite_true, Fin.eta]
  simp only [hround, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc
    _ ≤ ((m / t.slots : ℕ) : ℝ) * W + W := add_le_add_right htail _
    _ = (((m / t.slots : ℕ) : ℝ) + 1) * W := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (thermalSlots_sum_le t A hA hA₀) (by positivity)


end QG.Scalar.Records
