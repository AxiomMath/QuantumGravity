import QG.Scalar.BlackHoles.Records.Histories.ThermalRound
import QG.Scalar.BlackHoles.Records.Histories.FloorDrift
import QG.Scalar.BlackHoles.Records.Histories.FlowIntervals
import QG.Scalar.BlackHoles.Records.Histories.FloorConcentration

/-! Prefix quadrature on the actual slot calendar. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- The round coordinate used for the thermal trajectory, including partial rounds. -/
def thermalPrefixDate (m : ℕ) : ℝ :=
  120 + (m : ℝ) / t.slots * (τ₀ d / R ^ 2)

/-- A sum over actual ports splits as a sum over completed rounds and the
initial segment of the next round. At the last prefix the latter is empty. -/
theorem thermalPrefix_sum_rounds (f : ℕ → ℝ) (m : ℕ) (hm : m ≤ t.slots * t.rounds) :
    (∑ u : t.Port, if u.val < m then f u.val else 0) =
      (∑ r ∈ Finset.range (m / t.slots), ∑ i : Fin t.slots, f (i.val + t.slots * r)) +
      ∑ i ∈ Finset.range (m % t.slots), f (i + t.slots * (m / t.slots)) := by
  have hprefix :
      (∑ u : t.Port, if u.val < m then f u.val else 0) = ∑ j ∈ Finset.range m, f j := by
    change (∑ u : Fin (t.slots * t.rounds), (fun j : ℕ => if j < m then f j else 0) u.val) = _
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if j < m then f j else 0), ← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun hi => ⟨hi.trans_le hm, hi⟩⟩
  have hround (r : ℕ) :
      (∑ j ∈ Finset.range (t.slots * r), f j) =
        ∑ k ∈ Finset.range r, ∑ i : Fin t.slots, f (i.val + t.slots * k) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ,
        Fin.sum_univ_eq_sum_range (fun j : ℕ => f (j + t.slots * r))]
      simp only [Nat.add_comm]
  conv_lhs => rw [hprefix, ← Nat.mod_add_div m t.slots, Nat.add_comm (m % t.slots),
    Finset.sum_range_add, hround]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => congrArg f (Nat.add_comm _ _)

/-- The date of a completed round is separated from the next by the actual
thermal step. The slot before each completion is inside that same round. -/
theorem thermalPrefixDate_round (r i : ℕ) :
    thermalPrefixDate t (i + t.slots * r) =
      thermalPrefixDate t (t.slots * r) + (i : ℝ) / t.slots * (τ₀ d / R ^ 2) := by
  simp only [thermalPrefixDate, Nat.cast_add, add_div, add_mul]
  ring

theorem thermalPrefixDate_step (r : ℕ) :
    thermalPrefixDate t (t.slots * (r+1)) - thermalPrefixDate t (t.slots * r) =
      τ₀ d / R ^ 2 := by
  have hslots : (t.slots : ℝ) ≠ 0 := (Nat.cast_pos.mpr t.nonempty).ne'
  rw [Nat.mul_succ, Nat.add_comm, thermalPrefixDate_round, div_self hslots, one_mul, add_sub_cancel_left]

/-- The accumulated local one-round defects telescope. At a partial
round one pays just the partial defect. -/
theorem thermalPrefix_quadrature
    (f ref : ℕ → ℝ) {m : ℕ} (hm : m ≤ t.slots * t.rounds)
    (roundError : ℕ → ℝ) (tailError : ℝ)
    (hround : ∀ r < m / t.slots,
      |(∑ i : Fin t.slots, f (i.val + t.slots * r)) -
        (ref (t.slots * (r+1)) - ref (t.slots * r))| ≤ roundError r)
    (htail : |(∑ i ∈ Finset.range (m % t.slots), f (i + t.slots * (m / t.slots))) -
      (ref m - ref (t.slots * (m / t.slots)))| ≤ tailError) :
    |ref 0 + (∑ u : t.Port, if u.val < m then f u.val else 0) - ref m| ≤
      (∑ r ∈ Finset.range (m / t.slots), roundError r) + tailError := by
  let n := m / t.slots
  let g (r : ℕ) := ∑ i : Fin t.slots, f (i.val + t.slots * r)
  let h (r : ℕ) := ref (t.slots * (r+1)) - ref (t.slots * r)
  let z := ∑ i ∈ Finset.range (m % t.slots), f (i + t.slots * n)
  have htel (k : ℕ) : (∑ r ∈ Finset.range k, h r) = ref (t.slots * k) - ref 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; dsimp only [h]; ring
  rw [thermalPrefix_sum_rounds t f m hm]
  change |ref 0 + ((∑ r ∈ Finset.range n, g r) + z) - ref m| ≤ _
  have heq : ref 0 + ((∑ r ∈ Finset.range n, g r) + z) - ref m =
      (∑ r ∈ Finset.range n, (g r - h r)) + (z - (ref m - ref (t.slots * n))) := by
    rw [Finset.sum_sub_distrib, htel]
    ring
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => hround r (Finset.mem_range.mp hr)))
    htail)

/-- The reference mass in the same level units used by the stopped path. -/
def thermalPrefixReference (m : ℕ) : ℝ := R ^ 2 * t.flow (thermalPrefixDate t m)

theorem thermalPrefixReference_zero (hR : 0 < R) :
    thermalPrefixReference t 0 = d.δ * s₀ := by
  simp only [thermalPrefixReference, thermalPrefixDate, Nat.cast_zero, zero_div, zero_mul, add_zero,
    t.solution.2.1, massLevel, gap]
  field_simp [hR.ne']

private theorem thermalStep_pos (hR : 0 < R) : 0 < τ₀ d / R ^ 2 := by
  have hδ := d.positive.2.1
  have hv := d.positive.2.2.2.2.1.1
  unfold τ₀
  positivity

theorem thermalPrefixDate_monotone (hR : 0 < R) : Monotone (thermalPrefixDate t) := by
  intro i j hij
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg t.slots))
    (thermalStep_pos (d := d) hR).le) 120

theorem thermalPrefixDate_mem (hR : 0 < R) {j m : ℕ} (hj : j ≤ m)
    (hm : thermalPrefixDate t m ≤ t.endDate) :
    thermalPrefixDate t j ∈ Set.Icc 120 t.endDate := by
  refine ⟨?_, (thermalPrefixDate_monotone t hR hj).trans hm⟩
  exact le_add_of_nonneg_right (mul_nonneg
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (thermalStep_pos (d := d) hR).le)

private def prefixSlot (j : ℕ) : Fin t.slots := ⟨j % t.slots, Nat.mod_lt _ t.nonempty⟩

private theorem prefixSlot_round {r i : ℕ} (hi : i < t.slots) :
    prefixSlot t (i + t.slots * r) = ⟨i, hi⟩ := by
  apply Fin.ext
  exact (Nat.add_mul_mod_self_left i t.slots r).trans (Nat.mod_eq_of_lt hi)

def thermalSlotIncrement (i : Fin t.slots) (x : ℝ) : ℝ :=
  -(d.δ * (t.j i : ℝ)) * nThermal d F x (t.line i) (t.j i-1)

/-- The deterministic prefix quadrature of the thermal flow. The error is
the sum of the frequency tail, the variation within completed rounds, the
Euler remainder, and the mass of at most one unfinished round. -/
theorem thermalPrefixReference_quadrature (hR : 0 < R) {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) (hdate : thermalPrefixDate t m ≤ t.endDate)
    {M C err : ℝ} {L : NNReal} (hM : massLevel d R s₀ / R ≤ M)
    (hC : ∀ x ∈ Set.Icc d.θ M, |drift d F x| ≤ C)
    (hL : LipschitzOnWith L (drift d F) (Set.Icc d.θ M))
    (A B : ℕ → ℝ) (hA : Summable A) (hA₀ : ∀ j, 0 ≤ A j)
    (hB : Summable B) (hB₀ : ∀ j, 0 ≤ B j)
    (hvar : ∀ i : Fin t.slots, ∀ x ∈ Set.Icc d.θ M, ∀ y ∈ Set.Icc d.θ M,
        |thermalSlotIncrement t i x - thermalSlotIncrement t i y| ≤ A (t.j i - 1) * |x-y|)
    (hmag : ∀ i : Fin t.slots, ∀ x ∈ Set.Icc d.θ M,
        |thermalSlotIncrement t i x| ≤ B (t.j i - 1))
    (hfrozen : ∀ r : Fin t.rounds, ∀ x ∈ Set.Icc d.θ M,
        |(∑ i : Fin t.slots, frozenThermalContact t x (thermalRoundPort t r i)) -
          (-(τ₀ d) * drift d F x)| ≤ err) :
    let step := τ₀ d / R ^ 2
    |d.δ * s₀ + (∑ u : t.Port, if u.val < m then
        thermalReferenceContactIncrement t u (thermalPrefixReference t u.val) else 0) -
      thermalPrefixReference t m| ≤
      (m / t.slots : ℕ) * (C * step * ((d.list.card : ℝ) * ∑' j, A j) + err +
        R ^ 2 * ((L : ℝ) * C) * step ^ 2) +
      ((d.list.card : ℝ) * ∑' j, B j + C * τ₀ d) := by
  let step := τ₀ d / R ^ 2
  let time := thermalPrefixDate t
  let flow := fun j => t.flow (time j)
  let ref := thermalPrefixReference t
  let f (j : ℕ) := thermalSlotIncrement t (prefixSlot t j) (flow j)
  have hstep : 0 < step := thermalStep_pos hR
  have hslots : 0 < (t.slots : ℝ) := Nat.cast_pos.mpr t.nonempty
  have htime (j : ℕ) (hj : j ≤ m) : time j ∈ Set.Icc 120 t.endDate := by
    refine ⟨?_, (thermalPrefixDate_monotone t hR hj).trans hdate⟩
    exact le_add_of_nonneg_right (mul_nonneg
      (div_nonneg (Nat.cast_nonneg _) hslots.le) hstep.le)
  have hflow (j : ℕ) (hj : j ≤ m) : flow j ∈ Set.Icc d.θ M :=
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
  have hf_eq (u : t.Port) : f u.val = thermalReferenceContactIncrement t u (ref u.val) := by
    change thermalSlotIncrement t (t.index u) (flow u.val) =
      -(d.δ * (t.freq u : ℝ)) * nThermal d F (R ^ 2 * flow u.val / R ^ 2)
        (t.lineAt u) (t.freq u - 1)
    rw [mul_comm (R ^ 2), mul_div_cancel_right₀ _ (pow_ne_zero 2 hR.ne')]
    rfl
  change |d.δ * s₀ + (∑ u : t.Port, if u.val < m then
    thermalReferenceContactIncrement t u (ref u.val) else 0) - ref m| ≤ _
  simp_rw [← hf_eq]
  rw [← thermalPrefixReference_zero t hR]
  change |ref 0 + (∑ u : t.Port, if u.val < m then f u.val else 0) - ref m| ≤ _
  let motion := C * step * ((d.list.card : ℝ) * ∑' j, A j)
  let localError := motion + err + R ^ 2 * ((L : ℝ) * C) * step ^ 2
  have hp := thermalPrefix_quadrature t f ref hm (fun _ => localError)
    ((d.list.card : ℝ) * ∑' j, B j + C * τ₀ d)
  refine (hp ?_ ?_).trans_eq ?_
  · intro r hr
    have hr₀ : t.slots * r ≤ m := (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (hb r hr)
    have hrs : r < t.rounds := hr.trans_le
      ((Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hm)) : m / t.slots ≤ t.rounds)
    let a := t.slots * r
    let b := t.slots * (r+1)
    let frozen := ∑ i : Fin t.slots, thermalSlotIncrement t i (flow a)
    let actual := ∑ i : Fin t.slots, f (i.val + a)
    let rate := -(τ₀ d) * drift d F (flow a)
    have hmotion : |actual - frozen| ≤ motion := by
      dsimp only [actual, frozen]
      rw [← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ i : Fin t.slots, |f (i.val + a) - thermalSlotIncrement t i (flow a)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin t.slots, (C * step) * A (t.j i - 1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hi : i.val + a ≤ m := by
            dsimp only [a]
            exact (Nat.add_le_add_right i.isLt.le _).trans (by
              simpa only [Nat.mul_succ, Nat.add_comm] using hb r hr)
          rw [show f (i.val + a) = thermalSlotIncrement t i (flow (i.val + a)) by
            simp only [f, a, prefixSlot_round t i.isLt]]
          have hv := (hvar i _ (hflow _ hi) _ (hflow _ hr₀))
          have hf := scheduleFlow_abs_sub_le t hM hC (htime _ hr₀) (htime _ hi)
          calc
            _ ≤ A (t.j i - 1) * |flow (i.val + a) - flow a| := hv
            _ ≤ (C * step) * A (t.j i - 1) := by
              rw [mul_comm (C * step)]
              exact mul_le_mul_of_nonneg_left
                (hf.trans (mul_le_mul_of_nonneg_left (hspan i.isLt.le) hC₀)) (hA₀ _)
        _ ≤ motion := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (thermalSlots_sum_le t A hA hA₀) (by positivity)
    have hfroz : |frozen - rate| ≤ err := by
      simpa only [frozen, rate, frozenThermalContact, Schedule.freq, Schedule.lineAt,
        thermalRoundPort_index, thermalSlotIncrement] using hfrozen ⟨r, hrs⟩ _ (hflow _ hr₀)
    have hdelta : time b - time a = step := thermalPrefixDate_step t r
    have heuler := scheduleFlow_euler_remainder_le t hM hC hL (htime a hr₀) (htime b (hb r hr))
      (sub_nonneg.mp (hdelta.symm ▸ hstep.le))
    rw [hdelta] at heuler
    have hEuler : |rate - (ref b - ref a)| ≤ R ^ 2 * ((L : ℝ) * C) * step ^ 2 := by
      rw [abs_sub_comm, show ref b - ref a - rate =
        R ^ 2 * (t.flow (time b) - t.flow (time a) + step * drift d F (flow a)) by
          dsimp only [ref, thermalPrefixReference, flow, time, step, rate]
          field_simp [hR.ne']
          ring, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_left heuler (sq_nonneg R)).trans_eq (by ring)
    change |actual - (ref b - ref a)| ≤ localError
    have hid : actual - (ref b - ref a) = (actual-frozen) + (frozen-rate) + (rate-(ref b-ref a)) := by ring
    rw [hid]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hmotion hfroz)) hEuler)
  · let r := m / t.slots
    let a := t.slots * r
    have htail : |(∑ i ∈ Finset.range (m % t.slots), f (i+a))| ≤ (d.list.card : ℝ) * ∑' j, B j := by
      calc
        _ ≤ ∑ i ∈ Finset.range (m % t.slots), |f (i+a)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range (m % t.slots),
            (fun k => if hk : k < t.slots then B (t.j ⟨k, hk⟩ - 1) else 0) i := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' := Finset.mem_range.mp hi
          have hs := hi'.trans (Nat.mod_lt m t.nonempty)
          have hia : i+a ≤ m := by dsimp only [a, r]; omega
          simpa only [dite_eq_left hs, f, a, prefixSlot_round t hs] using hmag ⟨i, hs⟩ _ (hflow _ hia)
        _ ≤ ∑ i : Fin t.slots, B (t.j i - 1) := by
          let g (k : ℕ) := if hk : k < t.slots then B (t.j ⟨k, hk⟩ - 1) else 0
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
    have href : |ref m - ref a| ≤ C * τ₀ d := by
      have hdate' : |time m - time a| ≤ step := by
        conv_lhs => rw [← hdecomp]
        exact hspan (Nat.mod_lt m t.nonempty).le
      have hf := (scheduleFlow_abs_sub_le t hM hC (htime _ hcomplete) (htime _ le_rfl)).trans
        (mul_le_mul_of_nonneg_left hdate' hC₀)
      change |R ^ 2 * flow m - R ^ 2 * flow a| ≤ _
      rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_left hf (sq_nonneg R)).trans_eq (by
        dsimp only [step]
        field_simp [hR.ne'])
    exact (abs_sub _ _).trans (add_le_add htail href)
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, localError, motion, step]

theorem thermalSlotIncrement_eq (i : Fin t.slots) (x : ℝ) :
    thermalSlotIncrement t i x =
      -(d.δ * (((t.j i - 1 : ℕ) : ℝ) + 1)) * nThermal d F x (t.line i) (t.j i-1) := by
  have hi := (t.whole.mapsTo (Set.mem_univ i)).2.1
  simp only [thermalSlotIncrement, Nat.cast_sub hi, Nat.cast_one, sub_add_cancel]

/-- An envelope on the thermal lines controls two reference masses at
each actual port. The Lipschitz weight in level units carries a factor (R^{-2}). -/
theorem thermalReferenceContactIncrement_lipschitz
    {x₀ : ℝ} {A : ℕ → ℝ}
    (hA : ∀ i ∈ d.list, ∀ (j : ℕ) {x y : ℝ}, x₀ ≤ x → x₀ ≤ y →
      |(-(d.δ * ((j : ℝ) + 1)) * nThermal d F x i j) -
        (-(d.δ * ((j : ℝ) + 1)) * nThermal d F y i j)| ≤ A j * |x - y|)
    (u : t.Port) {x y : ℝ} (hx : x₀ ≤ x / R ^ 2) (hy : x₀ ≤ y / R ^ 2) :
    |thermalReferenceContactIncrement t u x - thermalReferenceContactIncrement t u y| ≤
      (A (t.freq u - 1) / R ^ 2) * |x-y| := by
  change |thermalSlotIncrement t (t.index u) (x / R ^ 2) -
    thermalSlotIncrement t (t.index u) (y / R ^ 2)| ≤ _
  rw [thermalSlotIncrement_eq, thermalSlotIncrement_eq]
  refine (hA (t.lineAt u) (t.whole.mapsTo (Set.mem_univ (t.index u))).1
    (t.freq u-1) hx hy).trans_eq ?_
  rw [← sub_div, abs_div, abs_of_nonneg (sq_nonneg R)]
  ring

/-- The explicit whole- and partial-round quadrature bound with the
thermal amplitude envelope and the frozen-frequency tail supplied by the
actual schedule. -/
theorem thermalPrefixReference_quadrature_of_envelope (hR : 0 < R)
    {M C : ℝ} {L : NNReal} (hM : massLevel d R s₀ / R ≤ M)
    (hC : ∀ x ∈ Set.Icc d.θ M, |drift d F x| ≤ C)
    (hL : LipschitzOnWith L (drift d F) (Set.Icc d.θ M))
    (A : ℕ → ℝ) (hA : Summable A) (hA₀ : ∀ j, 0 ≤ A j)
    (hline : ∀ i ∈ d.list, ∀ (j : ℕ) {x y : ℝ}, d.θ ≤ x → d.θ ≤ y →
      |(-(d.δ * ((j : ℝ) + 1)) * nThermal d F x i j) -
        (-(d.δ * ((j : ℝ) + 1)) * nThermal d F y i j)| ≤ A j * |x - y|) :
    ∃ B : ℕ → ℝ, Summable B ∧ (∀ j, 0 ≤ B j) ∧
      ∃ err : ℝ, 0 ≤ err ∧ ∀ {m : ℕ}, m ≤ t.slots * t.rounds →
        thermalPrefixDate t m ≤ t.endDate →
        let step := τ₀ d / R ^ 2
        |d.δ * s₀ + (∑ u : t.Port, if u.val < m then
            thermalReferenceContactIncrement t u (thermalPrefixReference t u.val) else 0) -
          thermalPrefixReference t m| ≤
          (m / t.slots : ℕ) * (C * step * ((d.list.card : ℝ) * ∑' j, A j) + err +
            R ^ 2 * ((L : ℝ) * C) * step ^ 2) +
          ((d.list.card : ℝ) * ∑' j, B j + C * τ₀ d) := by
  have hθ := d.positive.2.2.2.1.1
  obtain ⟨B, hB, hmag⟩ := drift_series_uniform d F hθ
  have hB₀ j := (norm_nonneg _).trans (hmag monopole j le_rfl)
  obtain ⟨T, _, hT₀, htail⟩ := frozenThermalRound_drift_error t hθ
  refine ⟨B, hB, hB₀, (d.list.card : ℝ) * ∑' j, T (j + jMax d R),
    mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun _ => hT₀ _), ?_⟩
  intro m hm hdate
  refine thermalPrefixReference_quadrature t hR hm hdate hM hC hL A B hA hA₀ hB hB₀ ?_ ?_ ?_
  · intro i x hx y hy
    rw [thermalSlotIncrement_eq, thermalSlotIncrement_eq]
    exact hline _ (t.whole.mapsTo (Set.mem_univ i)).1 _ hx.1 hy.1
  · intro i x hx
    rw [thermalSlotIncrement_eq, ← Real.norm_eq_abs, neg_mul, norm_neg, mul_comm d.δ]
    exact hmag _ _ hx.1
  · exact fun r x hx => htail r hx.1

/-- The per-port derivative envelope, in the level units of the stopped
energy comparison. It is zero beyond the actual schedule. -/
def thermalContactLipschitzWeight (A : ℕ → ℝ) (i : ℕ) : ℝ :=
  if hi : i < t.slots * t.rounds then A (t.freq ⟨i, hi⟩ - 1) / R ^ 2 else 0

/-- Attaching the actual slot Lipschitz estimates to the finite drift and
quadrature budgets gives the deterministic comparison on each prefix. -/
theorem contactMeanPrefix_compare_thermalReference_on_positiveFloor (hR : 0 < R)
    {x₀ : ℝ} (hx₀ : x₀ ≤ d.θ)
    (A : ℕ → ℝ)
    (hA : ∀ i ∈ d.list, ∀ (j : ℕ) {x y : ℝ}, x₀ ≤ x → x₀ ≤ y →
      |(-(d.δ * ((j : ℝ) + 1)) * nThermal d F x i j) -
        (-(d.δ * ((j : ℝ) + 1)) * nThermal d F y i j)| ≤ A j * |x - y|)
    (π : Path t) {m floor : ℕ} (hm : m ≤ t.slots * t.rounds)
    (hdate : thermalPrefixDate t m ≤ t.endDate) (hfloor : x₀ ≤ massLevel d R floor / R)
    (halive : ∀ i < m, floor ≤ prior t π i) {εfinite εquad : ℝ}
    (hfinite : |contactMeanPrefix t (contactLevelIncrement t d.δ) π m -
      ∑ u : t.Port, if u.val < m then thermalContactLevelIncrement t u (prior t π u.val) else 0| ≤ εfinite)
    (hquad : |d.δ * s₀ + (∑ u : t.Port, if u.val < m then
      thermalReferenceContactIncrement t u (thermalPrefixReference t u.val) else 0) -
      thermalPrefixReference t m| ≤ εquad) :
    |d.δ * s₀ + contactMeanPrefix t (contactLevelIncrement t d.δ) π m - thermalPrefixReference t m| ≤
      εfinite + εquad + ∑ i ∈ Finset.range m, thermalContactLipschitzWeight t A i *
        |d.δ * (prior t π i : ℝ) - thermalPrefixReference t i| := by
  refine contactMeanPrefix_compare_of_thermal t π hm (thermalPrefixReference t)
    (thermalContactLipschitzWeight t A) hfinite hquad ?_
  intro u hu
  have hlevel (l : ℕ) : massLevel d R l / R = d.δ * l / R ^ 2 := by
    unfold massLevel gap
    field_simp [hR.ne']
  have hleft : x₀ ≤ d.δ * (prior t π u.val : ℝ) / R ^ 2 := by
    rw [← hlevel]
    exact hfloor.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (halive _ hu)) (div_nonneg d.positive.2.1.le hR.le))
      hR.le)
  have ht : thermalPrefixDate t u.val ∈ Set.Icc 120 t.endDate := by
    exact thermalPrefixDate_mem t hR hu.le hdate
  have hright : x₀ ≤ thermalPrefixReference t u.val / R ^ 2 := by
    rw [thermalPrefixReference, mul_comm (R ^ 2), mul_div_cancel_right₀ _ (pow_ne_zero 2 hR.ne')]
    exact hx₀.trans (t.solution.2.2.2 _ ht).1
  rw [thermalContactLipschitzWeight, dite_eq_left u.isLt]
  change |-(d.δ * (t.freq u : ℝ)) * nThermal d F
    (massLevel d R (prior t π u.val) / R) (t.lineAt u) (t.freq u-1) -
    thermalReferenceContactIncrement t u (thermalPrefixReference t u.val)| ≤ _
  rw [hlevel]
  exact thermalReferenceContactIncrement_lipschitz t hA u hleft hright

theorem contactMeanPrefix_compare_thermalReference (hR : 0 < R)
    (A : ℕ → ℝ)
    (hA : ∀ i ∈ d.list, ∀ (j : ℕ) {x y : ℝ}, d.θ ≤ x → d.θ ≤ y →
      |(-(d.δ * ((j : ℝ) + 1)) * nThermal d F x i j) -
        (-(d.δ * ((j : ℝ) + 1)) * nThermal d F y i j)| ≤ A j * |x - y|)
    (π : Path t) {m floor : ℕ} (hm : m ≤ t.slots * t.rounds)
    (hdate : thermalPrefixDate t m ≤ t.endDate) (hfloor : d.θ ≤ massLevel d R floor / R)
    (halive : ∀ i < m, floor ≤ prior t π i) {εfinite εquad : ℝ}
    (hfinite : |contactMeanPrefix t (contactLevelIncrement t d.δ) π m -
      ∑ u : t.Port, if u.val < m then thermalContactLevelIncrement t u (prior t π u.val) else 0| ≤ εfinite)
    (hquad : |d.δ * s₀ + (∑ u : t.Port, if u.val < m then
      thermalReferenceContactIncrement t u (thermalPrefixReference t u.val) else 0) -
      thermalPrefixReference t m| ≤ εquad) :
    |d.δ * s₀ + contactMeanPrefix t (contactLevelIncrement t d.δ) π m - thermalPrefixReference t m| ≤
      εfinite + εquad + ∑ i ∈ Finset.range m, thermalContactLipschitzWeight t A i *
        |d.δ * (prior t π i : ℝ) - thermalPrefixReference t i| :=
  contactMeanPrefix_compare_thermalReference_on_positiveFloor t hR le_rfl
    A hA π hm hdate hfloor halive hfinite hquad

end QG.Scalar.Records
