import QG.Scalar.BlackHoles.Records.Histories.ThermalQuadrature

/-! Uniform round counts and the terminal retained prefix of the thermal schedule. -/

noncomputable section
open Set MeasureTheory

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven

theorem thermalTau_pos (d : Mesh) : 0 < τ₀ d := by
  have hδ := d.positive.2.1
  have hv := d.positive.2.2.2.2.1.1
  unfold τ₀
  positivity

/-- On the fixed positive mass interval, the drift has a strictly positive
minimum independently of the initial mass level and scale. -/
theorem thermalDrift_uniform_lower (d : Mesh) (F : Barrier) {M : ℝ}
    (hM : d.θ ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc d.θ M, c ≤ drift d F x := by
  have hθ : 0 < d.θ := d.positive.2.2.2.1.1
  have hcont := (drift_continuousOn d F).mono
    (show Icc d.θ M ⊆ Ioi (0 : ℝ) from fun _ hx => hθ.trans_le hx.1)
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc d.θ M).Nonempty from ⟨d.θ, le_rfl, hM⟩) hcont
  exact ⟨drift d F x, drift_pos d F (hθ.trans_le hx.1), fun _ hy => hmin hy⟩

/-- The actual inverse-drift clock spends at most the length of the positive
mass interval divided by its drift floor, in rescaled time units. -/
theorem massClock_duration_le (d : Mesh) (F : Barrier) {m M c : ℝ}
    (hm : m ∈ Icc d.θ M) (hc : 0 < c) (hfloor : ∀ x ∈ Icc d.θ M, c ≤ drift d F x) :
    massClock d F m d.θ - 120 ≤ (M - d.θ) / c := by
  have hθ : 0 < d.θ := d.positive.2.2.2.1.1
  have hp (y : ℝ) : 0 < max d.θ y := hθ.trans_le (le_max_left _ _)
  have hcont : Continuous (fun y => (drift d F (max d.θ y))⁻¹) :=
    ((drift_continuousOn d F).comp_continuous (by fun_prop) hp).inv₀
      (fun y => (drift_pos d F (hp y)).ne')
  simp only [massClock, add_sub_cancel_right]
  calc
    _ ≤ ∫ _ in d.θ..m, c⁻¹ :=
      intervalIntegral.integral_mono_on hm.1 (hcont.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (fun y hy => by
          rw [max_eq_right hy.1, ← one_div, ← one_div]
          exact one_div_le_one_div_of_le hc (hfloor y ⟨hy.1, hy.2.trans hm.2⟩))
    _ = (m - d.θ) / c := by rw [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]
    _ ≤ (M - d.θ) / c := div_le_div_of_nonneg_right (sub_le_sub_right hm.2 _) hc.le

/-- The upward rounding contributes at most one round. Extra rounds are
priced separately by their own fixed quadratic budget. -/
theorem schedule_rounds_uniform_quadratic (d : Mesh) (F : Barrier) {M Bextra : ℝ}
    (hM : d.θ ≤ M) (hBextra : 0 ≤ Bextra) :
    ∃ B : ℝ, 0 < B ∧ ∀ {R : ℝ} {s₀ extra : ℕ},
      1 ≤ R → ∀ (hj : 1 ≤ jMax d R) (hm : d.θ < massLevel d R s₀ / R),
      massLevel d R s₀ / R ≤ M → (extra : ℝ) ≤ Bextra * R ^ 2 →
      ((schedule d F R s₀ extra hj hm).rounds : ℝ) ≤ B * R ^ 2 := by
  obtain ⟨c, hc, hfloor⟩ := thermalDrift_uniform_lower d F hM
  have hτ := thermalTau_pos d
  refine ⟨(M - d.θ) / c / τ₀ d + 1 + Bextra, ?_, ?_⟩
  · have hterm := div_nonneg (div_nonneg (sub_nonneg.mpr hM) hc.le) hτ.le
    linarith
  · intro R s₀ extra hR hj hm hmM hextra
    let duration := massClock d F (massLevel d R s₀ / R) d.θ - 120
    have hduration : 0 ≤ duration :=
      sub_nonneg.mpr (flow_solution d F _ hm).1.le
    have hbound : duration ≤ (M - d.θ) / c :=
      massClock_duration_le d F ⟨hm.le, hmM⟩ hc hfloor
    have hceil := (Nat.ceil_lt_add_one
      (div_nonneg (mul_nonneg hduration (sq_nonneg R)) hτ.le)).le
    have hR2 : 1 ≤ R ^ 2 := by nlinarith [sq_nonneg (R - 1)]
    have hdiv := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbound (sq_nonneg R)) hτ.le
    change (↑(⌈duration * R ^ 2 / τ₀ d⌉₊ + extra) : ℝ) ≤ _
    rw [Nat.cast_add]
    calc
      _ ≤ (duration * R ^ 2 / τ₀ d + 1) + Bextra * R ^ 2 := add_le_add hceil hextra
      _ ≤ ((M - d.θ) / c * R ^ 2 / τ₀ d + R ^ 2) + Bextra * R ^ 2 :=
        add_le_add (add_le_add hdiv hR2) le_rfl
      _ = _ := by ring

section Calendar

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- Separation of consecutive completed-slot dates in units of R³. -/
def thermalSlotStep : ℝ := (τ₀ d / R ^ 2) / t.slots

theorem thermalSlotStep_pos (hR : 0 < R) : 0 < thermalSlotStep t :=
  div_pos (div_pos (thermalTau_pos d) (pow_pos hR _)) (Nat.cast_pos.mpr t.nonempty)

theorem thermalPrefixDate_eq_slotStep (m : ℕ) :
    thermalPrefixDate t m = 120 + (m : ℝ) * thermalSlotStep t := by
  unfold thermalPrefixDate thermalSlotStep
  ring

theorem thermalPrefixDate_total_ge_endDate (hR : 0 < R) :
    t.endDate ≤ thermalPrefixDate t (t.slots * t.rounds) := by
  have hτ := thermalTau_pos d
  have hr2 := pow_pos hR 2
  have hcast : (t.slots : ℝ) ≠ 0 := (Nat.cast_pos.mpr t.nonempty).ne'
  have hrounds := (Nat.le_ceil ((t.endDate - 120) * R ^ 2 / τ₀ d)).trans
    (Nat.cast_le.mpr t.floorRounds)
  have hrounds' := (div_le_iff₀ hτ).mp hrounds
  have hduration := (le_div_iff₀ hr2).mpr hrounds'
  have hdate : thermalPrefixDate t (t.slots * t.rounds) =
      120 + (t.rounds : ℝ) * τ₀ d / R ^ 2 := by
    unfold thermalPrefixDate
    rw [Nat.cast_mul, mul_comm (t.slots : ℝ), mul_div_cancel_right₀ _ hcast]
    ring
  rw [hdate]
  linarith

/-- Number of completed slots through the thermal endpoint. A zero value
means only the initial, empty prefix has been reached. -/
def thermalFinalPrefix : ℕ :=
  ⌊(t.endDate - 120) / thermalSlotStep t⌋₊

/-- A prefix date is retained exactly when its index is no larger than
the floor of the number of slots elapsed at the terminal date. -/
theorem thermalPrefixDate_le_endDate_iff (hR : 0 < R) (m : ℕ) :
    thermalPrefixDate t m ≤ t.endDate ↔ m ≤ thermalFinalPrefix t := by
  have hstep := thermalSlotStep_pos t hR
  rw [thermalPrefixDate_eq_slotStep, thermalFinalPrefix,
    Nat.le_floor_iff (div_nonneg (sub_nonneg.mpr t.solution.1.le) hstep.le),
    le_div_iff₀ hstep]
  constructor <;> intro h <;> linarith only [h]

theorem thermalFinalPrefix_le_total (hR : 0 < R) :
    thermalFinalPrefix t ≤ t.slots * t.rounds := by
  have hdate := thermalPrefixDate_total_ge_endDate t hR
  rw [thermalPrefixDate_eq_slotStep] at hdate
  exact Nat.floor_le_of_le ((div_le_iff₀ (thermalSlotStep_pos t hR)).mpr
    (by simpa only [Nat.cast_mul] using
      (show t.endDate - 120 ≤ ((t.slots * t.rounds : ℕ) : ℝ) * thermalSlotStep t by linarith)))

/-- The exact endpoint gap is smaller than one slot step. This includes the
case in which the endpoint is itself a completed-slot date. -/
theorem thermalFinalPrefix_date_gap (hR : 0 < R) :
    0 ≤ t.endDate - thermalPrefixDate t (thermalFinalPrefix t) ∧
    t.endDate - thermalPrefixDate t (thermalFinalPrefix t) < thermalSlotStep t := by
  have hlast := (thermalPrefixDate_le_endDate_iff t hR _).mpr le_rfl
  have hnext : t.endDate < thermalPrefixDate t (thermalFinalPrefix t + 1) :=
    lt_of_not_ge (fun h => Nat.not_succ_le_self _ ((thermalPrefixDate_le_endDate_iff t hR _).mp h))
  rw [thermalPrefixDate_eq_slotStep, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hnext
  rw [thermalPrefixDate_eq_slotStep]
  constructor <;> linarith [show 120 + (thermalFinalPrefix t : ℝ) * thermalSlotStep t ≤ t.endDate
    by rw [← thermalPrefixDate_eq_slotStep]; exact hlast]

theorem thermalPrefixDate_port (hR : 0 < R) (u : t.Port) :
    t.date u = loadTime R + 3 + (thermalPrefixDate t (u.val + 1) - 120) * R ^ 3 := by
  have hslots : (t.slots : ℝ) ≠ 0 := (Nat.cast_pos.mpr t.nonempty).ne'
  unfold Schedule.date thermalPrefixDate
  push_cast
  field_simp [hR.ne', hslots]
  ring

/-- In physical time, an actual port completes by the thermal endpoint
exactly when the corresponding completed prefix is in the floor calendar. -/
theorem thermalFinalPrefix_port_iff (hR : 0 < R) (u : t.Port) :
    t.date u ≤ loadTime R + 3 + (t.endDate - 120) * R ^ 3 ↔
      u.val + 1 ≤ thermalFinalPrefix t := by
  rw [thermalPrefixDate_port t hR, add_le_add_iff_left,
    mul_le_mul_iff_left₀ (pow_pos hR 3), sub_le_sub_iff_right]
  exact thermalPrefixDate_le_endDate_iff t hR _

/-- At the last retained prefix the reference mass fraction is above θ
and differs from θ by at most the drift bound times one slot step. -/
theorem thermalFinalPrefix_flow_bounds (hR : 0 < R) {M C : ℝ}
    (hM : massLevel d R s₀ / R ≤ M)
    (hC : ∀ x ∈ Icc d.θ M, |drift d F x| ≤ C) :
    0 ≤ t.flow (thermalPrefixDate t (thermalFinalPrefix t)) - d.θ ∧
    t.flow (thermalPrefixDate t (thermalFinalPrefix t)) - d.θ ≤ C * thermalSlotStep t := by
  have ha : thermalPrefixDate t (thermalFinalPrefix t) ∈ Icc 120 t.endDate := by
    refine ⟨?_, (thermalPrefixDate_le_endDate_iff t hR _).mpr le_rfl⟩
    rw [thermalPrefixDate_eq_slotStep]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (thermalSlotStep_pos t hR).le)
  have hb : t.endDate ∈ Icc (120 : ℝ) t.endDate := ⟨t.solution.1.le, le_rfl⟩
  have hC₀ := (abs_nonneg _).trans (hC _ (scheduleFlow_mem_massInterval t hM ha))
  have hflow := scheduleFlow_abs_sub_le t hM hC ha hb
  have hnonneg := sub_nonneg.mpr (t.solution.2.2.2 _ ha).1
  rw [t.solution.2.2.1, abs_sub_comm d.θ, abs_of_nonneg hnonneg,
    abs_of_nonneg (sub_nonneg.mpr ha.2)] at hflow
  exact ⟨hnonneg, hflow.trans
    (mul_le_mul_of_nonneg_left (thermalFinalPrefix_date_gap t hR).2.le hC₀)⟩

end Calendar

/-- The gap at the terminal prefix is O(R⁻²) uniformly in the schedule
with fixed mesh, barrier and upper initial mass fraction. -/
theorem thermalFinalPrefix_flow_uniform (d : Mesh) (F : Barrier) {M : ℝ}
    (hM : d.θ ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀),
      0 < R → massLevel d R s₀ / R ≤ M →
      0 ≤ t.flow (thermalPrefixDate t (thermalFinalPrefix t)) - d.θ ∧
      t.flow (thermalPrefixDate t (thermalFinalPrefix t)) - d.θ ≤ K / R ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := scheduleFlow_uniform_bound (d := d) (F := F) hM
  have hτ := thermalTau_pos d
  refine ⟨C * τ₀ d, mul_pos hC hτ, ?_⟩
  intro R s₀ t hR hm
  obtain ⟨hlo, hhi⟩ := thermalFinalPrefix_flow_bounds t hR hm hbound
  refine ⟨hlo, hhi.trans ?_⟩
  rw [thermalSlotStep, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply div_le_self (div_nonneg hτ.le (sq_nonneg R))
  exact_mod_cast t.nonempty

end QG.Scalar.Records
