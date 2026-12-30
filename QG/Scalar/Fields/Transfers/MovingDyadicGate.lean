import QG.Scalar.Fields.Occupation.NumberRow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Smooth squared gates for the dyadic schedule. Their derivatives are
uniform in the normalized coordinate, including the overlap regions. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH

open private intervalStep intervalStep_spec r_pos r_succ
  from QG.Scalar.Fields.Occupation.NumberRow

private def scheduleGateAngle (t : ℝ) :=
  (Real.pi / 2) * intervalStep 1 2 t

private theorem scheduleGateAngle_smooth : ContDiff ℝ ∞ scheduleGateAngle := by
  unfold scheduleGateAngle intervalStep
  exact contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

private theorem scheduleGateAngle_zero {t : ℝ} (ht : t ≤ 1) :
    scheduleGateAngle t = 0 := by
  rw [scheduleGateAngle, (intervalStep_spec (by norm_num : (1 : ℝ) < 2)).2.2.2.1 t ht, mul_zero]

private theorem scheduleGateAngle_full {t : ℝ} (ht : 2 ≤ t) :
    scheduleGateAngle t = Real.pi / 2 := by
  rw [scheduleGateAngle, (intervalStep_spec (by norm_num : (1 : ℝ) < 2)).2.2.2.2 t ht, mul_one]

private theorem scheduleGateAngle_bounds (t : ℝ) :
    0 ≤ scheduleGateAngle t ∧ scheduleGateAngle t ≤ Real.pi / 2 := by
  unfold scheduleGateAngle intervalStep
  exact ⟨mul_nonneg (by positivity) (Real.smoothTransition.nonneg _),
    (mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) (by positivity)).trans_eq (mul_one _)⟩

/-- The common normalized switch centered at unit free mass. -/
def normalizedScheduleGate (t : ℝ) :=
  Real.sin (scheduleGateAngle (2*t)) * Real.cos (scheduleGateAngle t)

/-- The dyadic mass gate with the canonical inactive floor. -/
def dyadicScheduleGate (floor j : ℕ) (t : ℝ) :=
  if floor ≤ j then normalizedScheduleGate (t / r j) else 0

/-- The low branch complement of exactly the same dyadic gates. -/
def dyadicScheduleLow (floor : ℕ) (t : ℝ) :=
  Real.cos (scheduleGateAngle (2 * (t / r floor)))

theorem normalizedScheduleGate_smooth : ContDiff ℝ ∞ normalizedScheduleGate := by
  unfold normalizedScheduleGate
  exact (Real.contDiff_sin.comp (scheduleGateAngle_smooth.comp (contDiff_const.mul contDiff_id))).mul
    (Real.contDiff_cos.comp scheduleGateAngle_smooth)

private theorem normalizedScheduleGate_le {t : ℝ} (ht : t ≤ 1 / 2) :
    normalizedScheduleGate t = 0 := by
  simp only [normalizedScheduleGate, scheduleGateAngle_zero (by linarith : 2*t ≤ 1),
    Real.sin_zero, zero_mul]

private theorem normalizedScheduleGate_ge {t : ℝ} (ht : 2 ≤ t) :
    normalizedScheduleGate t = 0 := by
  simp only [normalizedScheduleGate, scheduleGateAngle_full ht, Real.cos_pi_div_two, mul_zero]

private theorem normalizedScheduleGate_nonneg (t : ℝ) : 0 ≤ normalizedScheduleGate t := by
  have h₂ := scheduleGateAngle_bounds (2*t)
  have h₁ := scheduleGateAngle_bounds t
  exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h₂.1 (by linarith [Real.pi_pos, h₂.2]))
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos,h₁.1], h₁.2⟩)

private theorem normalizedScheduleGate_sq (t : ℝ) :
    normalizedScheduleGate t ^ 2 =
      Real.cos (scheduleGateAngle t)^2 - Real.cos (scheduleGateAngle (2*t))^2 := by
  by_cases ht : t ≤ 1
  · simp only [normalizedScheduleGate, scheduleGateAngle_zero ht, Real.cos_zero, mul_one, one_pow]
    linarith [Real.sin_sq_add_cos_sq (scheduleGateAngle (2*t))]
  · have ht' : 2 ≤ 2*t := by linarith [le_of_not_ge ht]
    simp [normalizedScheduleGate, scheduleGateAngle_full ht']

/-- The gate family satisfies the support, smoothness and sign components
of the frozen schedule on every dyad, including dyad zero. -/
theorem dyadicScheduleGate_support (floor j : ℕ) :
    (∀ n : ℕ, ContDiff ℝ n (dyadicScheduleGate floor j)) ∧
      tsupport (dyadicScheduleGate floor j) ⊆ Icc (r j / 2) (2*r j) ∧
      ∀ t, 0 ≤ dyadicScheduleGate floor j t := by
  by_cases h : floor ≤ j
  · have he : dyadicScheduleGate floor j = fun t => normalizedScheduleGate (t / r j) := by
      funext t
      simp [dyadicScheduleGate, h]
    rw [he]
    refine ⟨fun n => (normalizedScheduleGate_smooth.of_le (by exact_mod_cast le_top)).comp
      (contDiff_id.div_const _), closure_minimal (fun t ht => ?_) isClosed_Icc,
      fun t => normalizedScheduleGate_nonneg _⟩
    have hn : normalizedScheduleGate (t / r j) ≠ 0 := ht
    constructor
    · by_contra! h'
      exact hn (normalizedScheduleGate_le ((div_le_iff₀ (r_pos j)).mpr (by linarith)))
    · by_contra! h'
      exact hn (normalizedScheduleGate_ge ((le_div_iff₀ (r_pos j)).mpr h'.le))
  · have he : dyadicScheduleGate floor j = 0 := by funext t; simp [dyadicScheduleGate, h]
    rw [he]
    exact ⟨fun _ => contDiff_const, by simp, fun _ => le_rfl⟩

private theorem dyadicScheduleGate_telescopes (floor : ℕ) (u : ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, dyadicScheduleGate floor (i+floor) u ^ 2) =
      Real.cos (scheduleGateAngle (2 * (u / r (N+floor))))^2 -
        dyadicScheduleLow floor u ^ 2 := by
  let a (i : ℕ) := Real.cos (scheduleGateAngle (2 * (u / r (i+floor))))^2
  have hr (i : ℕ) : 2 * (u / r (i+1+floor)) = u / r (i+floor) := by
    rw [show i+1+floor = (i+floor)+1 by omega, r_succ]
    field_simp [(r_pos (i+floor)).ne']
  have he (i : ℕ) : dyadicScheduleGate floor (i+floor) u ^ 2 = a (i+1) - a i := by
    rw [dyadicScheduleGate, ite_eq_left (Nat.le_add_left floor i), normalizedScheduleGate_sq]
    dsimp [a]
    rw [hr]
  simp_rw [he]
  rw [Finset.sum_range_sub]
  simp [a, dyadicScheduleLow]

/-- Exact square partition with the low branch retained, and with the
unit sum on the canonical active range. -/
theorem dyadicScheduleGate_partition (floor : ℕ) (u : ℝ) :
    HasSum (fun j => dyadicScheduleGate floor j u ^ 2) (1 - dyadicScheduleLow floor u ^ 2) ∧
    (2*r floor ≤ u → HasSum (fun j => dyadicScheduleGate floor (j+floor) u ^ 2) 1) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2*|u|) (by norm_num : (1 : ℝ) < 2)
  have hN' : u ≤ r (N+floor)/2 := by
    have h₁ : r N ≤ r (N+floor) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_right _ _)
    change 2 * |u| < r N at hN
    linarith [le_abs_self u]
  have hsum : (∑ i ∈ Finset.range N, dyadicScheduleGate floor (i+floor) u ^ 2) =
      1 - dyadicScheduleLow floor u ^ 2 := by
    rw [dyadicScheduleGate_telescopes,
      scheduleGateAngle_zero (by
        have h := (div_le_iff₀ (r_pos (N+floor))).mpr (by simpa [div_eq_mul_inv, mul_comm] using hN')
        linarith : 2 * (u / r (N+floor)) ≤ 1), Real.cos_zero, one_pow]
  have hshift : HasSum (fun j => dyadicScheduleGate floor (j+floor) u ^ 2)
      (1 - dyadicScheduleLow floor u ^ 2) := by
    rw [← hsum]
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    have hle : N ≤ i := Nat.le_of_not_gt fun h => hi (Finset.mem_range.mpr h)
    have hmono : r (N+floor) ≤ r (i+floor) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.add_le_add_right hle _)
    have hu : u ≤ r (i+floor) / 2 := by linarith
    have hz : u / r (i+floor) ≤ 1 / 2 := (div_le_iff₀ (r_pos (i+floor))).mpr (by linarith)
    simp [dyadicScheduleGate, normalizedScheduleGate_le hz]
  refine ⟨?_, fun hu => ?_⟩
  · have hzero : ∑ i ∈ Finset.range floor, dyadicScheduleGate floor i u ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [dyadicScheduleGate, not_le.mpr (Finset.mem_range.mp hi)]
    simpa only [hzero, add_zero] using
      (hasSum_nat_add_iff (f := fun j => dyadicScheduleGate floor j u ^ 2) floor).mp hshift
  · have hlow : dyadicScheduleLow floor u = 0 := by
      unfold dyadicScheduleLow
      rw [scheduleGateAngle_full (by
        have h : 2 ≤ u / r floor := (le_div_iff₀ (r_pos _)).mpr hu
        linarith), Real.cos_pi_div_two]
    simpa only [hlow, zero_pow (by decide : 2 ≠ 0), sub_zero] using hshift

/-- The low gate has the constant tails required by the same square partition. -/
theorem dyadicScheduleLow_tails (floor : ℕ) :
    (∀ n : ℕ, ContDiff ℝ n (dyadicScheduleLow floor)) ∧
      (∀ t ≤ r floor / 2, dyadicScheduleLow floor t = 1) ∧
      (∀ t ≥ 2 * r floor, dyadicScheduleLow floor t = 0) := by
  refine ⟨fun n => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · unfold dyadicScheduleLow
    exact ((Real.contDiff_cos.comp scheduleGateAngle_smooth).of_le
      (by exact_mod_cast le_top)).comp (contDiff_const.mul (contDiff_id.div_const _))
  · have h : t / r floor ≤ 1 / 2 := (div_le_iff₀ (r_pos floor)).mpr (by linarith)
    simp only [dyadicScheduleLow, scheduleGateAngle_zero (by linarith : 2 * (t / r floor) ≤ 1),
      Real.cos_zero]
  · have h : 2 ≤ t / r floor := (le_div_iff₀ (r_pos floor)).mpr ht
    simp only [dyadicScheduleLow, scheduleGateAngle_full (by linarith : 2 ≤ 2 * (t / r floor)),
      Real.cos_pi_div_two]

theorem normalizedScheduleGate_compact : HasCompactSupport normalizedScheduleGate := by
    refine (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2)).of_isClosed_subset isClosed_closure ?_
    apply closure_minimal _ isClosed_Icc
    intro t ht
    change normalizedScheduleGate t ≠ 0 at ht
    exact ⟨le_of_not_gt (fun h => ht (normalizedScheduleGate_le h.le)),
      le_of_not_gt (fun h => ht (normalizedScheduleGate_ge h.le))⟩

/-- The normalized smooth gates have derivative costs independent of the
floor and dyad. The physical normalization contributes exactly
`(L / (mass * 2^j))^n` at order `n`. -/
theorem dyadicScheduleGate_derivative_bound (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (floor j n : ℕ), n ≤ m → ∀ (L mass : ℝ) (t : ℝ),
      |iteratedDeriv n (fun e => dyadicScheduleGate floor j (L * e / mass)) t| ≤
        C * |L / (mass * r j)| ^ n := by
  obtain ⟨C,hC,hC'⟩ := normalizedScheduleGate_compact.exists_bound_iteratedFDeriv normalizedScheduleGate_smooth m
  refine ⟨C,hC,fun floor j n hn L mass t => ?_⟩
  by_cases h : floor ≤ j
  · let b := L / (mass * r j)
    have hfun : (fun e => dyadicScheduleGate floor j (L * e / mass)) =
        fun e => normalizedScheduleGate (b * e) := by
      funext e
      rw [dyadicScheduleGate, ite_eq_left h]
      congr 1
      simp only [b, div_eq_mul_inv, mul_inv_rev]
      ring
    rw [hfun, iteratedDeriv_comp_const_mul
      (normalizedScheduleGate_smooth.of_le (by exact_mod_cast le_top)), abs_mul, abs_pow,
      mul_comm (|b| ^ n)]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg _) _)
    simpa only [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hC' n hn (b * t)
  · have hfun : (fun e => dyadicScheduleGate floor j (L * e / mass)) = 0 := by
      funext e
      simp [dyadicScheduleGate, h]
    simpa [hfun] using mul_nonneg hC (pow_nonneg (abs_nonneg (L / (mass * r j))) n)

end QG.Scalar.Fields

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH

/-- Install the fixed normalized mass partition when forming the common
schedule. The clock scales, bandwidths and trigger functions are inherited. -/
def normalizedMassSchedule (s : Schedule) : Schedule :=
  { s with
    χ := dyadicScheduleGate s.floor
    support := dyadicScheduleGate_support s.floor
    unit := fun t ht => (dyadicScheduleGate_partition s.floor t).2 ht
    lowχ := dyadicScheduleLow s.floor
    inactive := ⟨fun j hj => by funext t; simp [dyadicScheduleGate, not_le.mpr hj],
      (dyadicScheduleLow_tails s.floor).1, (dyadicScheduleLow_tails s.floor).2.1,
      (dyadicScheduleLow_tails s.floor).2.2,
      fun t _ => (dyadicScheduleGate_partition s.floor t).1⟩ }

end QG.Scalar.Fields
