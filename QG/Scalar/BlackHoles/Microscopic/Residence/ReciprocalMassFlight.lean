import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.IntermediateValue

/-! Reference motion obtained by inverting a positive reciprocal-rate clock. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical NNReal Interval Topology

namespace QG.Scalar.Microscopic.MainMassFlight

/-- A positive Lipschitz rate on the closed interval traversed from start to lo. -/
structure RateBand (f : ℝ → ℝ) (lo start : ℝ) where
  ordered : lo ≤ start
  lower : ℝ
  upper : ℝ
  lip : ℝ≥0
  lower_pos : 0 < lower
  bounds : ∀ x ∈ Icc lo start, f x ∈ Icc lower upper
  lipschitz : LipschitzOnWith lip f (Icc lo start)

/-- The elapsed time to a normalized mass, measured from the starting mass. -/
def travelTime (f : ℝ → ℝ) (start x : ℝ) : ℝ :=
  ∫ z in x..start, (f z)⁻¹

namespace RateBand

variable {f : ℝ → ℝ} {lo start : ℝ} (A : RateBand f lo start)

/-- The duration down to the lower endpoint. -/
def duration (_ : RateBand f lo start) : ℝ := travelTime f start lo

private theorem upper_pos : 0 < A.upper :=
  A.lower_pos.trans_le ((A.bounds start ⟨A.ordered, le_rfl⟩).1.trans
    (A.bounds start ⟨A.ordered, le_rfl⟩).2)

include A in
private theorem rate_pos {x : ℝ} (hx : x ∈ Icc lo start) : 0 < f x :=
  A.lower_pos.trans_le (A.bounds x hx).1

include A in
private theorem inverse_continuous : ContinuousOn (fun x => (f x)⁻¹) (Icc lo start) :=
  A.lipschitz.continuousOn.inv₀ (fun _ hx => (A.rate_pos hx).ne')

private theorem interval_subset {x y : ℝ} (hx : x ∈ Icc lo start)
    (hy : y ∈ Icc lo start) : Icc x y ⊆ Icc lo start :=
  fun _ hz => ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩

include A in
private theorem inverse_integrable {x y : ℝ}
    (hx : x ∈ Icc lo start) (hy : y ∈ Icc lo start) (hxy : x ≤ y) :
    IntervalIntegrable (fun z => (f z)⁻¹) volume x y :=
  (A.inverse_continuous.mono (interval_subset hx hy)).intervalIntegrable_of_Icc hxy

include A in
private theorem time_diff_eq {x y : ℝ} (hx : x ∈ Icc lo start) (hy : y ∈ Icc lo start)
    (hxy : x ≤ y) :
    travelTime f start x - travelTime f start y = ∫ z in x..y, (f z)⁻¹ := by
  unfold travelTime
  have h := intervalIntegral.integral_add_adjacent_intervals (A.inverse_integrable hx hy hxy)
    (A.inverse_integrable hy ⟨A.ordered, le_rfl⟩ hy.2)
  linarith only [h]

/-- Exact two-sided travel-time bounds in terms of the change in mass. -/
theorem travelTime_diff_bounds {x y : ℝ} (hx : x ∈ Icc lo start) (hy : y ∈ Icc lo start)
    (hxy : x ≤ y) :
    (y - x) / A.upper ≤ travelTime f start x - travelTime f start y ∧
    travelTime f start x - travelTime f start y ≤ (y - x) / A.lower := by
  have hi := A.inverse_integrable hx hy hxy
  rw [A.time_diff_eq hx hy hxy]
  constructor
  · calc
      _ = ∫ _z in x..y, A.upper⁻¹ := by rw [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]
      _ ≤ _ := intervalIntegral.integral_mono_on hxy intervalIntegrable_const hi fun z hz =>
        inv_anti₀ (A.rate_pos (interval_subset hx hy hz)) (A.bounds z (interval_subset hx hy hz)).2
  · calc
      _ ≤ ∫ _z in x..y, A.lower⁻¹ := intervalIntegral.integral_mono_on hxy hi intervalIntegrable_const
        fun z hz => inv_anti₀ A.lower_pos (A.bounds z (interval_subset hx hy hz)).1
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]

include A in
theorem travelTime_strictAnti : StrictAntiOn (travelTime f start) (Icc lo start) := by
  intro x hx y hy hxy
  exact sub_pos.mp ((div_pos (sub_pos.mpr hxy) A.upper_pos).trans_le
    (A.travelTime_diff_bounds hx hy hxy.le).1)

include A in
private theorem travelTime_le_iff {x y : ℝ} (hx : x ∈ Icc lo start) (hy : y ∈ Icc lo start) :
    travelTime f start x ≤ travelTime f start y ↔ y ≤ x := by
  constructor
  · intro h
    exact le_of_not_gt fun hxy => h.not_gt (A.travelTime_strictAnti hx hy hxy)
  · exact fun h => A.travelTime_strictAnti.antitoneOn hy hx h

include A in
theorem travelTime_continuous : ContinuousOn (travelTime f start) (Icc lo start) := by
  have hbound : ∀ x ∈ Icc lo start, ∀ y ∈ Icc lo start, x ≤ y →
      |travelTime f start x - travelTime f start y| ≤ A.lower⁻¹ * |x - y| := by
    intro x hx y hy hxy
    have hh := A.travelTime_diff_bounds hx hy hxy
    rw [abs_of_nonneg ((div_nonneg (sub_nonneg.mpr hxy) A.upper_pos.le).trans hh.1),
      abs_of_nonpos (sub_nonpos.mpr hxy)]
    exact hh.2.trans_eq (by rw [div_eq_mul_inv]; ring)
  have hLip : LipschitzOnWith ⟨A.lower⁻¹, inv_nonneg.mpr A.lower_pos.le⟩
      (travelTime f start) (Icc lo start) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq, Real.dist_eq]
    obtain hxy | hyx := le_total x y
    · exact hbound x hx y hy hxy
    · rw [abs_sub_comm (travelTime f start x), abs_sub_comm x]
      exact hbound y hy x hx hyx
  exact hLip.continuousOn

@[simp] theorem travelTime_start : travelTime f start start = 0 := by simp [travelTime]

theorem travelTime_mem {x : ℝ} (hx : x ∈ Icc lo start) :
    travelTime f start x ∈ Icc (0 : ℝ) A.duration := by
  constructor
  · rw [← travelTime_start (f := f) (start := start)]
    exact (A.travelTime_le_iff ⟨A.ordered, le_rfl⟩ hx).mpr hx.2
  · exact (A.travelTime_le_iff hx ⟨le_rfl, A.ordered⟩).mpr hx.1

theorem duration_nonneg : 0 ≤ A.duration := (A.travelTime_mem ⟨le_rfl, A.ordered⟩).1

private theorem exists_mass (t : ℝ) (ht : t ∈ Icc (0 : ℝ) A.duration) :
    ∃ x ∈ Icc lo start, travelTime f start x = t := by
  exact intermediate_value_Icc' A.ordered A.travelTime_continuous
    (by simpa only [travelTime_start, duration] using ht)

private theorem clampedTime_mem (t : ℝ) : min (max 0 t) A.duration ∈ Icc (0 : ℝ) A.duration :=
  ⟨le_min (le_max_left _ _) A.duration_nonneg, min_le_right _ _⟩

/-- The inverse reciprocal clock, held at the start before time zero and
at the lower endpoint after the duration. -/
def position (t : ℝ) : ℝ :=
  (A.exists_mass (min (max 0 t) A.duration) (A.clampedTime_mem t)).choose

theorem position_mem (t : ℝ) : A.position t ∈ Icc lo start :=
  (A.exists_mass _ (A.clampedTime_mem t)).choose_spec.1

theorem travelTime_position (t : ℝ) :
    travelTime f start (A.position t) = min (max 0 t) A.duration :=
  (A.exists_mass _ (A.clampedTime_mem t)).choose_spec.2

theorem travelTime_position_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) A.duration) :
    travelTime f start (A.position t) = t := by
  rw [A.travelTime_position, max_eq_right ht.1, min_eq_left ht.2]

/-- The travel-time integral is exactly the clock at which the path hits each target. -/
theorem position_travelTime {x : ℝ} (hx : x ∈ Icc lo start) :
    A.position (travelTime f start x) = x :=
  A.travelTime_strictAnti.injOn (A.position_mem _) hx
    (A.travelTime_position_of_mem (A.travelTime_mem hx))

theorem position_zero : A.position 0 = start := by
  rw [← travelTime_start (f := f) (start := start)]
  exact A.position_travelTime ⟨A.ordered, le_rfl⟩

theorem position_duration : A.position A.duration = lo :=
  A.position_travelTime ⟨le_rfl, A.ordered⟩

/-- Exact crossing order, including a sample past the lower endpoint. -/
theorem position_le_iff {x t : ℝ} (hx : x ∈ Icc lo start) (ht : 0 ≤ t) :
    A.position t ≤ x ↔ travelTime f start x ≤ t := by
  rw [← A.travelTime_le_iff hx (A.position_mem t), A.travelTime_position, max_eq_right ht, le_min_iff]
  exact ⟨And.left, fun h => ⟨h, (A.travelTime_mem hx).2⟩⟩

theorem position_antitone : Antitone A.position := by
  intro t u htu
  apply (A.travelTime_le_iff (A.position_mem t) (A.position_mem u)).mp
  simp only [A.travelTime_position]
  exact min_le_min_right _ (max_le_max_left _ htu)

private theorem position_sub_le {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) A.duration)
    (hu : u ∈ Icc (0 : ℝ) A.duration) (htu : t ≤ u) :
    A.position t - A.position u ≤ A.upper * (u - t) := by
  have h := (A.travelTime_diff_bounds (A.position_mem u) (A.position_mem t)
    (A.position_antitone htu)).1
  rw [A.travelTime_position_of_mem hu, A.travelTime_position_of_mem ht, div_le_iff₀ A.upper_pos] at h
  simpa only [mul_comm] using h

/-- Continuity on the closed flight interval, with a Lipschitz constant equal to the rate cap. -/
theorem position_lipschitz : LipschitzOnWith ⟨A.upper, A.upper_pos.le⟩
    A.position (Icc (0 : ℝ) A.duration) := by
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) A.duration)
      (u : ℝ) (hu : u ∈ Icc (0 : ℝ) A.duration) (htu : t ≤ u) :
      |A.position t - A.position u| ≤ A.upper * |t - u| := by
    rw [abs_of_nonneg (sub_nonneg.mpr (A.position_antitone htu)),
      abs_of_nonpos (sub_nonpos.mpr htu)]
    exact (A.position_sub_le ht hu htu).trans_eq (by ring)
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht u hu
  rw [Real.dist_eq, Real.dist_eq]
  obtain htu | hut := le_total t u
  · exact hbound t ht u hu htu
  · rw [abs_sub_comm (A.position t), abs_sub_comm t]
    exact hbound u hu t ht hut

private theorem position_clampedTime (t : ℝ) :
    A.position (min (max 0 t) A.duration) = A.position t := by
  apply A.travelTime_strictAnti.injOn (A.position_mem _) (A.position_mem _)
  rw [A.travelTime_position_of_mem (A.clampedTime_mem t), A.travelTime_position]

/-- The reference remains continuous at both endpoints under the constant extension. -/
theorem position_continuous : Continuous A.position := by
  let clock (t : ℝ) := min (max 0 t) A.duration
  have hc : Continuous clock := (continuous_const.max continuous_id).min continuous_const
  have hmap : MapsTo clock univ (Icc (0 : ℝ) A.duration) := fun t _ => A.clampedTime_mem t
  have h := continuousOn_univ.mp (A.position_lipschitz.continuousOn.comp hc.continuousOn hmap)
  have heq : A.position ∘ clock = A.position := funext A.position_clampedTime
  rwa [heq] at h

/-- The reference solves the signed mass ODE in the interior of the flight. -/
theorem position_hasDerivAt {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) A.duration) :
    HasDerivAt A.position (-f (A.position t)) t := by
  have hx := A.position_mem t
  have htime := A.travelTime_position_of_mem (Ioo_subset_Icc_self ht)
  have hxlo : lo < A.position t := lt_of_le_of_ne hx.1 (by
    intro h
    have ht' : A.duration = t := by rw [duration, h, htime]
    exact ht.2.ne ht'.symm)
  have hxhi : A.position t < start := lt_of_le_of_ne hx.2 (by
    intro h
    have ht' : 0 = t := by rwa [h, travelTime_start] at htime
    exact ht.1.ne ht')
  have hcont := A.inverse_continuous.continuousAt (Icc_mem_nhds hxlo hxhi)
  have hderiv : HasDerivAt (travelTime f start) (-(f (A.position t))⁻¹) (A.position t) :=
    intervalIntegral.integral_hasDerivAt_left
      (A.inverse_integrable hx ⟨A.ordered, le_rfl⟩ hx.2)
      ⟨Icc lo start, Icc_mem_nhds hxlo hxhi,
        A.inverse_continuous.aestronglyMeasurable measurableSet_Icc⟩ hcont
  have hnear : ∀ᶠ u in 𝓝 t, u ∈ Icc (0 : ℝ) A.duration := Icc_mem_nhds ht.1 ht.2
  have hleft : ∀ᶠ u in 𝓝 t, travelTime f start (A.position u) = u :=
    hnear.mono fun _ hu => A.travelTime_position_of_mem hu
  simpa only [inv_neg, inv_inv] using hderiv.of_local_left_inverse
    (A.position_lipschitz.continuousOn.continuousAt (Icc_mem_nhds ht.1 ht.2))
    (neg_ne_zero.mpr (inv_ne_zero (A.rate_pos hx).ne')) hleft

/-- The absolute one-step error coefficient, uniform over the flight interval. -/
def eulerConstant : ℝ := (A.lip : ℝ) * A.upper ^ 2 / A.lower

theorem eulerConstant_nonneg : 0 ≤ A.eulerConstant := by
  unfold eulerConstant
  exact div_nonneg (mul_nonneg A.lip.coe_nonneg (sq_nonneg _)) A.lower_pos.le

/-- The inverse clock has a quadratic forward Euler defect, including steps ending
at the lower endpoint. -/
theorem euler_defect {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) A.duration)
    (hu : u ∈ Icc (0 : ℝ) A.duration) (htu : t ≤ u) :
    |A.position u - A.position t + (u - t) * f (A.position t)| ≤
      A.eulerConstant * (u - t) ^ 2 := by
  let x := A.position t
  let y := A.position u
  have hx : x ∈ Icc lo start := A.position_mem t
  have hy : y ∈ Icc lo start := A.position_mem u
  have hyx : y ≤ x := A.position_antitone htu
  have htime := A.time_diff_eq hy hx hyx
  change travelTime f start y - travelTime f start x = _ at htime
  rw [show travelTime f start y = u from A.travelTime_position_of_mem hu,
    show travelTime f start x = t from A.travelTime_position_of_mem ht] at htime
  let error (z : ℝ) := f x * (f z)⁻¹ - 1
  have hi := A.inverse_integrable hy hx hyx
  have heq : (∫ z in y..x, error z) = y - x + (u - t) * f x := by
    rw [show (fun z => error z) = (fun z => f x * (f z)⁻¹ - 1) from rfl,
      intervalIntegral.integral_sub (hi.const_mul (f x)) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, ← htime, intervalIntegral.integral_const,
      smul_eq_mul, mul_one]
    ring
  let B := (A.lip : ℝ) / A.lower
  have hB : 0 ≤ B := div_nonneg A.lip.coe_nonneg A.lower_pos.le
  have hbound (z : ℝ) (hz : z ∈ Icc y x) : |error z| ≤ B * (x - y) := by
    have hz' := interval_subset hy hx hz
    have hfz := A.rate_pos hz'
    have hdiff := A.lipschitz.dist_le_mul x hx z hz'
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.2)] at hdiff
    have hdiff' := hdiff.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hz.1 x)
      A.lip.coe_nonneg)
    have hinv := inv_anti₀ A.lower_pos (A.bounds z hz').1
    rw [show error z = (f x - f z) * (f z)⁻¹ by
      dsimp only [error]
      rw [sub_mul, mul_inv_cancel₀ hfz.ne'], abs_mul, abs_of_nonneg (inv_nonneg.mpr hfz.le)]
    calc
      _ ≤ ((A.lip : ℝ) * (x - y)) * A.lower⁻¹ :=
        mul_le_mul hdiff' hinv (inv_nonneg.mpr hfz.le) (mul_nonneg A.lip.coe_nonneg (sub_nonneg.mpr hyx))
      _ = B * (x - y) := by dsimp only [B]; rw [div_eq_mul_inv]; ring
  have hlength : x - y ≤ A.upper * (u - t) := A.position_sub_le ht hu htu
  change |y - x + (u - t) * f x| ≤ _
  rw [← heq]
  calc
    _ ≤ ∫ z in y..x, |error z| := intervalIntegral.abs_integral_le_integral_abs hyx
    _ ≤ ∫ _z in y..x, B * (x - y) :=
      intervalIntegral.integral_mono_on hyx ((hi.const_mul (f x)).sub intervalIntegrable_const).abs
        intervalIntegrable_const hbound
    _ = B * (x - y)^2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ B * (A.upper * (u - t))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hyx) hlength 2) hB
    _ = _ := by dsimp only [B, eulerConstant]; simp only [div_eq_mul_inv]; ring

/-- The reference mesh sample at index n. -/
def sample (step : ℝ) (n : ℕ) : ℝ := A.position ((n : ℝ) * step)

/-- The index of the first sample at or below the target. -/
def hitIndex (f : ℝ → ℝ) (start target step : ℝ) : ℕ :=
  ⌈travelTime f start target / step⌉₊

theorem sample_le_iff {step target : ℝ} (hstep : 0 < step) (hx : target ∈ Icc lo start)
    (n : ℕ) : A.sample step n ≤ target ↔ hitIndex f start target step ≤ n := by
  rw [sample, A.position_le_iff hx (mul_nonneg (Nat.cast_nonneg _) hstep.le),
    hitIndex, Nat.ceil_le, div_le_iff₀ hstep]

theorem first_hit {step target : ℝ} (hstep : 0 < step) (hx : target ∈ Icc lo start) :
    IsLeast {n : ℕ | A.sample step n ≤ target} (hitIndex f start target step) :=
  ⟨(A.sample_le_iff hstep hx _).mpr le_rfl, fun _ hn => (A.sample_le_iff hstep hx _).mp hn⟩

include A in
theorem hitIndex_time_bounds {step target : ℝ} (hstep : 0 < step) (hx : target ∈ Icc lo start) :
    travelTime f start target ≤ (hitIndex f start target step : ℝ) * step ∧
      (hitIndex f start target step : ℝ) * step < travelTime f start target + step := by
  unfold hitIndex
  constructor
  · exact (div_le_iff₀ hstep).mp (Nat.le_ceil _)
  · have h := mul_lt_mul_of_pos_right
      (Nat.ceil_lt_add_one (div_nonneg (A.travelTime_mem hx).1 hstep.le)) hstep
    rwa [add_mul, div_mul_cancel₀ _ hstep.ne', one_mul] at h

/-- The full-step Euler defect through the last sample at or before the duration. -/
theorem sample_euler_defect {step : ℝ} (hstep : 0 < step) (n : ℕ)
    (hn : ((n + 1 : ℕ) : ℝ) * step ≤ A.duration) :
    |A.sample step (n + 1) - A.sample step n + step * f (A.sample step n)| ≤
      A.eulerConstant * step ^ 2 := by
  have ht : 0 ≤ (n : ℝ) * step := mul_nonneg (Nat.cast_nonneg _) hstep.le
  have htu : (n : ℝ) * step ≤ ((n + 1 : ℕ) : ℝ) * step := by
    rw [Nat.cast_add, Nat.cast_one]
    nlinarith only [hstep]
  have h := A.euler_defect ⟨ht, htu.trans hn⟩ ⟨ht.trans htu, hn⟩ htu
  have hdiff : ((n + 1 : ℕ) : ℝ) * step - (n : ℝ) * step = step := by
    rw [Nat.cast_add, Nat.cast_one]
    ring
  simpa only [sample, hdiff] using h

/-- The active time increment between two consecutive samples. -/
def activeStep (step : ℝ) (n : ℕ) : ℝ :=
  min (((n + 1 : ℕ) : ℝ) * step) A.duration - min ((n : ℝ) * step) A.duration

/-- At and past the final partial step, use only the time elapsed on the flight. -/
theorem sample_euler_defect_clamped {step : ℝ} (hstep : 0 < step) (n : ℕ) :
    |A.sample step (n + 1) - A.sample step n + A.activeStep step n * f (A.sample step n)| ≤
      A.eulerConstant * step ^ 2 := by
  let t := (n : ℝ) * step
  let u := ((n + 1 : ℕ) : ℝ) * step
  have hu_eq : u = t + step := by dsimp [u, t]; rw [Nat.cast_add, Nat.cast_one]; ring
  have ht : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) hstep.le
  have htu : t ≤ u := by rw [hu_eq]; exact le_add_of_nonneg_right hstep.le
  have hmem (v : ℝ) (hv : 0 ≤ v) : min v A.duration ∈ Icc (0 : ℝ) A.duration :=
    ⟨le_min hv A.duration_nonneg, min_le_right _ _⟩
  have hpos (v : ℝ) (hv : 0 ≤ v) : A.position (min v A.duration) = A.position v := by
    simpa only [max_eq_right hv] using A.position_clampedTime v
  have hmono := min_le_min_right A.duration htu
  have h := A.euler_defect (hmem t ht) (hmem u (ht.trans htu)) hmono
  have hactive : A.activeStep step n ≤ step := by
    change min u A.duration - min t A.duration ≤ step
    obtain htd | hdt := le_total t A.duration
    · rw [min_eq_left htd]
      have h := min_le_left u A.duration
      linarith only [hu_eq, h]
    · rw [min_eq_right hdt, min_eq_right (hdt.trans htu), sub_self]
      exact hstep.le
  rw [hpos t ht, hpos u (ht.trans htu)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hmono) hactive 2)
    A.eulerConstant_nonneg)

end RateBand

end QG.Scalar.Microscopic.MainMassFlight
