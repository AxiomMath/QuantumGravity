import QG.Scalar.BlackHoles.Records.Histories.PoweredClockDepletion
import QG.Scalar.BlackHoles.Records.Histories.GuidePositive
import QG.Scalar.BlackHoles.Records.Histories.ThermalPageFlow
import QG.Scalar.BlackHoles.Records.Histories.ThermalPredictable

/-! Installed powered mass through the compact thermal interval. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.RecordTape Witness
open ScalarModel.BH.Driven (Mesh Smooth Schedule Path prior massLevel gap τ₀ Lw loadTime
  portTime retTime probabilityOf)
open Canonical.BH.Driven

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}
variable (V : Run Q r) (a : Smooth Q.route)
variable {U : Canonical.BH.GeometryRead B i R} (k : Debit (d := d) U)

private theorem preterminal_radius_pos (hfirst : R ≥ A.first) : 0 < R :=
  (zero_lt_one.trans A.floor).trans_le hfirst

private theorem preterminal_period_pos (d : Mesh) : 0 < τ₀ d := by
  have hδ := d.positive.2.1
  have hv := d.positive.2.2.2.2.1.1
  unfold τ₀
  positivity

/-- Sharp installed stored mass at the given actual prefix. -/
def poweredSharpPrefixMass (m : ℕ) : ℝ :=
  massLevel d R Q.start - ∑ l : Q.timing.Port, if l.val < m then barePay V l else 0

/-- Sharp installed stored mass at a physical contact date. -/
def poweredSharpDateMass (u : ℝ) : ℝ :=
  massLevel d R Q.start - ∑ l : Q.timing.Port, if Q.timing.date l ≤ u then barePay V l else 0

/-- The comparison charges the full occupied price cap once, uniformly in the prefix. -/
theorem poweredSharpPrefixMass_clock_error (W : Canonical.GuideOffset.Window Q.radiation ε)
    (D : Channel Letters Q.tape.H) (hD : offsetAverage V.inverse Q.dial D.pull)
    {e cap : ℝ} (he : ErrorLE V.read.record.pull D.pull e) (hcap : 0 < cap)
    (hstart : massLevel d R Q.start ≤ cap)
    (hinstalled : ∀ s : Q.tape.String,
      ((stateAt (0 : Fin 3)).read (V.read.record.pull (diag s))).re ≠ 0 →
      (∑ l, payment Q l s) ≤ cap)
    {m : ℕ} (hm : m ≤ Q.timing.slots * Q.timing.rounds) :
    |poweredSharpPrefixMass V m - ∑ π, poweredClockPathWeight Q r π *
        massLevel d R (prior Q.timing π m)| ≤ cap * e := by
  let g : Q.timing.Port → ℝ := fun l => if l.val < m then 1 else 0
  have hweight (l : Q.timing.Port) : |g l| ≤ 1 := by
    by_cases hl : l.val < m <;> simp [g, hl]
  have hpay := weightedPayment_history_error_of_total_price V W D hD he hcap
    zero_lt_one hstart hinstalled g hweight
  have hbalance := poweredClockPrefix_balance Q r hm
  have heq (l : Q.timing.Port) : g l * barePay V l =
      if l.val < m then barePay V l else 0 := by
    by_cases hl : l.val < m <;> simp [g, hl]
  rw [one_mul] at hpay
  simp only [heq] at hpay
  change |(∑ l, if l.val < m then barePay V l else 0) -
      weightedHistoryPayment Q r (fun l => if l.val < m then 1 else 0)| ≤ _ at hpay
  rw [poweredSharpPrefixMass, show massLevel d R Q.start -
      (∑ l, if l.val < m then barePay V l else 0) -
      (∑ π, poweredClockPathWeight Q r π * massLevel d R (prior Q.timing π m)) =
      weightedHistoryPayment Q r (fun l => if l.val < m then 1 else 0) -
      (∑ l, if l.val < m then barePay V l else 0) by linarith only [hbalance],
    abs_sub_comm]
  exact hpay

/-- Large deviations over a single horizon control all earlier sharp prefixes
on the same clock-averaged draw. -/
theorem poweredClockPrefix_mass_window (Q : Plan M A i h d ε C δ) (r : Q.Settings)
    {n m : ℕ} (hm : m ≤ n) {x q : ℝ} (hwindow : 0 ≤ x)
    (hdate : thermalPrefixDate Q.timing n ≤ Q.timing.endDate)
    (hbad : poweredClockPathEvent Q r
      (fun π => ∃ j ≤ n, x <
        |massLevel d R (prior Q.timing π j) / R - Q.timing.flow (thermalPrefixDate Q.timing j)|) ≤ q) :
    |(∑ π, poweredClockPathWeight Q r π * massLevel d R (prior Q.timing π m)) / R -
      Q.timing.flow (thermalPrefixDate Q.timing m)| ≤ x + massLevel d R Q.start / R * q := by
  have hR : 0 < R := preterminal_radius_pos h
  let T := Q.timing.flow (thermalPrefixDate Q.timing m)
  let L := massLevel d R Q.start / R
  let g (π : Path Q.timing) := massLevel d R (prior Q.timing π m) / R
  let E (π : Path Q.timing) := ∃ j ≤ n, x <
    |massLevel d R (prior Q.timing π j) / R - Q.timing.flow (thermalPrefixDate Q.timing j)|
  have hg (π : Path Q.timing) : g π ∈ Icc 0 L := by
    have hgap := div_nonneg d.positive.2.1.le hR.le
    exact ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) hgap) hR.le,
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.sub_le _ _)) hgap) hR.le⟩
  have hT' := scheduleFlow_mem_massInterval Q.timing (le_refl (a := L))
    (thermalPrefixDate_mem Q.timing hR hm hdate)
  have hT : T ∈ Icc 0 L := ⟨d.positive.2.2.2.1.1.le.trans hT'.1, hT'.2⟩
  have hL : 0 ≤ L := hT.1.trans hT.2
  have hpoint (π : Path Q.timing) : |g π - T| ≤ x + if E π then L else 0 := by
    by_cases hπ : E π
    · rw [ite_eq_left hπ]
      have hb : |g π - T| ≤ L :=
        abs_le.mpr ⟨by linarith only [(hg π).1, hT.2], by linarith only [(hg π).2, hT.1]⟩
      exact hb.trans (le_add_of_nonneg_left hwindow)
    · rw [ite_eq_right hπ, add_zero]
      exact le_of_not_gt (fun hb => hπ ⟨m, hm, hb⟩)
  have hsum : (∑ π, poweredClockPathWeight Q r π * (if E π then L else 0)) =
      L * poweredClockPathEvent Q r E := by
    rw [poweredClockPathEvent, Finset.mul_sum]
    exact Finset.sum_congr rfl fun π _ => by by_cases hπ : E π <;> simp [hπ, mul_comm]
  calc
    _ = |∑ π, poweredClockPathWeight Q r π * (g π - T)| := by
      dsimp only [g, T]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← mul_div_assoc, poweredClockPathWeight_sum, one_mul, Finset.sum_div]
    _ ≤ ∑ π, poweredClockPathWeight Q r π * |g π - T| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      simp only [abs_mul, abs_of_nonneg (poweredClockPathWeight_nonneg Q r _)]
    _ ≤ ∑ π, poweredClockPathWeight Q r π * (x + if E π then L else 0) :=
      Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (hpoint π)
        (poweredClockPathWeight_nonneg Q r π)
    _ ≤ _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, poweredClockPathWeight_sum,
        one_mul, hsum]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hbad hL) _

private theorem preterminal_guide_nonneg (l : Q.timing.Port) (v : ℝ) :
    0 ≤ windowedGuide a l v :=
  mul_nonneg (sq_nonneg _) (a.edges.2.2.1 _).1

theorem poweredGuide_fraction_mem_Icc (l : Q.timing.Port) (u : ℝ) :
    fraction (Q := Q) a l u ∈ Icc 0 1 := by
  have hR := preterminal_radius_pos h
  let I := ∫ v, windowedGuide a l v
  have hI : 0 ≤ I := integral_nonneg (preterminal_guide_nonneg a l)
  have heq : fraction (Q := Q) a l u =
      (∫ v in Iic (u - retTime Q.timing l), windowedGuide a l v) / I := by
    change (∫ v in Iic (u - retTime Q.timing l), windowedGuide a l v / I) = _
    rw [integral_div]
  rw [heq]
  refine ⟨div_nonneg (setIntegral_nonneg measurableSet_Iic fun v _ => preterminal_guide_nonneg a l v)
    hI, ?_⟩
  rcases hI.eq_or_lt with hIz | hIp
  · rw [← hIz, div_zero]
    exact zero_le_one
  · apply (div_le_iff₀ hIp).mpr
    rw [one_mul]
    exact setIntegral_le_integral (windowedGuide_integrable a l hR)
      (ae_of_all _ (preterminal_guide_nonneg a l))

theorem poweredGuide_fraction_zero_before (l : Q.timing.Port) {u : ℝ}
    (hu : u < Q.timing.date l + 2 * Lw d R) : fraction (Q := Q) a l u = 0 := by
  have hR := preterminal_radius_pos h
  unfold fraction
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro v hv
  have hv' : v ≤ u - retTime Q.timing l := hv
  have hzero : windowedGuide a l v = 0 := by
    by_contra hne
    have hlow := (windowedGuide_tsupport a l hR (subset_closure hne)).1
    unfold retTime portTime at hv'
    linarith only [hlow, hv', hu]
  change windowedGuide a l v / (∫ s, windowedGuide a l s) = 0
  rw [hzero, zero_div]

theorem poweredGuide_fraction_one_after (l : Q.timing.Port)
    (hnorm : 0 < ∫ s, windowedGuide a l s) {u : ℝ}
    (hu : Q.timing.date l + 4 * Lw d R ≤ u) : fraction (Q := Q) a l u = 1 := by
  have hR := preterminal_radius_pos h
  have hz (v : ℝ) (hv : v ∉ Iic (u - retTime Q.timing l)) : K (Q := Q) a l v = 0 := by
    have hz' : windowedGuide a l v = 0 := by
      by_contra hne
      have hhigh := (windowedGuide_tsupport a l hR (subset_closure hne)).2
      apply hv
      change v ≤ u - retTime Q.timing l
      unfold retTime portTime
      linarith only [hhigh, hu]
    change windowedGuide a l v / (∫ s, windowedGuide a l s) = 0
    rw [hz', zero_div]
  rw [fraction, setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  change (∫ v, windowedGuide a l v / (∫ s, windowedGuide a l s)) = 1
  rw [integral_div, div_self hnorm.ne']

/-- The actual smoothed stored mass lies between the two sharp reads that
bracket the supported guide fractions. -/
theorem poweredStoredMass_sharp_sandwich
    (hnorm : ∀ l : Q.timing.Port, 0 < ∫ s, windowedGuide a l s) (u : ℝ) :
    poweredSharpDateMass V (u - 2 * Lw d R) ≤ storedMass V a u ∧
      storedMass V a u ≤ poweredSharpDateMass V (u - 4 * Lw d R) := by
  rw [poweredSharpDateMass, poweredSharpDateMass, storedMass]
  constructor <;> apply sub_le_sub_left <;> apply Finset.sum_le_sum
  · intro l _
    by_cases hl : Q.timing.date l ≤ u - 2 * Lw d R
    · rw [ite_eq_left hl]
      exact mul_le_of_le_one_right (powered_barePay_nonneg V l)
        (poweredGuide_fraction_mem_Icc a l u).2
    · rw [ite_eq_right hl, poweredGuide_fraction_zero_before a l (by linarith only [lt_of_not_ge hl]),
        mul_zero]
  · intro l _
    by_cases hl : Q.timing.date l ≤ u - 4 * Lw d R
    · rw [ite_eq_left hl,
        poweredGuide_fraction_one_after a l (hnorm l) (by linarith only [hl]), mul_one]
    · rw [ite_eq_right hl]
      exact mul_nonneg (powered_barePay_nonneg V l) (poweredGuide_fraction_mem_Icc a l u).1


section Calendar

variable {s₀ : ℕ} (t : Schedule F d R s₀)

/-- The sharp date has the fixed contact offset and clamps at the initial
empty prefix when a shifted date precedes the first contact. -/
def poweredDatePrefix (u : ℝ) : ℕ :=
  ⌊(max 120 ((u - 3) / R ^ 3) - 120) / thermalSlotStep t⌋₊

private theorem preterminal_slot_pos (hR : 0 < R) : 0 < thermalSlotStep t :=
  div_pos (div_pos (preterminal_period_pos d) (sq_pos_of_pos hR)) (Nat.cast_pos.mpr t.nonempty)

theorem poweredDatePrefix_port_iff (hR : 0 < R) (l : t.Port) (u : ℝ) :
    t.date l ≤ u ↔ l.val < poweredDatePrefix t u := by
  let z := (u - 3) / R ^ 3
  have hR₃ := pow_pos hR 3
  have hstep := preterminal_slot_pos t hR
  have hport : t.date l = 3 + thermalPrefixDate t (l.val + 1) * R ^ 3 := by
    rw [thermalPrefixDate_port t hR, loadTime]
    ring
  have hl : 120 < thermalPrefixDate t (l.val + 1) := by
    rw [thermalPrefixDate_eq_slotStep]
    exact lt_add_of_pos_right _ (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos l.val)) hstep)
  have hfloor : ((l.val + 1 : ℕ) ≤ poweredDatePrefix t u) ↔
      thermalPrefixDate t (l.val + 1) ≤ max 120 z := by
    rw [poweredDatePrefix, Nat.le_floor_iff (div_nonneg
      (sub_nonneg.mpr (le_max_left _ _)) hstep.le), le_div_iff₀ hstep,
      thermalPrefixDate_eq_slotStep]
    constructor <;> intro he <;> linarith only [he]
  rw [← Nat.succ_le_iff, hfloor, hport]
  constructor
  · intro hh
    have he : thermalPrefixDate t (l.val + 1) ≤ z :=
      (le_div_iff₀ hR₃).mpr (by linarith only [hh])
    exact he.trans (le_max_right _ _)
  · intro hh
    have he : thermalPrefixDate t (l.val + 1) ≤ z := by
      rcases le_total z 120 with hz | hz
      · rw [max_eq_left hz] at hh
        exact (not_le_of_gt hl hh).elim
      · rwa [max_eq_right hz] at hh
    have he' := (le_div_iff₀ hR₃).mp he
    linarith only [he']

/-- The floor calendar gives the exact sharp prefix and its one-slot error,
also for shifted dates in the initial interval. -/
theorem poweredDatePrefix_bounds (hR : 0 < R) {u Y : ℝ}
    (hY : Y ∈ Icc 120 t.endDate) (hu : (u - 3) / R ^ 3 ≤ Y) :
    let z := max 120 ((u - 3) / R ^ 3)
    let m := poweredDatePrefix t u
    m ≤ t.slots * t.rounds ∧ thermalPrefixDate t m ∈ Icc 120 Y ∧
      thermalPrefixDate t m ≤ z ∧ z - thermalPrefixDate t m < thermalSlotStep t := by
  intro z m
  have hstep := preterminal_slot_pos t hR
  have hz : 120 ≤ z := le_max_left _ _
  have hzY : z ≤ Y := max_le hY.1 hu
  have hf₁ := (le_div_iff₀ hstep).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hz) hstep.le))
  have hf₂ := (div_lt_iff₀ hstep).mp (Nat.lt_floor_add_one ((z - 120) / thermalSlotStep t))
  change (m : ℝ) * thermalSlotStep t ≤ z - 120 at hf₁
  change z - 120 < ((m : ℝ) + 1) * thermalSlotStep t at hf₂
  have hmz : thermalPrefixDate t m ≤ z := by
    rw [thermalPrefixDate_eq_slotStep]
    linarith only [hf₁]
  have hmY := hmz.trans hzY
  have hmlive := hmY.trans hY.2
  have hmtot := ((thermalPrefixDate_le_endDate_iff t hR m).mp hmlive).trans
    (thermalFinalPrefix_le_total t hR)
  refine ⟨hmtot, ⟨(thermalPrefixDate_mem t hR le_rfl hmlive).1, hmY⟩, hmz, ?_⟩
  rw [thermalPrefixDate_eq_slotStep]
  linarith only [hf₂, show ((m : ℝ) + 1) * thermalSlotStep t =
    (m : ℝ) * thermalSlotStep t + thermalSlotStep t by ring]

theorem poweredDatePrefix_slot_le (hR : 0 < R) : thermalSlotStep t ≤ τ₀ d / R ^ 2 := by
  apply div_le_of_le_mul₀ (Nat.cast_nonneg _) (by positivity [preterminal_period_pos d])
  exact le_mul_of_one_le_right (by positivity [preterminal_period_pos d])
    (by exact_mod_cast t.nonempty)

end Calendar

theorem poweredSharpDateMass_eq_prefix (u : ℝ) :
    poweredSharpDateMass V u = poweredSharpPrefixMass V (poweredDatePrefix Q.timing u) := by
  simp only [poweredSharpDateMass, poweredSharpPrefixMass,
    poweredDatePrefix_port_iff Q.timing (preterminal_radius_pos h)]

private theorem preterminal_horizon_size {s₀ : ℕ} (t : Schedule F d R s₀)
    (hR : 1 ≤ R) {B₀ : ℝ} (hround : (t.rounds : ℝ) ≤ B₀ * R ^ 2)
    {n : ℕ} (hn : n ≤ t.slots * t.rounds) :
    (n : ℝ) + 1 ≤ ((d.list.card : ℝ) / d.δ * B₀ + 1) * R ^ 4 := by
  have hR₀ := zero_lt_one.trans_le hR
  have hδ := d.positive.2.1
  have hlog : Real.log R ≤ R := (Real.log_le_sub_one_of_pos hR₀).trans (by linarith)
  have hj : (ScalarModel.BH.Driven.jMax d R : ℝ) ≤ R ^ 2 / d.δ :=
    (Nat.floor_le (by positivity)).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Real.log_nonneg hR) hlog 2) hδ.le)
  have hs : (t.slots : ℝ) ≤ (d.list.card : ℝ) / d.δ * R ^ 2 := by
    rw [thermalSlots_card t, Nat.cast_mul]
    calc
      _ ≤ (d.list.card : ℝ) * (R ^ 2 / d.δ) :=
        mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _)
      _ = _ := by ring
  have hn' : (n : ℝ) ≤ (t.slots : ℝ) * t.rounds := by exact_mod_cast hn
  calc
    _ ≤ ((d.list.card : ℝ) / d.δ * R ^ 2) * (B₀ * R ^ 2) + R ^ 4 :=
      add_le_add (hn'.trans (mul_le_mul hs hround (Nat.cast_nonneg _) (by positivity)))
        (one_le_pow₀ hR)
    _ = _ := by ring

/-- At a fixed mesh, the full numerical history assigns arbitrarily small
weight to a single simultaneous compact-prefix fluctuation event. -/
theorem preterminalMass_bad_event_exp_eventually {x₀ x₁ M₀ B₀ xₘ : ℝ}
    (hx₀ : 0 < x₀) (hx₁ : x₀ < x₁) (hM₀ : d.θ ≤ M₀) (hB₀ : 0 < B₀)
    (hxₘ : 0 < xₘ) :
    ∃ K κ : ℝ, 0 ≤ K ∧ 0 < κ ∧ ∀ᶠ R : ℝ in atTop,
      ∀ {s₀ : ℕ} (t : Schedule F d R s₀), massLevel d R s₀ / R ≤ M₀ →
        (t.rounds : ℝ) ≤ B₀ * R ^ 2 → ∀ {n : ℕ}, n ≤ t.slots * t.rounds →
          thermalPrefixDate t n ≤ t.endDate → x₁ ≤ t.flow (thermalPrefixDate t n) →
          pathEventWeight t (fun π => ∃ j ≤ n, xₘ <
            |massLevel d R (prior t π j) / R - t.flow (thermalPrefixDate t j)|) ≤ K * (R ^ 4 * Real.exp (-(κ * R ^ 2))) := by
  obtain ⟨c₀, W, K, ηmax, hc, _hW, hK, hηmax, htrack⟩ :=
    thermalMassWindow_allPrefixes_uniform (F := F) hx₀ hx₁ hM₀ hB₀
  let L := Real.exp W
  let η := min ηmax (xₘ / (2 * B₀ * L))
  let P := (d.list.card : ℝ) / d.δ * B₀ + 1
  let κ := η ^ 2 * B₀ / (4 * K)
  have hL : 0 < L := Real.exp_pos _
  have hη : 0 < η := lt_min hηmax (by positivity)
  have hη' : η ≤ ηmax := min_le_left _ _
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hηrad : η * B₀ * L ≤ xₘ / 2 := by
    have hb : η ≤ xₘ / (2 * B₀ * L) := min_le_right _ _
    have he := (le_div_iff₀ (show 0 < 2 * B₀ * L by positivity)).mp hb
    nlinarith only [he]
  have hradius : Tendsto (fun R : ℝ => c₀ * L / R ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  have hδ := d.positive.2.1
  refine ⟨2 * P, κ, by dsimp only [P]; positivity, hκ, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), htrack,
    hradius.eventually (gt_mem_nhds (half_pos hxₘ))]
    with R hR htrackR hrad
  intro s₀ t hstart hround n hn hdate hx
  have hR₀ := zero_lt_one.trans_le hR
  have hR₂ := sq_pos_of_pos hR₀
  let radius := (η * (B₀ * R ^ 2) + c₀) * L
  have hrad' : radius ≤ xₘ * R ^ 2 := by
    have ha := (div_lt_iff₀ hR₂).mp hrad
    have hb := mul_le_mul_of_nonneg_right hηrad hR₂.le
    dsimp only [radius]
    nlinarith only [ha, hb]
  refine ((pathEventWeight_mono t hR₀ ?_).trans
    (htrackR t hstart hround hn hdate hx hη.le hη')).trans ?_
  · intro π _ hπ
    obtain ⟨j, hj, hbad⟩ := hπ
    refine ⟨⟨j, Nat.lt_succ_of_le hj⟩, Or.inr ?_⟩
    rw [massLevel_sub_thermalReference t hR₀, abs_div, abs_of_pos hR₂] at hbad
    exact hrad'.trans_lt ((lt_div_iff₀ hR₂).mp hbad)
  · have heq : η ^ 2 * (B₀ * R ^ 2) / (4 * K) = κ * R ^ 2 := by dsimp only [κ]; ring
    rw [heq]
    calc
      _ ≤ (P * R ^ 4) * (2 * Real.exp (-(κ * R ^ 2))) :=
        mul_le_mul_of_nonneg_right (preterminal_horizon_size t hR hround hn) (by positivity)
      _ = 2 * P * (R ^ 4 * Real.exp (-(κ * R ^ 2))) := by ring


/-- The same bad-path event is eventually below any fixed positive tolerance. -/
theorem preterminalMass_bad_event_eventually {x₀ x₁ M₀ B₀ xₘ tail : ℝ}
    (hx₀ : 0 < x₀) (hx₁ : x₀ < x₁) (hM₀ : d.θ ≤ M₀) (hB₀ : 0 < B₀)
    (hxₘ : 0 < xₘ) (htail : 0 < tail) :
    ∀ᶠ R : ℝ in atTop,
      ∀ {s₀ : ℕ} (t : Schedule F d R s₀), massLevel d R s₀ / R ≤ M₀ →
        (t.rounds : ℝ) ≤ B₀ * R ^ 2 → ∀ {n : ℕ}, n ≤ t.slots * t.rounds →
          thermalPrefixDate t n ≤ t.endDate → x₁ ≤ t.flow (thermalPrefixDate t n) →
          pathEventWeight t (fun π => ∃ j ≤ n, xₘ <
            |massLevel d R (prior t π j) / R - t.flow (thermalPrefixDate t j)|) ≤ tail := by
  obtain ⟨K, κ, _hK, hκ, htrack⟩ := preterminalMass_bad_event_exp_eventually (F := F)
    hx₀ hx₁ hM₀ hB₀ hxₘ
  have hlimit : Tendsto (fun R : ℝ => K * (R ^ 4 * Real.exp (-(κ * R ^ 2)))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 κ hκ).comp
      (tendsto_pow_atTop (by decide : 2 ≠ 0))
    have h' : Tendsto (fun R : ℝ => R ^ 4 * Real.exp (-(κ * R ^ 2))) atTop (𝓝 0) := by
      refine h.congr' (Eventually.of_forall fun R => ?_)
      dsimp only [Function.comp_apply]
      rw [show (2 : ℝ) = (↑(2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul, neg_mul]
    simpa only [mul_zero] using h'.const_mul K
  filter_upwards [htrack, hlimit.eventually (gt_mem_nhds htail)] with R htrackR htailR
  intro s₀ t hstart hround n hn hdate hx
  exact (htrackR t hstart hround hn hdate hx).trans htailR.le


section Calendar

variable {s₀ : ℕ} (t : Schedule F d R s₀)

/-- One compact horizon covers every shifted date used by the smoothing
sandwich, including those before the first contact. -/
theorem poweredShiftedDatePrefix_bounds (hR : 0 < R) {Y u s : ℝ}
    (hY : Y ∈ Icc 120 t.endDate) (hu : 120 ≤ u / R ^ 3) (huY : u / R ^ 3 ≤ Y)
    (hs : s ∈ Icc 0 (4 * Lw d R)) :
    let n := poweredDatePrefix t (Y * R ^ 3 + 3)
    let m := poweredDatePrefix t (u - s)
    m ≤ n ∧ thermalPrefixDate t m ∈ Icc 120 Y ∧
      |thermalPrefixDate t m - u / R ^ 3| ≤
        (3 + 4 * Lw d R) / R ^ 3 + τ₀ d / R ^ 2 := by
  intro n m
  have hR₃ := pow_pos hR 3
  have hstep := preterminal_slot_pos t hR
  have hupper : (u - s - 3) / R ^ 3 ≤ u / R ^ 3 :=
    div_le_div_of_nonneg_right (by linarith only [hs.1]) hR₃.le
  have hnformula : ((Y * R ^ 3 + 3 - 3) / R ^ 3) = Y := by
    rw [add_sub_cancel_right, mul_div_cancel_right₀ _ hR₃.ne']
  have hmn : m ≤ n := by
    unfold m n poweredDatePrefix
    rw [hnformula]
    exact Nat.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right
      (max_le_max le_rfl (hupper.trans huY)) _) hstep.le)
  obtain ⟨_, hmy, hbefore, hdiff⟩ :=
    poweredDatePrefix_bounds t hR hY (hupper.trans huY)
  let z := max 120 ((u - s - 3) / R ^ 3)
  have hzdate : z ≤ u / R ^ 3 := max_le hu hupper
  have hdist : u / R ^ 3 - z ≤ (3 + 4 * Lw d R) / R ^ 3 := by
    calc
      _ ≤ u / R ^ 3 - (u - s - 3) / R ^ 3 := sub_le_sub_left (le_max_right _ _) _
      _ = (3 + s) / R ^ 3 := by rw [← sub_div]; congr 1; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hs.2]) hR₃.le
  refine ⟨hmn, hmy, ?_⟩
  change thermalPrefixDate t m ≤ z at hbefore
  change z - thermalPrefixDate t m < thermalSlotStep t at hdiff
  rw [abs_of_nonpos (sub_nonpos.mpr (hbefore.trans hzdate)), neg_sub]
  linarith only [hdiff, hdist, poweredDatePrefix_slot_le t hR]

end Calendar

/-- The two installed sharp reads charge the same cap and the same event.
The debit is kept as an explicit contribution at the actual observation date. -/
theorem poweredMass_preterminal_of_clock_window
    (W : Canonical.GuideOffset.Window Q.radiation ε)
    (D : Channel Letters Q.tape.H) (hD : offsetAverage V.inverse Q.dial D.pull)
    {e cap Y xₘ q flowError dateError : ℝ}
    (he : ErrorLE V.read.record.pull D.pull e) (hcap : 0 < cap)
    (hstart : massLevel d R Q.start ≤ cap)
    (hinstalled : ∀ s : Q.tape.String,
      ((stateAt (0 : Fin 3)).read (V.read.record.pull (diag s))).re ≠ 0 →
      (∑ l, payment Q l s) ≤ cap)
    (hnorm : ∀ l : Q.timing.Port, 0 < ∫ s, windowedGuide a l s)
    (hY : Y ∈ Icc 120 Q.timing.endDate) (hxₘ : 0 ≤ xₘ)
    (hbad : poweredClockPathEvent Q r
      (fun π => ∃ j ≤ poweredDatePrefix Q.timing (Y * R ^ 3 + 3), xₘ <
        |massLevel d R (prior Q.timing π j) / R - Q.timing.flow (thermalPrefixDate Q.timing j)|) ≤ q)
    (hflow : ∀ y ∈ Icc 120 Y,
      |Q.timing.flow y - Canonical.BH.Page.z B.pair F i y| ≤ flowError)
    (hcalendar : ∀ y ∈ Icc 120 Y, ∀ v ∈ Icc 120 Y,
      |v - y| ≤ (3 + 4 * Lw d R) / R ^ 3 + τ₀ d / R ^ 2 →
      |Canonical.BH.Page.z B.pair F i v - Canonical.BH.Page.z B.pair F i y| ≤ dateError)
    {u : ℝ} (hu : loadTime R ≤ u) (huY : u / R ^ 3 ≤ Y) :
    |poweredMass V a k u / R - Canonical.BH.Page.z B.pair F i (u / R ^ 3)| ≤
      xₘ + massLevel d R Q.start / R * q + cap * e / R + flowError + dateError +
        |debit d k (u - loadTime R)| / R := by
  have hR := preterminal_radius_pos h
  have hR₃ := pow_pos hR 3
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  have hu₀ : 120 ≤ u / R ^ 3 := (le_div_iff₀ hR₃).mpr hu
  let n := poweredDatePrefix Q.timing (Y * R ^ 3 + 3)
  have hnarg : (Y * R ^ 3 + 3 - 3) / R ^ 3 ≤ Y := by
    rw [add_sub_cancel_right, mul_div_cancel_right₀ _ hR₃.ne']
  have hn := poweredDatePrefix_bounds Q.timing hR hY hnarg
  have hsharp (s : ℝ) (hs : s ∈ Icc 0 (4 * Lw d R)) :
      |poweredSharpDateMass V (u - s) / R - Canonical.BH.Page.z B.pair F i (u / R ^ 3)| ≤
        xₘ + massLevel d R Q.start / R * q + cap * e / R + flowError + dateError := by
    let m := poweredDatePrefix Q.timing (u - s)
    obtain ⟨hmn, hmdate, htime⟩ := poweredShiftedDatePrefix_bounds Q.timing hR hY hu₀ huY hs
    have hpath := poweredClockPrefix_mass_window Q r hmn hxₘ (hn.2.1.2.trans hY.2) hbad
    have hpay := poweredSharpPrefixMass_clock_error V W D hD he hcap hstart hinstalled (hmn.trans hn.1)
    have hflow' := hflow (thermalPrefixDate Q.timing m) hmdate
    have hz := hcalendar _ ⟨hu₀, huY⟩ _ hmdate htime
    have hpayscale : |poweredSharpPrefixMass V m / R -
        (∑ π, poweredClockPathWeight Q r π * massLevel d R (prior Q.timing π m)) / R| ≤ cap * e / R := by
      rw [← sub_div, abs_div, abs_of_pos hR]
      exact div_le_div_of_nonneg_right hpay hR.le
    rw [poweredSharpDateMass_eq_prefix]
    exact (abs_sub_le _ _ _).trans ((add_le_add hpayscale
      ((abs_sub_le _ _ _).trans (add_le_add hpath
        ((abs_sub_le _ _ _).trans (add_le_add hflow' hz))))).trans_eq (by ring))
  have h₁ := abs_le.mp (hsharp (2 * Lw d R) ⟨by positivity, by linarith only [hL]⟩)
  have h₂ := abs_le.mp (hsharp (4 * Lw d R) ⟨by positivity, le_rfl⟩)
  obtain ⟨hlo, hhi⟩ := poweredStoredMass_sharp_sandwich V a hnorm u
  have hs : |storedMass V a u / R - Canonical.BH.Page.z B.pair F i (u / R ^ 3)| ≤
      xₘ + massLevel d R Q.start / R * q + cap * e / R + flowError + dateError := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith only [h₁.1, div_le_div_of_nonneg_right hlo hR.le]
    · linarith only [h₂.2, div_le_div_of_nonneg_right hhi hR.le]
  rw [poweredMass, sub_div, sub_right_comm]
  exact (abs_sub _ _).trans (add_le_add hs (by rw [abs_div, abs_of_pos hR]))

/-- A single Markov test on the history event can be intersected with the
other requirements on the same installed draw. -/
theorem poweredPreterminal_clock_good_probability (Q : Plan M A i h d ε C δ)
    {Y xₘ tail q : ℝ} (hq : 0 < q)
    (hbad : pathEventWeight Q.timing
      (fun π => ∃ j ≤ poweredDatePrefix Q.timing (Y * R ^ 3 + 3), xₘ <
        |massLevel d R (prior Q.timing π j) / R - Q.timing.flow (thermalPrefixDate Q.timing j)|) ≤ tail) :
    1 - tail / q ≤ probabilityOf (fun r => poweredClockPathEvent Q r
      (fun π => ∃ j ≤ poweredDatePrefix Q.timing (Y * R ^ 3 + 3), xₘ <
        |massLevel d R (prior Q.timing π j) / R - Q.timing.flow (thermalPrefixDate Q.timing j)|) ≤ q) :=
  (sub_le_sub_left (div_le_div_of_nonneg_right hbad hq.le) _).trans
    (poweredClockPathEvent_good_probability Q _ hq)


/-- The return ramp leaves a debit of at most the initial signed correction
plus six guide lengths times the initial slope. -/
theorem poweredDebit_abs_le (hR : 0 < R) {s : ℝ} (hs : 0 ≤ s) :
    |debit d k s| ≤ |debit₀ B d i R| + 6 * |-deriv U.ret (loadTime R)| * Lw d R := by
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  have hR₂ := sq_pos_of_pos hR
  have hψc : Continuous k.ψ := by
    have hc := (k.ramps.1.2.1 0).continuous
    have h' : Continuous (fun s : ℝ => 1 - (1 - k.ψ s)) :=
      (continuous_const (y := (1 : ℝ))).sub hc
    simpa only [sub_sub_cancel] using h'
  have hφc : Continuous k.φ := (k.ramps.2.1 0).continuous
  have hψ (v : ℝ) : k.ψ v ∈ Icc 0 1 := by
    have hlo := k.ramps.1.2.2.1 (min_le_left v 5)
    have hhi := k.ramps.1.2.2.1 (le_max_left v 6)
    rw [k.ramps.1.2.2.2.1 _ (min_le_right v 5)] at hlo
    rw [k.ramps.1.2.2.2.2 _ (le_max_right v 6)] at hhi
    exact ⟨by linarith only [hhi], by linarith only [hlo]⟩
  let Aψ := ∫ v in Ioi (0 : ℝ), k.ψ v
  have hψ_full (z : ℝ) (hz : 6 ≤ z) : (∫ v in (0 : ℝ)..z, k.ψ v) = Aψ := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    symm
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self ?_
    intro v hv
    have hvz : z < v := lt_of_not_ge (fun hvz => hv.2 ⟨hv.1, hvz⟩)
    have hc := k.ramps.1.2.2.2.2 v (hz.trans hvz.le)
    linarith only [hc]
  have hAψ : Aψ ∈ Icc 0 6 := by
    rw [← hψ_full 6 le_rfl]
    refine ⟨intervalIntegral.integral_nonneg (by norm_num) (fun v _ => (hψ v).1), ?_⟩
    calc
      _ ≤ ∫ _v in (0 : ℝ)..6, (1 : ℝ) :=
        intervalIntegral.integral_mono_on (by norm_num) (hψc.intervalIntegrable _ _)
          (intervalIntegrable_const) (fun v _ => (hψ v).2)
      _ = _ := by simp
  let Pψ := ∫ v in (0 : ℝ)..(s / Lw d R), k.ψ v
  have hPψ : Pψ ∈ Icc 0 Aψ := by
    have ht : 0 ≤ s / Lw d R := div_nonneg hs hL.le
    refine ⟨intervalIntegral.integral_nonneg ht (fun v _ => (hψ v).1), ?_⟩
    rcases le_total 6 (s / Lw d R) with he | he
    · exact (hψ_full _ he).le
    · rw [← hψ_full 6 le_rfl]
      exact intervalIntegral.integral_mono_interval le_rfl ht he (ae_of_all _ fun v => (hψ v).1)
        (hψc.intervalIntegrable _ _)
  let Pφ := ∫ v in (0 : ℝ)..(s / R ^ 2), k.φ v
  have hφ_full (z : ℝ) (hz : 1 ≤ z) : (∫ v in (0 : ℝ)..z, k.φ v) = 1 := by
    rw [intervalIntegral.integral_eq_integral_of_support_subset, k.ramps.2.2.2.1]
    intro v hv
    have hv' := k.ramps.2.2.2.2 (subset_closure hv)
    exact ⟨by linarith only [hv'.1], by linarith only [hv'.2, hz]⟩
  have hPφ : Pφ ∈ Icc 0 1 := by
    have ht : 0 ≤ s / R ^ 2 := div_nonneg hs hR₂.le
    refine ⟨intervalIntegral.integral_nonneg ht (fun v _ => k.ramps.2.2.1 v), ?_⟩
    rcases le_total 1 (s / R ^ 2) with he | he
    · exact (hφ_full _ he).le
    · rw [← hφ_full 1 le_rfl]
      exact intervalIntegral.integral_mono_interval le_rfl ht he
        (ae_of_all _ k.ramps.2.2.1) (hφc.intervalIntegrable _ _)
  have hprod : Aψ * Pφ ∈ Icc 0 Aψ :=
    ⟨mul_nonneg hAψ.1 hPφ.1, mul_le_of_le_one_right hAψ.1 hPφ.2⟩
  have hP : |Pψ - Aψ * Pφ| ≤ 6 :=
    (abs_le.mpr ⟨by linarith only [hPψ.1, hprod.2], by linarith only [hPψ.2, hprod.1]⟩).trans hAψ.2
  have hφ₁ : |1 - Pφ| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [hPφ.2], by linarith only [hPφ.1]⟩
  calc
    _ = |debit₀ B d i R * (1 - Pφ) +
        (-deriv U.ret (loadTime R)) * Lw d R * (Pψ - Aψ * Pφ)| := by
      congr 1
      dsimp only [debit, Pφ, Pψ, Aψ]
      ring
    _ ≤ |debit₀ B d i R * (1 - Pφ)| +
        |(-deriv U.ret (loadTime R)) * Lw d R * (Pψ - Aψ * Pφ)| := abs_add_le ..
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hL]
      calc
        _ ≤ |debit₀ B d i R| * 1 + (|-deriv U.ret (loadTime R)| * Lw d R) * 6 :=
          add_le_add (mul_le_mul_of_nonneg_left hφ₁ (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hP (mul_nonneg (abs_nonneg _) hL.le))
        _ = _ := by ring

/-- The physical shifts and the last-slot floor error vanish on the normalized
calendar. Uniform continuity gives a single modulus over the compact interval. -/
theorem poweredPreterminalCalendar_eventually (pair : Canonical.BH.Pair J) (F : Barrier)
    (i : Bool) (d : Mesh) (Y : ℝ) {err : ℝ} (herr : 0 < err) :
    ∀ᶠ R : ℝ in atTop, ∀ y ∈ Icc (120 : ℝ) Y, ∀ v ∈ Icc (120 : ℝ) Y,
      |v - y| ≤ (3 + 4 * Lw d R) / R ^ 3 + τ₀ d / R ^ 2 →
      |Canonical.BH.Page.z pair F i v - Canonical.BH.Page.z pair F i y| ≤ err := by
  have hc : Continuous (Canonical.BH.Page.z pair F i) := by
    unfold Canonical.BH.Page.z
    apply (Real.continuous_rpow_const (by norm_num)).comp
    fun_prop
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (hc.continuousOn :
    ContinuousOn (Canonical.BH.Page.z pair F i) (Icc (120 : ℝ) Y))
  obtain ⟨ζ, hζ, hmod⟩ := Metric.uniformContinuousOn_iff.mp huc err herr
  have hstep : Tendsto (fun R : ℝ => (3 : ℝ) / R ^ 3 + 4 / R + τ₀ d / R ^ 2) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun R : ℝ => (3 : ℝ) / R ^ 3) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
    have h₂ : Tendsto (fun R : ℝ => (4 : ℝ) / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h₃ : Tendsto (fun R : ℝ => τ₀ d / R ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
    simpa only [add_zero] using (h₁.add h₂).add h₃
  filter_upwards [eventually_ge_atTop (1 : ℝ), hstep.eventually (gt_mem_nhds hζ)]
    with R hR hstepR y hy v hv hdist
  have hr := zero_lt_one.trans_le hR
  have hL : Lw d R ≤ R ^ 2 := by
    have hζ' := d.positive.2.2.1.2
    unfold Lw
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hR (by push_cast; linarith only [hζ'])
  have hshift : (3 + 4 * Lw d R) / R ^ 3 + τ₀ d / R ^ 2 ≤
      3 / R ^ 3 + 4 / R + τ₀ d / R ^ 2 := by
    have haux := div_le_div_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_left hL (by norm_num : (0 : ℝ) ≤ 4)) 3)
      (pow_nonneg hr.le 3)
    refine (add_le_add_left haux _).trans_eq ?_
    field_simp [hr.ne']
  rw [← Real.dist_eq]
  exact (hmod v hv y hy (by rw [Real.dist_eq]; exact hdist.trans_lt (hshift.trans_lt hstepR))).le


private theorem preterminal_canonical_mass_pos (pair : Canonical.BH.Pair J) (F : Barrier)
    (i : Bool) {Y : ℝ} (hY : Y < Canonical.BH.extinction pair F i) :
    0 < Canonical.BH.Page.z pair F i Y := by
  have hα : 0 < 3 * alpha F := by positivity [QG.Scalar.Barriers.alpha_pos F]
  rw [Canonical.BH.extinction, lt_div_iff₀ hα] at hY
  have hrad : 0 < Canonical.BH.mf pair i ^ 3 - 3 * alpha F * Y := by linarith
  rw [Canonical.BH.Page.z, max_eq_left hrad.le]
  exact Real.rpow_pos_of_pos hrad _

private theorem preterminal_canonical_mass_antitone (pair : Canonical.BH.Pair J)
    (F : Barrier) (i : Bool) : Antitone (Canonical.BH.Page.z pair F i) := by
  have hα := QG.Scalar.Barriers.alpha_pos F
  intro u v huv
  unfold Canonical.BH.Page.z
  exact Real.rpow_le_rpow (le_max_right _ _)
    (max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_left huv (by positivity)) _) le_rfl)
    (by norm_num)

/-- Frozen compact preterminal control on a single draw. The physical channel
comparison and occupied price bound enter once. The initial debit and slope
supply the remaining ramp error; no monotonicity of that ramp is needed. -/
theorem poweredMass_frozen_uniform_preterminal
    (B : Canonical.BH.System w f J F) (i : Bool) (A : Canonical.BH.Occupation B)
    {Y err failure : ℝ} (hY : 120 ≤ Y) (hYref : Y < Canonical.BH.extinction B.pair F i)
    (herr : 0 < err) (hfailure : 0 < failure) :
    ∃ N : ℕ, ∀ lines : Finset ScalarModel.Null.ModeIndex, degreeLines N ⊆ lines →
      ∃ η > (0 : ℝ), ∀ (d : Mesh) {B₀ : ℝ}, 0 < B₀ →
        d.list = lines → d.δ < η → |d.rate - 4 * Real.pi| < η → |d.v - 1| < η → d.θ < η →
        ∀ᶠ R : ℝ in atTop, ∀ {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
          {h : R ≥ A.first} {ε C δ : ℝ} (Q : Plan M A i h d ε C δ),
          |Q.timing.flow 120 - Canonical.BH.Page.z B.pair F i 120| ≤ η →
          (Q.timing.rounds : ℝ) ≤ B₀ * R ^ 2 →
          ∃ Good : Q.Settings → Prop, 1 - failure ≤ probabilityOf Good ∧
            ∀ r, Good r → ∀ (V : Run Q r) (a : Smooth Q.route),
              (∀ s, 0 ≤ Q.route.g s) → 0 < Q.route.g 0 →
              ∀ {U : Canonical.BH.GeometryRead B i R} (k : Debit (d := d) U)
                (_W : Canonical.GuideOffset.Window Q.radiation ε)
                (D : Channel Letters Q.tape.H), offsetAverage V.inverse Q.dial D.pull →
                ∀ {e cap : ℝ}, ErrorLE V.read.record.pull D.pull e → 0 < cap →
                  massLevel d R Q.start ≤ cap →
                  (∀ s : Q.tape.String,
                    ((stateAt (0 : Fin 3)).read (V.read.record.pull (diag s))).re ≠ 0 →
                    (∑ l, payment Q l s) ≤ cap) →
                  cap * e / R ≤ err / 6 →
                  (|debit₀ B d i R| + 6 * |-deriv U.ret (loadTime R)| * Lw d R) / R ≤ err / 6 →
                  ∀ u ≥ loadTime R, u / R ^ 3 ≤ Y →
                    |poweredMass V a k u / R -
                      Canonical.BH.Page.z B.pair F i (u / R ^ 3)| ≤ err := by
  let M₀ := Canonical.BH.Page.z B.pair F i 120 + 1
  let x₁ := Canonical.BH.Page.z B.pair F i Y / 2
  let x₀ := x₁ / 2
  let ξ := min (err / 6) x₁
  let q := err / (6 * (M₀ + 1))
  have hM₀ : 1 ≤ M₀ := le_add_of_nonneg_left
    (show 0 ≤ Canonical.BH.Page.z B.pair F i 120 from Real.rpow_nonneg (le_max_right _ _) _)
  have hq : 0 < q := by dsimp only [q]; positivity
  have hqM : M₀ * q ≤ err / 6 := by
    have hqe : q * (6 * (M₀ + 1)) = err := by
      dsimp only [q]
      field_simp
    nlinarith only [hqe, hq.le]
  have hx₁ : 0 < x₁ := half_pos (preterminal_canonical_mass_pos B.pair F i hYref)
  have hx₀ : 0 < x₀ := half_pos hx₁
  have hxlt : x₀ < x₁ := half_lt_self hx₁
  have hξ : 0 < ξ := lt_min (by positivity) hx₁
  obtain ⟨N, hN⟩ := thermalPageFlow_frozen_profile B.pair F i hY hYref hξ
  refine ⟨N, fun lines hlines => ?_⟩
  obtain ⟨η, hη, hdet⟩ := hN lines hlines
  refine ⟨min η 1, lt_min hη zero_lt_one, fun d B₀ hB₀ hlines hδ hr hv hθ => ?_⟩
  have hη₁ : min η 1 ≤ η := min_le_left _ _
  have hη₂ : min η 1 ≤ 1 := min_le_right _ _
  have hθM : d.θ ≤ M₀ := hθ.le.trans (hη₂.trans hM₀)
  have hpath := preterminalMass_bad_event_eventually (F := F) hx₀ hxlt hθM hB₀
    (show 0 < err / 6 by positivity) (mul_pos hfailure hq)
  have hcal := poweredPreterminalCalendar_eventually B.pair F i d Y (show 0 < err / 6 by positivity)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hpath, hcal] with R hR hpathR hcalR
  intro b p M hh ε C δ Q hinit hround
  let Z := Canonical.BH.Page.z B.pair F i
  let n := poweredDatePrefix Q.timing (Y * R ^ 3 + 3)
  let E (π : Path Q.timing) := ∃ j ≤ n, err / 6 <
      |massLevel d R (prior Q.timing π j) / R - Q.timing.flow (thermalPrefixDate Q.timing j)|
  have hstart : massLevel d R Q.start / R ≤ M₀ := by
    rw [← Q.timing.solution.2.1]
    have hi := (abs_le.mp hinit).2.trans hη₂
    dsimp only [M₀]
    linarith only [hi]
  have hflow := hdet Q.timing (Canonical.BH.Page.h B.pair F i 120) hlines
    (hδ.trans_le hη₁) (hr.trans_le hη₁) (hv.trans_le hη₁) (hθ.trans_le hη₁)
    (hinit.trans hη₁) (by simpa only [sub_self, abs_zero] using hη.le)
  have hY' := (hflow Y ⟨hY, le_rfl⟩).1
  have hR₃ := pow_pos hR 3
  have hnarg : (Y * R ^ 3 + 3 - 3) / R ^ 3 ≤ Y := by
    rw [add_sub_cancel_right, mul_div_cancel_right₀ _ hR₃.ne']
  have hn := poweredDatePrefix_bounds Q.timing hR hY' hnarg
  have hnx : x₁ ≤ Q.timing.flow (thermalPrefixDate Q.timing n) := by
    have hz := preterminal_canonical_mass_antitone B.pair F i hn.2.1.2
    have hf := (abs_lt.mp (hflow (thermalPrefixDate Q.timing n) hn.2.1).2.1).1
    have hξ₁ : ξ ≤ x₁ := min_le_right _ _
    dsimp only [x₁] at hξ₁ ⊢
    linarith only [hz, hf, hξ₁]
  have hbad := hpathR Q.timing hstart hround hn.1 (hn.2.1.2.trans hY'.2) hnx
  refine ⟨fun r => poweredClockPathEvent Q r E ≤ q, ?_, ?_⟩
  · have hgood := poweredPreterminal_clock_good_probability Q hq hbad
    rwa [mul_div_cancel_right₀ _ hq.ne'] at hgood
  · intro r hgood V a hg hg₀ U k W D hD e cap he hcap hcap₀ hinstalled hpay hdebit u hu huY
    have hnorm (l : Q.timing.Port) := windowedGuide_integral_pos a l hR hg hg₀
    have hflowerr (y : ℝ) (hy : y ∈ Icc 120 Y) : |Q.timing.flow y - Z y| ≤ err / 6 :=
      (hflow y hy).2.1.le.trans (min_le_left _ _)
    have hmass := poweredMass_preterminal_of_clock_window V a k W D hD he hcap hcap₀ hinstalled
      hnorm hY' (by positivity) hgood hflowerr hcalR hu huY
    have hdebit' := (div_le_div_of_nonneg_right
      (poweredDebit_abs_le k hR (sub_nonneg.mpr hu)) hR.le).trans hdebit
    have hbad' := (mul_le_mul_of_nonneg_right hstart hq.le).trans hqM
    linarith only [hmass, hbad', hpay, hdebit']

end QG.Scalar.Records
