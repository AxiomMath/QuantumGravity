import QG.Scalar.BlackHoles.Records.Memory.PhysicalCentralPostLiveEvent
import QG.Scalar.BlackHoles.Records.Histories.ThermalPeakCalibration

/-! Live comparison and terminal anchor dates on the actual receive calendar. -/

noncomputable section
open Filter Set
open scoped Classical ComplexOrder InnerProductSpace Matrix Topology

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

theorem centralRoute_mass_nonneg {s₀ : ℕ} {t : Schedule F d R s₀} (L : Route t)
    (hR : 0 < R) (q : ℝ) : 0 ≤ L.m q := by
  rw [L.smooth]
  exact ((delayedMean_properties (meanEnergy_antitone t hR)
    (fun y => (meanEnergy_bounds t hR y).1) (fun y => (meanEnergy_bounds t hR y).2)
    L.kernel).2.2 q).1

/-- The actual receive date of a nonempty prefix is available on every
installed run of the plan. The plan, rather than the draw, sets that date. -/
theorem run_centralLive_receive (V : Run Q r) (hR : 0 < R) (u : Q.timing.Port)
    (hdate : 120 ≤ thermalPrefixDate Q.timing (u.val + 1)) :
    Q.route.recv u / R ^ 3 ∈ Icc 120 V.read.last ∧
      measuredPrefixLength Q.route (Q.route.recv u / R ^ 3) = u.val + 1 := by
  have hpre := (route_receive_bound Q.route hR (centralRoute_mass_nonneg Q.route hR) u).1
  have hshift := measuredPrefixDate_recv Q.route hR u
  rw [measuredPrefixLength_recv Q.route hR u] at hshift
  have hrecv : thermalPrefixDate Q.timing (u.val + 1) ≤ Q.route.recv u / R ^ 3 := by
    rw [← sub_nonneg, hshift]
    apply div_nonneg _ (pow_nonneg hR.le _)
    unfold portTime at hpre
    have hL : 0 < Lw d R := Real.rpow_pos_of_pos hR _
    linarith only [hpre, hL]
  have hstop : Q.route.recv u ≤ V.engine.stop :=
    (V.commands.timing u).2.2.2.2.2.trans
      (V.commands.reset.inside.le.trans V.commands.final.2)
  refine ⟨⟨hdate.trans hrecv, ?_⟩, measuredPrefixLength_recv Q.route hR u⟩
  rw [V.sameEnd]
  exact div_le_div_of_nonneg_right hstop (pow_nonneg hR.le _)

/-- Round down a fixed interior date and use the final live prefix as
the late anchor. The final live mass is uniformly within any fixed
positive margin of the terminal thermal mass. -/
theorem eventually_centralLive_calendar {M₀ Y z gap dateTol : ℝ}
    (hM : d.θ ≤ M₀) (hz : 120 < z) (hY : z < Y)
    (hgap : 0 < gap) (hdateTol : 0 < dateTol) :
    ∀ᶠ R : ℝ in atTop, 0 < R ∧
      ∀ {s₀ : ℕ} (t : Schedule F d R s₀),
        massLevel d R s₀ / R ≤ M₀ → Y ≤ t.endDate →
        let n := t.slots * thermalReleasedRound d R z
        let k := thermalFinalPrefix t
        0 < n ∧ n < k ∧ k ≤ t.slots * t.rounds ∧
          120 ≤ thermalPrefixDate t n ∧
          thermalPrefixDate t k ≤ t.endDate ∧
          |thermalPrefixDate t n - z| < dateTol ∧
          d.θ ≤ t.flow (thermalPrefixDate t k) ∧
          t.flow (thermalPrefixDate t k) ≤ d.θ + gap := by
  obtain ⟨K, _, hflow⟩ := thermalFinalPrefix_flow_uniform d F hM
  have hdecay (a : ℝ) : Tendsto (fun R : ℝ => a / R ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (hdecay (τ₀ d)).eventually_lt_const (sub_pos.mpr hz),
    (hdecay (τ₀ d)).eventually_lt_const (sub_pos.mpr hY),
    (hdecay (τ₀ d)).eventually_lt_const hdateTol,
    (hdecay K).eventually_lt_const hgap] with R hR hfirst hlast hclose hmass
  refine ⟨hR, fun {_} t hstart hend => ?_⟩
  let n := t.slots * thermalReleasedRound d R z
  let k := thermalFinalPrefix t
  obtain ⟨_, hnDate, hnBefore, hnClose⟩ :=
    thermalReleasedRound_bounds t hR ⟨hz.le, hY.le.trans hend⟩
  have hn₀ : 0 < n := by
    by_contra! hz₀
    have hz' : n = 0 := Nat.eq_zero_of_le_zero hz₀
    change z - thermalPrefixDate t n < τ₀ d / R ^ 2 at hnClose
    rw [hz', thermalPrefixDate_eq_slotStep t 0] at hnClose
    norm_num at hnClose
    linarith only [hnClose, hfirst]
  have hstep : 0 ≤ thermalSlotStep t := by
    unfold thermalSlotStep τ₀
    have hδ := d.positive.2.1
    have hv := d.positive.2.2.2.2.1.1
    positivity
  have hstep' : thermalSlotStep t ≤ τ₀ d / R ^ 2 := by
    have hΔ : 0 ≤ τ₀ d / R ^ 2 := by
      unfold τ₀
      have hδ := d.positive.2.1
      have hv := d.positive.2.2.2.2.1.1
      positivity
    unfold thermalSlotStep
    exact div_le_self hΔ (by exact_mod_cast t.nonempty)
  have hnDate₀ : 120 ≤ thermalPrefixDate t n := by
    rw [thermalPrefixDate_eq_slotStep]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hstep)
  have hnStep : thermalPrefixDate t (n + 1) = thermalPrefixDate t n + thermalSlotStep t := by
    rw [thermalPrefixDate_eq_slotStep, thermalPrefixDate_eq_slotStep, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_assoc]
  have hnk : n < k := by
    apply (thermalPrefixDate_le_endDate_iff t hR _).mp
    rw [hnStep]
    exact (add_le_add (sub_nonneg.mp hnBefore) hstep').trans
      ((by linarith only [hlast] : z + τ₀ d / R ^ 2 ≤ Y).trans hend)
  have hkDate := (thermalPrefixDate_le_endDate_iff t hR k).mpr le_rfl
  have hθ := hflow t hR hstart
  refine ⟨hn₀, hnk, thermalFinalPrefix_le_total t hR, hnDate₀, hkDate, ?_, ?_, ?_⟩
  · rw [abs_sub_comm, abs_of_nonneg hnBefore]
    exact hnClose.trans hclose
  · exact sub_nonneg.mp hθ.1
  · linarith only [hθ.2, hmass]

/-- Before the last port, the two adjacent receive dates control the
difference between a measured date and the thermal date of its prefix. -/
theorem eventually_centralLive_cutDate {tol : ℝ} (htol : 0 < tol) :
    ∀ᶠ R : ℝ in atTop,
      ∀ {s₀ : ℕ} {t : Schedule F d R s₀} (L : Route t) {y : ℝ}, 120 ≤ y →
        measuredPrefixLength L y < t.slots * t.rounds →
        |y - thermalPrefixDate t (measuredPrefixLength L y)| < tol := by
  have hdecay (a : ℝ) (n : ℕ) (hn : n ≠ 0) :
      Tendsto (fun R : ℝ => a / R ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop hn)
  have ht : 0 < tol / 3 := by positivity
  filter_upwards [eventually_route_receive d ht, (hdecay 3 3 (by decide)).eventually_lt_const ht,
    (hdecay (τ₀ d) 2 (by decide)).eventually_lt_const ht] with R hroute hfix hround
  intro s₀ t L y hy hlast
  let m := measuredPrefixLength L y
  have hR := hroute.1
  have hL (u : t.Port) : |L.recv u / R ^ 3 - thermalPrefixDate t (u.val + 1)| ≤
      tol / 3 + 3 / R ^ 3 := by
    have hh := measuredPrefixDate_recv L hR u
    rw [measuredPrefixLength_recv L hR u] at hh
    rw [hh, abs_div, abs_of_pos (pow_pos hR 3),
      show tol / 3 = (tol / 3 * R ^ 3) / R ^ 3 by field_simp [hR.ne'], ← add_div]
    apply div_le_div_of_nonneg_right _ (pow_nonneg hR.le _)
    calc
      _ ≤ |L.recv u - t.date u| + 3 := by
        simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] using
          abs_add_le (L.recv u - t.date u) 3
      _ ≤ _ := add_le_add_left ((hroute.2 L (centralRoute_mass_nonneg L hR) u).2) _
  have hstep : thermalSlotStep t ≤ τ₀ d / R ^ 2 := by
    have hΔ : 0 ≤ τ₀ d / R ^ 2 := by
      unfold τ₀
      have hδ := d.positive.2.1
      have hv := d.positive.2.2.2.2.1.1
      positivity
    unfold thermalSlotStep
    exact div_le_self hΔ (by exact_mod_cast t.nonempty)
  apply abs_lt.mpr
  constructor
  · by_cases hm : m = 0
    · change -tol < y - thermalPrefixDate t m
      rw [hm, thermalPrefixDate_eq_slotStep]
      norm_num
      linarith only [hy, htol]
    · let u : t.Port := ⟨m - 1, by omega⟩
      have hu : u.val + 1 = m := by dsimp only [u]; omega
      have hprev := (measuredPrefixLength_lt_iff L hR y u).mp (show u.val < m by omega)
      have hup := (abs_le.mp (hL u)).1
      rw [hu] at hup
      change -tol < y - thermalPrefixDate t m
      linarith only [hprev, hup, hfix, htol]
  · let u : t.Port := ⟨m, hlast⟩
    have hnext : y < L.recv u / R ^ 3 := by
      apply lt_of_not_ge
      intro hc
      exact (Nat.lt_irrefl m) ((measuredPrefixLength_lt_iff L hR y u).mpr hc)
    have hdiff : thermalPrefixDate t (m + 1) = thermalPrefixDate t m + thermalSlotStep t := by
      rw [thermalPrefixDate_eq_slotStep, thermalPrefixDate_eq_slotStep, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul, add_assoc]
    have hh := (abs_le.mp (hL u)).2
    change L.recv u / R ^ 3 - thermalPrefixDate t (m + 1) ≤ _ at hh
    rw [hdiff] at hh
    change y - thermalPrefixDate t m < tol
    linarith only [hh, hnext, hstep, hfix, hround]

end QG.Scalar.Records
