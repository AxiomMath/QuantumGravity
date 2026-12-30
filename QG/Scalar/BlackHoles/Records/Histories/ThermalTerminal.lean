import QG.Scalar.BlackHoles.Records.Histories.DepletionCapChain
import QG.Scalar.BlackHoles.Records.Histories.LowMassLayerCalendar

/-! The thermal schedule with the actual dyadic finish and saturated exchange. -/

noncomputable section
open Filter
open scoped Classical ComplexOrder MatrixOrder Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}

private theorem terminal_pathEventWeight_le_one (t : Schedule F d R s₀) (hR : 0 < R)
    (E : Path t → Prop) : pathEventWeight t E ≤ 1 := by
  rw [← path_probability_sum t hR]
  unfold pathEventWeight
  exact Finset.sum_le_sum fun π _ => by
    split_ifs
    · rfl
    · exact path_probability_nonneg t hR π

/-- The actual complete contact schedule, including the prescribed thermal
part, every deterministic passage allowance, and the final saturated
exchange. A further whole-round padding may be supplied before drawing. -/
def thermalTerminalSchedule (F : Barrier) (d : Mesh) (R z c L : ℝ)
    (s₀ padding : ℕ) (hj : 1 ≤ jMax d R) (hm : d.θ < massLevel d R s₀ / R) :
    Schedule F d R s₀ :=
  schedule d F R s₀ (lowMassCalendarPlannedRounds d R z c L
    (lowMassCalendarInitialCap d d.θ R) + padding) hj hm

/-- Each layer costs at most `exp (-L)` in numerical probability. On the
common path, a successful last layer is already in dimension one, and the
saturated exchanges remove every remaining quantum. -/
theorem thermalTerminalSchedule_failure (hR : 0 < R) (hj : 1 ≤ jMax d R)
    (hm : d.θ < massLevel d R s₀ / R) {z c L : ℝ}
    (hz : 0 < z) (hc : 0 < c) (hL : 0 ≤ L)
    (hzsmall : 2 * z ≤ 1 / 4) (hsize : c + 2 * z ≤ (Real.log 2 / d.rate) / 2)
    (hmesh : 2 * (massLevel d R (lowMassCalendarInitialCap d d.θ R) * gap d R) ≤ z)
    (padding : ℕ) :
    let t := thermalTerminalSchedule F d R z c L s₀ padding hj hm
    pathEventWeight t (fun π => prior t π (t.slots * t.rounds) ≠ 0) ≤
      pathEventWeight t (fun π => thermalMassFloor d (2 * d.θ) R <
        prior t π (t.slots * thermalEndRound t)) +
      lowMassCalendarLength (lowMassCalendarInitialCap d d.θ R) * Real.exp (-L) := by
  let t := thermalTerminalSchedule F d R z c L s₀ padding hj hm
  let cap₀ := lowMassCalendarInitialCap d d.θ R
  let n := lowMassCalendarLength cap₀
  let rd := lowMassCalendarRound d R z c L cap₀ (thermalEndRound t)
  let cap := lowMassCalendarCap cap₀
  have hr : Monotone rd := lowMassCalendarRound_mono d R z c L cap₀ _
  have hend : rd n + lowMassCalendarSaturation d R ≤ t.rounds := by
    change (thermalEndRound t + ∑ i ∈ Finset.range n,
      lowMassCalendarAllowance d R z c L (cap i)) + lowMassCalendarSaturation d R ≤ _
    have he : thermalEndRound t = thermalRounds d F R s₀ := rfl
    rw [he]
    change _ ≤ thermalRounds d F R s₀ +
      (lowMassCalendarPlannedRounds d R z c L cap₀ + padding)
    unfold lowMassCalendarPlannedRounds lowMassCalendarRound
    simp only [zero_add]
    dsimp only [n, cap]
    omega
  have hstep (k : ℕ) (hk : k < n) :
      pathEventWeight t (fun π => prior t π (t.slots * rd k) ≤ cap k ∧
        cap (k + 1) < prior t π (t.slots * rd (k + 1)) ∧
        1 < D d R (prior t π (t.slots * rd (k + 1)))) ≤ Real.exp (-L) := by
    have hbudget : rd (k + 1) ≤ t.rounds := (hr (Nat.succ_le_of_lt hk)).trans (by omega)
    exact (lowMassCalendar_layer_failure t hR hz hc hL hzsmall hsize hmesh hbudget).trans
      (mul_le_of_le_one_right (Real.exp_nonneg _) (terminal_pathEventWeight_le_one t hR _))
  have hchain := depletionCapChain_failure_le t hR rd cap n hr (fun _ => Real.exp (-L)) hstep
  have hmain : pathEventWeight t (fun π => prior t π (t.slots * t.rounds) ≠ 0) ≤
      pathEventWeight t (fun π => cap n < prior t π (t.slots * rd n) ∧
        1 < D d R (prior t π (t.slots * rd n))) := by
    unfold pathEventWeight
    apply Finset.sum_le_sum
    intro π _
    by_cases hp : probability t π = 0
    · simp [hp]
    · have hnonneg := path_probability_nonneg t hR π
      by_cases he : prior t π (t.slots * t.rounds) ≠ 0
      · have hD : D d R (prior t π (t.slots * rd n)) ≠ 1 := by
          intro h
          have hs := lowMassCalendarSaturation_ge_level d hR h
          exact he (bottomContact_terminal_zero t hR hj π hp le_rfl h (by omega))
        have hpos : 0 < prior t π (t.slots * rd n) :=
          (Nat.pos_of_ne_zero he).trans_le (prior_antitone t π (Nat.mul_le_mul_left _ (by omega)))
        have hL' : cap n < prior t π (t.slots * rd n) := by
          change lowMassCalendarCap cap₀ (lowMassCalendarLength cap₀) < _
          rw [lowMassCalendarCap_end]
          exact hpos
        have hD' : 1 < D d R (prior t π (t.slots * rd n)) :=
          lt_of_le_of_ne (dim_pos d R _) (Ne.symm hD)
        simp [he, hL', hD']
      · simp only [he, ite_false]
        split_ifs
        · exact hnonneg
        · rfl
  have h := hmain.trans hchain
  simpa [rd, cap, n, cap₀, lowMassCalendarInitialCap, thermalMassFloor] using h

/-- A quadratic padding budget can be fixed before choosing any history.
The same schedule then satisfies the compact-mass first exit estimate, the
rounded depletion time bound and the finite-family Born probability bound. -/
theorem thermalTerminalSchedule_uniform {F : Barrier} {d : Mesh}
    {M P z c : ℝ} (hM : d.θ ≤ M) (hP : 0 ≤ P)
    (hθ : d.θ ≤ 1) (hz : 0 < z) (hc : 0 < c)
    (hzsmall : 2 * z ≤ 1 / 4) (hsize : c + 2 * z ≤ (Real.log 2 / d.rate) / 2)
    (hmargin : 4 * d.θ * d.δ < z) :
    ∃ C > 0, ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∃ B > 0, ∃ k > 0, ∀ᶠ R : ℝ in atTop, ∀ {s₀ padding : ℕ}
      (hj : 1 ≤ jMax d R) (hm : d.θ < massLevel d R s₀ / R),
      massLevel d R s₀ / R ≤ M → (padding : ℝ) ≤ P * R ^ 2 →
      let L := Real.log R ^ 2
      let cap := lowMassCalendarInitialCap d d.θ R
      let t := thermalTerminalSchedule F d R z c L s₀ padding hj hm
      let E := fun π => prior t π (t.slots * t.rounds) ≠ 0
      let fail := (thermalFinalPrefix t + 1 : ℝ) * (2 * Real.exp (-(k * R ^ 2))) +
        lowMassCalendarLength cap * Real.exp (-L)
      (t.rounds : ℝ) ≤ B * R ^ 2 ∧
      (lowMassCalendarPlannedRounds d R z c L cap : ℝ) * (τ₀ d * R) / R ^ 3 ≤
        C * d.θ ^ 3 + e R ∧
      pathEventWeight t E ≤ fail ∧
      ∀ {I : Type} [Fintype I] (ρ : I → Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ)
        (_hρ : ∀ a, (ρ a).PosSemidef) (_htr : ∀ a, (ρ a).trace = 1) {q : ℝ}, 0 < q →
        1 - (Fintype.card I : ℝ) * (fail / q) ≤
          probabilityOf (fun draw => ∀ a, terminalBornEvent t draw (ρ a) E ≤ q) := by
  have hτ : 0 < τ₀ d := div_pos (by positivity) (mul_pos
    ((by norm_num : (0 : ℝ) < 3 / 4).trans d.positive.2.2.2.2.1.1) d.positive.2.1)
  have hθ₀ := d.positive.2.2.2.1.1.le
  obtain ⟨C, hC, e, he, hd⟩ := lowMassCalendar_duration_frozen d hz hc
  let Emax := (C * d.θ ^ 3 + 1) / τ₀ d
  have hmax : 0 ≤ Emax := by dsimp [Emax]; positivity
  obtain ⟨B, hB, hround⟩ := schedule_rounds_uniform_quadratic d F hM (add_nonneg hmax hP)
  obtain ⟨k, hk, hentry⟩ := thermalEndRound_entry_uniform (F := F) hM hB
  refine ⟨C, hC, e, he, B, hB, k, hk, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hd d.θ hθ₀ hθ hmargin,
    he.eventually (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)),
    lowMassCalendarInitial_mesh_eventually d hθ₀ hmargin, hentry] with R hR hdR heR hmesh hentryR
  intro s₀ padding hj hm hstart hpadding
  dsimp only
  let L := Real.log R ^ 2
  let cap := lowMassCalendarInitialCap d d.θ R
  let n := lowMassCalendarPlannedRounds d R z c L cap
  let t := thermalTerminalSchedule F d R z c L s₀ padding hj hm
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hn : (n : ℝ) ≤ Emax * R ^ 2 := by
    have hh : (n : ℝ) * (τ₀ d * R) / R ^ 3 ≤ C * d.θ ^ 3 + 1 :=
      hdR.trans (add_le_add_right heR.le _)
    have heq : (n : ℝ) * (τ₀ d * R) / R ^ 3 = (n : ℝ) * τ₀ d / R ^ 2 := by
      field_simp
    rw [heq, div_le_iff₀ (sq_pos_of_pos hR₀)] at hh
    apply (le_of_mul_le_mul_right _ hτ)
    calc
      (n : ℝ) * τ₀ d ≤ (C * d.θ ^ 3 + 1) * R ^ 2 := hh
      _ = (Emax * R ^ 2) * τ₀ d := by dsimp [Emax]; field_simp
  have htotal : (t.rounds : ℝ) ≤ B * R ^ 2 := by
    apply hround hR hj hm hstart
    push_cast
    linarith only [hn, hpadding]
  have hf := (thermalTerminalSchedule_failure (F := F) hR₀ hj hm hz hc
    (sq_nonneg (Real.log R)) hzsmall hsize hmesh padding).trans
      (add_le_add (hentryR t hstart htotal) le_rfl)
  refine ⟨htotal, hdR, hf, ?_⟩
  intro I _ ρ hρ htr q hq
  refine le_trans ?_ (terminalBornEvent_simultaneous t hR₀ ρ hρ htr _ hq)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hf hq.le)
    (Nat.cast_nonneg _)) _

end QG.Scalar.Records
