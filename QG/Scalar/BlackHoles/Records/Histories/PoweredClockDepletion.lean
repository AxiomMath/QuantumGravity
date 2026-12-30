import QG.Scalar.BlackHoles.Records.Histories.PoweredPaymentJets
import QG.Scalar.BlackHoles.Records.Histories.PoweredTerminalCrossing
import QG.Scalar.BlackHoles.Records.Histories.ThermalTerminal

/-! The clock-averaged load law and the terminal mass on one installed draw. -/

noncomputable section

open MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.RecordTape Witness
open ScalarModel.BH.Driven (Mesh Smooth Path prior price massLevel probabilityOf)
open Canonical.BH.Driven

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ}
variable (Q : Plan M A i h d ε C δ)

private def bareLetter : Letters.E := ket (0 : Fin 3)

private theorem bareLetter_norm : ‖bareLetter‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℂ).norm_eq_one 0

private theorem bareLetter_inner : ⟪bareLetter, bareLetter⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K]
  change (↑‖bareLetter‖ : ℂ) ^ 2 = 1
  rw [bareLetter_norm, Complex.ofReal_one, one_pow]

private def pointPath (r : Q.Settings) (π : Path Q.timing) (ρ : ℝ) : ℂ :=
  loadedPair Q.timing Q.load r π bareLetter bareLetter ρ

private theorem pointPath_real (r : Q.Settings) (π : Path Q.timing) (ρ : ℝ) :
    pointPath Q r π ρ = (∑ j ∈ Finset.range (ScalarModel.BH.Driven.D d R (endLevel Q.timing π)),
      ∑ a : Fin Q.load.old, ‖Q.load.amplitudes Q.timing r bareLetter a π j ρ‖ ^ 2 : ℝ) := by
  unfold pointPath loadedPair
  simp only [Complex.ofReal_sum, Complex.mul_conj, Complex.sq_norm]

private theorem pointPath_nonneg (r : Q.Settings) (π : Path Q.timing) (ρ : ℝ) :
    0 ≤ (pointPath Q r π ρ).re := by
  rw [pointPath_real, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem pointPath_sum (r : Q.Settings) (ρ : ℝ) :
    (∑ π, pointPath Q r π ρ) = 1 := by
  simp only [pointPath, loadedPair_sum Q.timing Q.load
    ((zero_lt_one.trans A.floor).trans_le h)]
  exact bareLetter_inner

private theorem pointPath_integrable (r : Q.Settings) (π : Path Q.timing) :
    Integrable (pointPath Q r π) (dialMeasure Q.dial) := by
  let := dialMeasure_probability Q.dial ((zero_lt_one.trans A.floor).trans_le h)
  refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun ρ => ?_)
  · apply Continuous.aestronglyMeasurable
    unfold pointPath loadedPair
    exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun a _ =>
      (offset_amplitude_continuous Q.load r bareLetter a π j).mul
        (Complex.continuous_conj.comp (offset_amplitude_continuous Q.load r bareLetter a π j))
  · have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun π => (pointPath Q r π ρ).re)
      (fun π _ => pointPath_nonneg Q r π ρ) (Finset.mem_univ π)
    rw [← Complex.re_sum, pointPath_sum, Complex.one_re] at hle
    rw [pointPath_real, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simpa only [pointPath_real, Complex.ofReal_re] using hle

/-- Each loaded diagonal history weight is integrable over the physical
dial, independently of the test of the port occupations. -/
theorem poweredClock_loadedPair_integrable (r : Q.Settings) (π : Path Q.timing) :
    Integrable (fun ρ => loadedPair Q.timing Q.load r π (ket (0 : Fin 3)) (ket (0 : Fin 3)) ρ)
      (dialMeasure Q.dial) :=
  pointPath_integrable Q r π

/-- The fixed draw uses the original prior and the physical dial measure.
Only the clock offset is integrated out in this law. -/
def poweredClockPathWeight (r : Q.Settings) (π : Path Q.timing) : ℝ :=
  (∫ ρ, pointPath Q r π ρ ∂dialMeasure Q.dial).re

theorem poweredClockPathWeight_nonneg (r : Q.Settings) (π : Path Q.timing) :
    0 ≤ poweredClockPathWeight Q r π := by
  change 0 ≤ RCLike.re (∫ ρ, pointPath Q r π ρ ∂dialMeasure Q.dial)
  rw [← integral_re (pointPath_integrable Q r π)]
  exact integral_nonneg (pointPath_nonneg Q r π)

theorem poweredClockPathWeight_sum (r : Q.Settings) :
    (∑ π, poweredClockPathWeight Q r π) = 1 := by
  let := dialMeasure_probability Q.dial ((zero_lt_one.trans A.floor).trans_le h)
  unfold poweredClockPathWeight
  rw [← Complex.re_sum,
    ← integral_finsetSum _ (fun π _ => pointPath_integrable Q r π)]
  simp only [pointPath_sum, integral_const, probReal_univ, one_smul, Complex.one_re]

private theorem poweredClockPathWeight_zero (r : Q.Settings) (π : Path Q.timing)
    (hπ : ScalarModel.BH.Driven.probability Q.timing π = 0) : poweredClockPathWeight Q r π = 0 := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  have hz (ρ : ℝ) : pointPath Q r π ρ = 0 := by
    unfold pointPath loadedPair
    refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun a _ => ?_
    rw [loaded_amplitude_eq_zero Q.timing Q.load hR r π hπ bareLetter ρ j
      (Finset.mem_range.mp hj) a, zero_mul]
  simp only [poweredClockPathWeight, hz, integral_zero, Complex.zero_re]

theorem poweredClockPathWeight_average (π : Path Q.timing) :
    realAverage (fun r => poweredClockPathWeight Q r π) = ScalarModel.BH.Driven.probability Q.timing π := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  let := dialMeasure_probability Q.dial hR
  have he (ρ : ℝ) : uniformAverage (fun r => pointPath Q r π ρ) =
      (ScalarModel.BH.Driven.probability Q.timing π : ℂ) := by
    simp only [pointPath, loadedPair_average Q.timing Q.load hR]
    rw [bareLetter_inner, mul_one]
  have hcomm : uniformAverage (fun r => ∫ ρ, pointPath Q r π ρ ∂dialMeasure Q.dial) =
      ∫ ρ, uniformAverage (fun r => pointPath Q r π ρ) ∂dialMeasure Q.dial := by
    unfold uniformAverage
    rw [integral_const_mul, integral_finsetSum _ (fun r _ => pointPath_integrable Q r π)]
  have hre (a : Q.Settings → ℂ) :
      realAverage (fun r => (a r).re) = (uniformAverage a).re := by
    rw [realAverage_formula, uniformAverage, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum, div_eq_inv_mul]
  unfold poweredClockPathWeight
  rw [hre, hcomm]
  simp only [he, integral_const, probReal_univ, one_smul, Complex.ofReal_re]

/-- Clock averaging preserves the exact path expectation of each port price. -/
theorem clockHistoryPortPayment_eq_path_sum (r : Q.Settings) (l : Q.timing.Port) :
    clockHistoryPortPayment Q r l =
      ∑ π, (price Q.timing l * ((π l).val : ℝ)) * poweredClockPathWeight Q r π := by
  unfold clockHistoryPortPayment historyPayment
  change (∫ ρ, ∑ π, (↑(price Q.timing l * ((π l).val : ℝ)) : ℂ) *
    pointPath Q r π ρ ∂dialMeasure Q.dial).re = _
  rw [integral_finsetSum _ (fun π _ => (pointPath_integrable Q r π).const_mul _), Complex.re_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [integral_const_mul]
  simp only [poweredClockPathWeight, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

/-- For each event the averaging identity uses the same fixed draw as all
price and decoder tests. -/
def poweredClockPathEvent (r : Q.Settings) (E : Path Q.timing → Prop) : ℝ :=
  ∑ π, if E π then poweredClockPathWeight Q r π else 0

theorem poweredClockPathEvent_average (E : Path Q.timing → Prop) :
    realAverage (fun r => poweredClockPathEvent Q r E) = pathEventWeight Q.timing E := by
  unfold poweredClockPathEvent pathEventWeight
  rw [realAverage_formula, Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases hπ : E π
  · simp only [hπ, ite_true]
    rw [← realAverage_formula, poweredClockPathWeight_average]
  · simp [hπ]

theorem poweredClockPathEvent_good_probability (E : Path Q.timing → Prop) {q : ℝ}
    (hq : 0 < q) :
    1 - pathEventWeight Q.timing E / q ≤
      probabilityOf (fun r => poweredClockPathEvent Q r E ≤ q) := by
  let := draw_nonempty Q.timing
  have hm := probabilityOf_markov (fun r => poweredClockPathEvent Q r E)
    (fun r => Finset.sum_nonneg fun π _ => by
      split_ifs
      · exact poweredClockPathWeight_nonneg Q r π
      · rfl) hq
  rw [← realAverage_formula, poweredClockPathEvent_average] at hm
  have hfail : probabilityOf (fun r => ¬ poweredClockPathEvent Q r E ≤ q) ≤ _ :=
    (probabilityOf_mono (fun _ h => (lt_of_not_ge h).le)).trans hm
  rw [probabilityOf_compl] at hfail
  linarith only [hfail]

/-- The numerical terminal schedule bounds the same clock-averaged depletion
event used by the installed payment comparison. -/
theorem poweredClockTerminalSchedule_good_probability {z a L : ℝ}
    (hj : 1 ≤ ScalarModel.BH.Driven.jMax d R) (hm : d.θ < massLevel d R Q.start / R)
    (hz : 0 < z) (ha : 0 < a) (hL : 0 ≤ L)
    (hzsmall : 2 * z ≤ 1 / 4) (hsize : a + 2 * z ≤ (Real.log 2 / d.rate) / 2)
    (hmesh : 2 * (massLevel d R (lowMassCalendarInitialCap d d.θ R) *
      ScalarModel.BH.Driven.gap d R) ≤ z) (padding : ℕ)
    (ht : Q.timing = thermalTerminalSchedule F d R z a L Q.start padding hj hm)
    {q : ℝ} (hq : 0 < q) :
    1 - (pathEventWeight Q.timing (fun π => thermalMassFloor d (2 * d.θ) R <
      prior Q.timing π (Q.timing.slots * thermalEndRound Q.timing)) +
      lowMassCalendarLength (lowMassCalendarInitialCap d d.θ R) * Real.exp (-L)) / q ≤
      probabilityOf (fun r => poweredClockPathEvent Q r
        (fun π => prior Q.timing π (Q.timing.slots * Q.timing.rounds) ≠ 0) ≤ q) := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  have hb : pathEventWeight Q.timing
      (fun π => prior Q.timing π (Q.timing.slots * Q.timing.rounds) ≠ 0) ≤
      pathEventWeight Q.timing (fun π => thermalMassFloor d (2 * d.θ) R <
        prior Q.timing π (Q.timing.slots * thermalEndRound Q.timing)) +
        lowMassCalendarLength (lowMassCalendarInitialCap d d.θ R) * Real.exp (-L) := by
    rw [ht]
    exact thermalTerminalSchedule_failure (F := F) hR hj hm hz ha hL hzsmall hsize hmesh padding
  exact (sub_le_sub_left (div_le_div_of_nonneg_right hb hq.le) _).trans
    (poweredClockPathEvent_good_probability Q _ hq)

/-- Summing the retained payments through any chronological prefix leaves
exactly the mean residual mass of that prefix on the fixed clock-averaged draw. -/
theorem poweredClockPrefix_balance (r : Q.Settings) {m : ℕ}
    (hm : m ≤ Q.timing.slots * Q.timing.rounds) :
    weightedHistoryPayment Q r (fun l => if l.val < m then 1 else 0) +
      (∑ π, poweredClockPathWeight Q r π * massLevel d R (prior Q.timing π m)) =
      massLevel d R Q.start := by
  have hterm (l : Q.timing.Port) :
      (if l.val < m then 1 else 0 : ℝ) * clockHistoryPortPayment Q r l =
        ∑ π, poweredClockPathWeight Q r π *
          (if l.val < m then price Q.timing l * ((π l).val : ℝ) else 0) := by
    by_cases hl : l.val < m
    · simp only [hl, ite_true, one_mul, clockHistoryPortPayment_eq_path_sum]
      exact Finset.sum_congr rfl fun π _ => mul_comm _ _
    · simp [hl]
  unfold weightedHistoryPayment
  simp only [hterm]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  calc
    _ = ∑ π, poweredClockPathWeight Q r π * massLevel d R Q.start := by
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [← Finset.mul_sum, ← mul_add]
      by_cases hπ : ScalarModel.BH.Driven.probability Q.timing π = 0
      · rw [poweredClockPathWeight_zero Q r π hπ, zero_mul, zero_mul]
      · congr 1
        exact prefixPayment_balance Q.timing π hπ hm
    _ = _ := by rw [← Finset.sum_mul, poweredClockPathWeight_sum, one_mul]

/-- Terminal comparison mass is exactly the clock-averaged residual energy. -/
theorem poweredClockTerminal_balance (r : Q.Settings) :
    weightedHistoryPayment Q r (fun _ => 1) +
      (∑ π, poweredClockPathWeight Q r π *
        massLevel d R (prior Q.timing π (Q.timing.slots * Q.timing.rounds))) =
      massLevel d R Q.start := by
  simpa only [Fin.isLt, ite_true] using
    poweredClockPrefix_balance Q r (m := Q.timing.slots * Q.timing.rounds) le_rfl

/-- A terminal depletion test on the actual draw and the occupied energy cap
give a strict physical terminal deficit. The cost of the installed channel
is charged once, at the total price cap. -/
theorem powered_terminal_lt_threshold_of_clock_depletion {r : Q.Settings} (V : Run Q r)
    (j : ScalarModel.BH.Late.Shell b)
    (W : Canonical.GuideOffset.Window Q.radiation ε) (D : Channel Letters Q.tape.H)
    (hD : offsetAverage V.inverse Q.dial D.pull) {e cap q : ℝ}
    (he : ErrorLE V.read.record.pull D.pull e) (hcap : 0 < cap)
    (hstart : massLevel d R Q.start ≤ cap)
    (hinstalled : ∀ s : Q.tape.String,
      ((stateAt (0 : Fin 3)).read (V.read.record.pull (diag s))).re ≠ 0 →
      (∑ l, payment Q l s) ≤ cap)
    (hdeplete : poweredClockPathEvent Q r
      (fun π => prior Q.timing π (Q.timing.slots * Q.timing.rounds) ≠ 0) ≤ q)
    (hgap : massLevel d R Q.start * q + cap * e < ScalarModel.BH.Late.threshold j) :
    massLevel d R Q.start - (∑ l, barePay V l) < ScalarModel.BH.Late.threshold j := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  have hgap₀ : 0 ≤ ScalarModel.BH.Driven.gap d R := div_nonneg d.positive.2.1.le hR.le
  have hnonneg : 0 ≤ massLevel d R Q.start := mul_nonneg (Nat.cast_nonneg _) hgap₀
  have hpay := weightedPayment_history_error_of_total_price V W D hD he hcap zero_lt_one hstart
    hinstalled (fun _ => 1) (fun _ => by rw [abs_one])
  simp only [one_mul] at hpay
  have hbalance := poweredClockTerminal_balance Q r
  have hmean :
      (∑ π, poweredClockPathWeight Q r π *
        massLevel d R (prior Q.timing π (Q.timing.slots * Q.timing.rounds))) ≤
        massLevel d R Q.start * q := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hdeplete hnonneg)
    rw [poweredClockPathEvent, Finset.mul_sum]
    refine Finset.sum_le_sum fun π _ => ?_
    by_cases hz : prior Q.timing π (Q.timing.slots * Q.timing.rounds) = 0
    · simp [hz, massLevel]
    · rw [ite_eq_left hz, mul_comm (massLevel d R Q.start)]
      apply mul_le_mul_of_nonneg_left _ (poweredClockPathWeight_nonneg Q r π)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hgap₀
  linarith only [hbalance, hmean, (abs_le.mp hpay).1, hgap]

end QG.Scalar.Records
