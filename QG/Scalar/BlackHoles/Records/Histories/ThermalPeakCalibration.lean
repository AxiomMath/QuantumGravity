import QG.Scalar.BlackHoles.Records.Histories.ThermalPeakScoreLimit
import QG.Scalar.BlackHoles.Records.Histories.JointEvent
import QG.Scalar.BlackHoles.Records.Histories.ThermalScheduleBounds
import QG.Scalar.BlackHoles.Records.Memory.PeakSlope

/-! The released completed-round calendar and its calibrated peak tests. -/

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical Topology NNReal Matrix ComplexOrder

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven

private theorem peak_period_pos (d : Mesh) : 0 < τ₀ d := by
  have hδ := d.positive.2.1
  have hv := d.positive.2.2.2.2.1.1
  unfold τ₀
  positivity

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

private theorem peak_full_round_date (n : ℕ) :
    thermalPrefixDate t (t.slots * n) = 120 + (n : ℝ) * (τ₀ d / R ^ 2) := by
  have hs : (t.slots : ℝ) ≠ 0 := (Nat.cast_pos.mpr t.nonempty).ne'
  rw [thermalPrefixDate, Nat.cast_mul, mul_comm (t.slots : ℝ), mul_div_cancel_right₀ _ hs]

/-- The completed-round prefix obtained by rounding a released reference date down. -/
def thermalReleasedRound (d : Mesh) (R y : ℝ) : ℕ :=
  ⌊(y - 120) / (τ₀ d / R ^ 2)⌋₊

/-- The nonnegative number of completed rounds in a signed fluctuation-scale step. -/
def thermalNeighborRounds (d : Mesh) (R u : ℝ) : ℕ :=
  ⌊(u / R) / (τ₀ d / R ^ 2)⌋₊

private theorem peak_round_floor {Δ h : ℝ} (hΔ : 0 < Δ) (hh : 0 ≤ h) :
    0 ≤ h - (⌊h / Δ⌋₊ : ℝ) * Δ ∧ h - (⌊h / Δ⌋₊ : ℝ) * Δ < Δ := by
  have hup := (le_div_iff₀ hΔ).mp (Nat.floor_le (div_nonneg hh hΔ.le))
  have hlo := (div_lt_iff₀ hΔ).mp (Nat.lt_floor_add_one (h / Δ))
  constructor <;> linarith

/-- The released cut lies in the actual schedule and is before its reference date
by less than one complete round. -/
theorem thermalReleasedRound_bounds (hR : 0 < R) {y : ℝ} (hy : y ∈ Icc 120 t.endDate) :
    let c := thermalReleasedRound d R y
    c ≤ t.rounds ∧ thermalPrefixDate t (t.slots * c) ≤ t.endDate ∧
      0 ≤ y - thermalPrefixDate t (t.slots * c) ∧
      y - thermalPrefixDate t (t.slots * c) < τ₀ d / R ^ 2 := by
  intro c
  let Δ := τ₀ d / R ^ 2
  have hΔ : 0 < Δ := div_pos (peak_period_pos d) (sq_pos_of_pos hR)
  have hfloor := peak_round_floor hΔ (sub_nonneg.mpr hy.1)
  change 0 ≤ y - 120 - (c : ℝ) * Δ ∧ y - 120 - (c : ℝ) * Δ < Δ at hfloor
  have hdate : thermalPrefixDate t (t.slots * c) ≤ y := by
    rw [peak_full_round_date]
    linarith only [hfloor.1]
  have htotal := thermalPrefixDate_total_ge_endDate t hR
  have hn : c ≤ t.rounds := by
    have h := hdate.trans (hy.2.trans htotal)
    rw [peak_full_round_date, peak_full_round_date, add_le_add_iff_left] at h
    exact Nat.cast_le.mp ((mul_le_mul_iff_left₀ hΔ).mp h)
  refine ⟨hn, hdate.trans hy.2, sub_nonneg.mpr hdate, ?_⟩
  rw [peak_full_round_date]
  linarith only [hfloor.2]

/-- Interior dates have forward and backward neighbors on the released
completed-round calendar, with signed time error at most one round. -/
theorem thermalReleasedRound_neighbors (hR : 0 < R) {y u : ℝ} (hu : 0 ≤ u)
    (hleft : 120 + u / R ≤ y) (hright : y + u / R ≤ t.endDate) :
    let c := thermalReleasedRound d R y
    let q := thermalNeighborRounds d R u
    let plus := c + q
    let minus := c - q
    q ≤ c ∧
    plus ≤ t.rounds ∧ minus ≤ t.rounds ∧
    thermalPrefixDate t (t.slots * plus) ≤ t.endDate ∧
    thermalPrefixDate t (t.slots * minus) ≤ t.endDate ∧
    |thermalPrefixDate t (t.slots * plus) - thermalPrefixDate t (t.slots * c) - u / R| ≤
      τ₀ d / R ^ 2 ∧
    |thermalPrefixDate t (t.slots * minus) - thermalPrefixDate t (t.slots * c) - (-u) / R| ≤
      τ₀ d / R ^ 2 := by
  intro c q plus minus
  let Δ := τ₀ d / R ^ 2
  have hΔ : 0 < Δ := div_pos (peak_period_pos d) (sq_pos_of_pos hR)
  have huR := div_nonneg hu hR.le
  have hy : y ∈ Icc 120 t.endDate := ⟨by linarith only [hleft, huR], by linarith only [hright, huR]⟩
  have hq : q ≤ c := Nat.floor_mono (div_le_div_of_nonneg_right (by linarith only [hleft]) hΔ.le)
  obtain ⟨hc, hclive, hcd, _⟩ := thermalReleasedRound_bounds t hR hy
  have hqfloor := peak_round_floor hΔ huR
  change 0 ≤ u / R - (q : ℝ) * Δ ∧ u / R - (q : ℝ) * Δ < Δ at hqfloor
  have hp : thermalPrefixDate t (t.slots * plus) ≤ t.endDate := by
    rw [peak_full_round_date] at hcd ⊢
    change 120 + ((c + q : ℕ) : ℝ) * Δ ≤ t.endDate
    rw [Nat.cast_add, add_mul]
    linarith only [hcd, hqfloor.1, hright]
  have hplus : plus ≤ t.rounds := by
    have h := hp.trans (thermalPrefixDate_total_ge_endDate t hR)
    rw [peak_full_round_date, peak_full_round_date, add_le_add_iff_left] at h
    exact Nat.cast_le.mp ((mul_le_mul_iff_left₀ hΔ).mp h)
  have hm : minus ≤ c := Nat.sub_le _ _
  refine ⟨hq, hplus, hm.trans hc, hp,
    (thermalPrefixDate_monotone t hR (Nat.mul_le_mul_left _ hm)).trans hclive, ?_, ?_⟩
  · rw [peak_full_round_date, peak_full_round_date, abs_le]
    change -Δ ≤ (120 + ((c + q : ℕ) : ℝ) * Δ) - (120 + (c : ℝ) * Δ) - u / R ∧
      (120 + ((c + q : ℕ) : ℝ) * Δ) - (120 + (c : ℝ) * Δ) - u / R ≤ Δ
    rw [Nat.cast_add, add_mul]
    constructor <;> linarith only [hqfloor.1, hqfloor.2, hΔ]
  · rw [peak_full_round_date, peak_full_round_date, abs_le]
    change -Δ ≤ (120 + ((c - q : ℕ) : ℝ) * Δ) - (120 + (c : ℝ) * Δ) - (-u) / R ∧
      (120 + ((c - q : ℕ) : ℝ) * Δ) - (120 + (c : ℝ) * Δ) - (-u) / R ≤ Δ
    rw [Nat.cast_sub hq, sub_mul, neg_div]
    constructor <;> linarith only [hqfloor.1, hqfloor.2, hΔ]

/-- The date at which the canonical released flow reaches the target mass.
Clipping the target at the incoming mass keeps the definition live even at
the finitely many scales before the limiting arrival gap opens. -/
def thermalReleasedMassDate (d : Mesh) (F : Barrier) (R : ℝ) (s : ℕ) (target : ℝ) : ℝ :=
  let m := massLevel d R s / R
  massClock d F m (min m target)

private theorem peak_mass_date_spec (d : Mesh) (F : Barrier) {R : ℝ} {s extra : ℕ}
    (hj : 1 ≤ jMax d R) (hm : d.θ < massLevel d R s / R) {target : ℝ} (hθ : d.θ ≤ target) :
    let t := schedule d F R s extra hj hm
    let y := thermalReleasedMassDate d F R s target
    y ∈ Icc 120 t.endDate ∧ t.flow y = min (massLevel d R s / R) target := by
  intro t y
  let m := massLevel d R s / R
  change massClock d F m (min m target) ∈ Icc 120 (massClock d F m d.θ) ∧
    thermalFlow d F m (massClock d F m (min m target)) = min m target
  have hmono := (massClock_decreasing d F m).antitone
  refine ⟨⟨?_, hmono (le_min hm.le hθ)⟩, flow_clock d F m _⟩
  rw [← massClock_start d F m]
  exact hmono (min_le_left _ _)

/-- At the canonical released cut the rounded flow mass converges to its
prescribed interior target. The fixed fluctuation-scale neighbors are
eventually live for every fixed displacement. -/
theorem thermalReleasedMassDate_calendar (d : Mesh) (F : Barrier)
    {M target initial : ℝ} (hM : d.θ ≤ M) (hθ : d.θ < target) (htarget : target < initial)
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop atTop) (hpos : ∀ k, 0 < scale k)
    (s extra : ℕ → ℕ) (hj : ∀ k, 1 ≤ jMax d (scale k))
    (hm : ∀ k, d.θ < massLevel d (scale k) (s k) / scale k)
    (hcap : ∀ k, massLevel d (scale k) (s k) / scale k ≤ M)
    (hinit : Tendsto (fun k => massLevel d (scale k) (s k) / scale k) atTop (𝓝 initial)) :
    let t (k : ℕ) := schedule d F (scale k) (s k) (extra k) (hj k) (hm k)
    let y (k : ℕ) := thermalReleasedMassDate d F (scale k) (s k) target
    let c (k : ℕ) := thermalReleasedRound d (scale k) (y k)
    (∀ k, y k ∈ Icc 120 (t k).endDate) ∧
    Tendsto (fun k => (t k).flow (thermalPrefixDate (t k) ((t k).slots * c k)))
      atTop (𝓝 target) ∧
    ∀ u > 0, ∀ᶠ k in atTop, 120 + u / scale k ≤ y k ∧ y k + u / scale k ≤ (t k).endDate := by
  intro t y c
  have hy k := (peak_mass_date_spec d F (extra := extra k) (hj k) (hm k) hθ.le).1
  obtain ⟨C, hC, hspeed⟩ := scheduleFlow_uniform_bound (F := F) hM
  let m (k : ℕ) := massLevel d (scale k) (s k) / scale k
  have hlarge : ∀ᶠ k in atTop, (initial + target) / 2 < m k :=
    hinit.eventually (lt_mem_nhds (by linarith only [htarget]))
  have hf : ∀ᶠ k in atTop, (t k).flow (y k) = target := by
    filter_upwards [hlarge] with k hk
    have htk : target ≤ m k := by linarith only [hk, htarget]
    exact ((peak_mass_date_spec d F (extra := extra k) (hj k) (hm k) hθ.le).2).trans
      (min_eq_right htk)
  refine ⟨hy, ?_, ?_⟩
  · have hsmall : Tendsto (fun k => (C * τ₀ d) / scale k ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hscale)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hf, hsmall.eventually_lt_const hε] with k hfk hk
    obtain ⟨hn, hdate, hnonneg, hshort⟩ := thermalReleasedRound_bounds (t k) (hpos k) (hy k)
    have hcut := thermalPrefixDate_mem (t k) (hpos k) le_rfl hdate
    have h := scheduleFlow_abs_sub_le (t k) (hcap k) hspeed (hy k) hcut
    rw [hfk, abs_sub_comm (thermalPrefixDate _ _) (y k), abs_of_nonneg hnonneg] at h
    rw [Real.dist_eq]
    refine h.trans_lt ?_
    calc
      _ ≤ C * (τ₀ d / scale k ^ 2) := mul_le_mul_of_nonneg_left hshort.le hC.le
      _ = _ := (mul_div_assoc _ _ _).symm
      _ < _ := hk
  · intro u hu
    let gap := min ((initial - target) / 2) (target - d.θ)
    have hgap : 0 < gap := lt_min (by linarith only [htarget]) (sub_pos.mpr hθ)
    have hus : Tendsto (fun k => C * (u / scale k)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds.div_atTop hscale (a := u)).const_mul C
    filter_upwards [hlarge, hf, hus.eventually_lt_const hgap] with k hl hk hsmall
    have h₁ := scheduleFlow_abs_sub_le (t k) (hcap k) hspeed (hy k)
      (show (120 : ℝ) ∈ Icc 120 (t k).endDate from ⟨le_rfl, (t k).solution.1.le⟩)
    have h₂ := scheduleFlow_abs_sub_le (t k) (hcap k) hspeed (hy k)
      (show (t k).endDate ∈ Icc 120 (t k).endDate from ⟨(t k).solution.1.le, le_rfl⟩)
    rw [(t k).solution.2.1, hk, abs_sub_comm _ (y k), abs_of_nonneg (sub_nonneg.mpr (hy k).1)] at h₁
    rw [(t k).solution.2.2.1, hk, abs_of_nonneg (sub_nonneg.mpr (hy k).2)] at h₂
    have hm : target ≤ m k := by linarith only [hl, htarget]
    change |m k - target| ≤ C * (y k - 120) at h₁
    rw [abs_of_nonneg (sub_nonneg.mpr hm)] at h₁
    rw [abs_sub_comm d.θ target, abs_of_pos (sub_pos.mpr hθ)] at h₂
    have ha := hsmall.trans_le (min_le_left _ _)
    have hb := hsmall.trans_le (min_le_right _ _)
    constructor
    · have h := (mul_le_mul_iff_right₀ hC).mp
        (show C * (u / scale k) ≤ C * (y k - 120) by linarith only [ha, hl, h₁])
      linarith only [h]
    · have h := (mul_le_mul_iff_right₀ hC).mp (hb.le.trans h₂)
      linarith only [h]

/-- The retained test at a center and its two neighbors, using the same draw
and the same old columns at all three cuts. -/
def thermalPeakRetainedNeighborMaximum {A : Type} [Fintype A]
    (c plus minus : ℕ) (τ : Path t) (V : Matrix (Fin (D d R s₀)) A ℂ)
    (loss : ℝ) (z : Draw t) : Prop :=
  let W := fun n => selectedHistoryColumn t z (historyScoreGridPaths t (t.slots * n) τ)
    (t.slots * n) V
  ∃ hc : 0 < ((W c)ᴴ * W c).trace.re,
  ∃ hp : 0 < ((W plus)ᴴ * W plus).trace.re,
  ∃ hm : 0 < ((W minus)ᴴ * W minus).trace.re,
    thermalPeakRetainedEntropy t (t.slots * plus) τ z V hp -
      thermalPeakRetainedEntropy t (t.slots * c) τ z V hc ≤ loss ∧
    thermalPeakRetainedEntropy t (t.slots * minus) τ z V hm -
      thermalPeakRetainedEntropy t (t.slots * c) τ z V hc ≤ loss

/-- The fixed-mesh return fraction from the local production and capacity slopes. -/
def thermalPeakReturnRatio (d : Mesh) (F : Barrier) (x : ℝ) : ℝ :=
  production d F x / (2 * d.rate * x * drift d F x + production d F x)

private theorem peak_probability_intersects {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {P Q : Ω → Prop} (h : 1 < probabilityOf P + probabilityOf Q) :
    ∃ z, P z ∧ Q z := by
  by_contra! hn
  have hle := probabilityOf_mono (fun z hz => hn z hz)
  rw [probabilityOf_compl Q] at hle
  linarith only [h, hle]

private theorem peak_capacitySlope_pos (d : Mesh) (F : Barrier) {x : ℝ} (hx : 0 < x) :
    0 < 2 * d.rate * x * drift d F x + production d F x := by
  have hr := d.positive.2.2.2.2.2.1
  have hd := drift_pos d F hx
  have hb := production_pos d F hx
  positivity

private theorem peak_slope_continuousAt (d : Mesh) (F : Barrier) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun z => 2 * d.rate * z * drift d F z + production d F z) x := by
  have hd := (drift_continuousOn d F).continuousAt (Ioi_mem_nhds hx)
  have hb := (production_continuousOn d F).continuousAt (Ioi_mem_nhds hx)
  exact (((continuous_const.mul continuous_id).continuousAt).mul hd).add hb

private theorem peak_ratio_continuousAt (d : Mesh) (F : Barrier) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (thermalPeakReturnRatio d F) x :=
  ((production_continuousOn d F).continuousAt (Ioi_mem_nhds hx)).div
    (peak_slope_continuousAt d F hx) (peak_capacitySlope_pos d F hx).ne'

section ReleasedTests

variable (scale : ℕ → ℝ) (s : ℕ → ℕ) (t : ∀ k, Schedule F d (scale k) (s k))
variable (date : ℕ → ℝ) (A : ℕ → Type) [∀ k, Fintype (A k)]

/-- Old-weighted return and fixed-window comparisons on a released calendar
use the exact finite thermal center. Every radius has the same CDF error. -/
theorem thermalReleasedPeak_comparison {M B target initial : ℝ}
    (hM : d.θ ≤ M) (hB : 0 < B)
    (hscale : Tendsto scale atTop atTop) (hpos : ∀ k, 0 < scale k)
    (hcap : ∀ k, massLevel d (scale k) (s k) / scale k ≤ M)
    (hround : ∀ k, ((t k).rounds : ℝ) ≤ B * scale k ^ 2)
    (hdate : ∀ k, date k ∈ Icc 120 (t k).endDate)
    (hterm : Tendsto (fun k => (t k).flow (thermalPrefixDate (t k) ((t k).slots *
      thermalReleasedRound d (scale k) (date k)))) atTop (𝓝 target))
    (hinit : Tendsto (fun k => massLevel d (scale k) (s k) / scale k) atTop (𝓝 initial))
    (hmass : target < initial)
    (p : ∀ k, A k → ℝ) (hp : ∀ k j, 0 ≤ p k j) (hp₁ : ∀ k, ∑ j, p k j = 1) :
    let c (k : ℕ) := thermalReleasedRound d (scale k) (date k)
    let m (k : ℕ) := (t k).slots * c k
    let center (k : ℕ) := thermalPeakReferenceCenter (t k) (c k)
    let v := thermalPeakScoreVariance d F target initial
    (∀ ε > 0, ∀ᶠ k in atTop,
      |thermalPeakOldReturn (t k) (m k) (p k) -
        thermalPeakOldGaussianReturn (R := scale k) (p k) (center k) v| ≤ ε ∧
      ∀ r ≥ 0, thermalPeakOldTieWeight (t k) (m k) (p k) r ≤
        2 * thermalPeakGaussianDensityBound v * r + 2 * ε) ∧
    ∀ radius : ℕ → ℝ, (∀ᶠ k in atTop, 0 ≤ radius k) → Tendsto radius atTop (𝓝 0) →
      Tendsto (fun k => thermalPeakOldTieWeight (t k) (m k) (p k) (radius k)) atTop (𝓝 0) := by
  intro c m center v
  have hn k := (thermalReleasedRound_bounds (t k) (hpos k) (hdate k)).1
  have hd k := (thermalReleasedRound_bounds (t k) (hpos k) (hdate k)).2.1
  have hcenter : Tendsto (fun k => thermalPeakReferenceCenter (t k) (c k) - center k)
      atTop (𝓝 0) := by simpa only [center, sub_self] using tendsto_const_nhds
  obtain ⟨hv, hweak⟩ := thermalPeakCenteredScoreLaw_tendsto d F hM hB
    scale hscale hpos s t c hn hcap hround hd hterm hinit hmass center hcenter
  constructor
  · intro ε hε
    filter_upwards [thermalPeakGaussianComparison_eventually_of_tendsto atTop scale hpos s t m
      center hv hweak hε] with k hk
    exact ⟨(thermalPeakOldGaussian_tests (t k) (hpos k) (m k) (p k) (hp k) (hp₁ k) hv
      (radius := 0) le_rfl hk).1, fun r hr =>
      (thermalPeakOldGaussian_tests (t k) (hpos k) (m k) (p k) (hp k) (hp₁ k) hv hr hk).2⟩
  · exact fun radius hr hr₀ =>
      thermalPeakOldTieWeight_tendsto_zero atTop scale hpos s t m center A p hp hp₁ hv hweak
        radius hr hr₀

/-- At the released calendar's near-maximizing cuts the actual return and the
old-weighted Gaussian prediction converge to the same fixed-mesh fraction.
The retained near-maximum test must have a positive draw probability for
each fixed offset and each positive normalized loss. -/
theorem thermalReleasedPeakReturn_tendsto {M B target initial ρ : ℝ}
    (hM : d.θ ≤ M) (hB : 0 < B) (hρ : 0 < ρ)
    (hscale : Tendsto scale atTop atTop) (hpos : ∀ k, 0 < scale k)
    (hcap : ∀ k, massLevel d (scale k) (s k) / scale k ≤ M)
    (hround : ∀ k, ((t k).rounds : ℝ) ≤ B * scale k ^ 2)
    (hdate : ∀ k, date k ∈ Icc 120 (t k).endDate)
    (hinterior : ∀ u > 0, ∀ᶠ k in atTop,
      120 + u / scale k ≤ date k ∧ date k + u / scale k ≤ (t k).endDate)
    (hterm : Tendsto (fun k => (t k).flow (thermalPrefixDate (t k) ((t k).slots *
      thermalReleasedRound d (scale k) (date k)))) atTop (𝓝 target))
    (hinit : Tendsto (fun k => massLevel d (scale k) (s k) / scale k) atTop (𝓝 initial))
    (hmass : target < initial)
    (τ : ∀ k, Path (t k))
    (V : ∀ k, Matrix (Fin (D d (scale k) (s k))) (A k) ℂ)
    (p : ∀ k, A k → ℝ) (hA : ∀ k, Fintype.card (A k) ≤ D d (scale k) (s k))
    (hV : ∀ k, (V k)ᴴ * V k = Matrix.diagonal (fun j => (p k j : ℂ)))
    (hp₁ : ∀ k, ∑ j, p k j = 1)
    (hpeak : ∀ u > 0, ∀ loss > 0, ∀ᶠ k in atTop,
      let c := thermalReleasedRound d (scale k) (date k)
      let q := thermalNeighborRounds d (scale k) u
      ρ ≤ probabilityOf (thermalPeakRetainedNeighborMaximum (t k) c (c + q) (c - q)
        (τ k) (V k) (loss * scale k))) :
    let c (k : ℕ) := thermalReleasedRound d (scale k) (date k)
    let center (k : ℕ) := thermalPeakReferenceCenter (t k) (c k)
    let v := thermalPeakScoreVariance d F target initial
    Tendsto (fun k => (thermalPeakOldReturn (t k) ((t k).slots * c k) (p k),
      thermalPeakOldGaussianReturn (R := scale k) (p k) (center k) v)) atTop
      (𝓝 (thermalPeakReturnRatio d F target, thermalPeakReturnRatio d F target)) := by
  intro c center v
  let m (k : ℕ) := (t k).slots * c k
  let x (k : ℕ) := (t k).flow (thermalPrefixDate (t k) (m k))
  have hn k := (thermalReleasedRound_bounds (t k) (hpos k) (hdate k)).1
  have hd k := (thermalReleasedRound_bounds (t k) (hpos k) (hdate k)).2.1
  have hcenter : Tendsto (fun k => thermalPeakReferenceCenter (t k) (c k) - center k)
      atTop (𝓝 0) := by simpa only [center, sub_self] using tendsto_const_nhds
  obtain ⟨hv, hweak⟩ := thermalPeakCenteredScoreLaw_tendsto d F hM hB
    scale hscale hpos s t c hn hcap hround hd hterm hinit hmass center hcenter
  have hθ := d.positive.2.2.2.1.1
  have htarget : 0 < target := hθ.trans_le (ge_of_tendsto hterm (Eventually.of_forall (fun k =>
    ((t k).solution.2.2.2 _ (thermalPrefixDate_mem (t k) (hpos k) le_rfl (hd k))).1)))
  let g (z : ℝ) := 2 * d.rate * z * drift d F z + production d F z
  let a := g target
  have ha : 0 < a := peak_capacitySlope_pos d F htarget
  have hlim : Tendsto (fun k => g (x k)) atTop (𝓝 a) :=
    (peak_slope_continuousAt d F htarget).tendsto.comp hterm
  have hratio : Tendsto (fun k => thermalPeakReturnRatio d F (x k)) atTop
      (𝓝 (thermalPeakReturnRatio d F target)) :=
    (peak_ratio_continuousAt d F htarget).tendsto.comp hterm
  let K := thermalPeakGaussianDensityBound v
  have hK : 0 ≤ K := by unfold K thermalPeakGaussianDensityBound; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let u := ε / (32 * (K + 1) * (a + 1))
  have hu : 0 < u := by unfold u; positivity
  have hden : 0 < u * a := mul_pos hu ha
  let γ := min (ρ / 2) (ε * (u * a) / 64)
  have hγ : 0 < γ := lt_min (half_pos hρ) (by positivity)
  have hγρ : γ < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  have hγbudget : γ ≤ ε * (u * a) / 64 := min_le_right _ _
  have hbudgetTie : 4 * K * (a * u) ≤ ε / 8 := by
    have htotal : 32 * (K + 1) * (a + 1) * u = ε := by
      dsimp only [u]
      field_simp
    nlinarith only [htotal, mul_nonneg hK hu.le, mul_nonneg ha.le hu.le, hu.le]
  have hlo : ∀ᶠ k in atTop, a / 2 < g (x k) :=
    hlim.eventually (lt_mem_nhds (half_lt_self ha))
  have hhi : ∀ᶠ k in atTop, g (x k) < 2 * a :=
    hlim.eventually_lt_const (by linarith only [ha])
  have hnear : ∀ᶠ k in atTop,
      |thermalPeakReturnRatio d F (x k) - thermalPeakReturnRatio d F target| < ε / 2 := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hratio _ (half_pos hε)
  let last (k : ℕ) := thermalFinalPrefix (t k)
  have hlast k : last k ≤ (t k).slots * (t k).rounds :=
    thermalFinalPrefix_le_total (t k) (hpos k)
  have hlive k : thermalPrefixDate (t k) (last k) ≤ (t k).endDate :=
    (thermalPrefixDate_le_endDate_iff (t k) (hpos k) _).mpr le_rfl
  have hslope := hscale.eventually (thermalPeakOldReturn_eventually_neighbor_slopes (F := F)
    hM hB (half_pos hθ) (half_lt_self hθ) hu hγ)
  have hGauss := thermalPeakGaussianComparison_eventually_of_tendsto atTop scale hpos s t m
    center hv hweak (show 0 < ε / 16 by positivity)
  filter_upwards [hslope, hGauss, hinterior u hu, hpeak u hu γ hγ, hlo, hhi, hnear]
    with k hslope hG hint hpeak hlo hhi hnear
  let q := thermalNeighborRounds d (scale k) u
  let plus := c k + q
  let minus := c k - q
  obtain ⟨_, hpr, hmr, hpd, hmd, hop, hom⟩ :=
    thermalReleasedRound_neighbors (t k) (hpos k) hu.le hint.1 hint.2
  have hcl := (thermalPrefixDate_le_endDate_iff (t k) (hpos k) _).mp (hd k)
  have hpl := (thermalPrefixDate_le_endDate_iff (t k) (hpos k) _).mp hpd
  have hml := (thermalPrefixDate_le_endDate_iff (t k) (hpos k) _).mp hmd
  let Q := thermalPeakRetainedNeighborMaximum (t k) (c k) plus minus (τ k) (V k) (γ * scale k)
  have htest := hslope (t k) (hcap k) (hround k) (hlast k) (hlive k)
    (hA k) (τ k) (V k) (p k) (hV k) (hp₁ k)
  have hpTest := htest.trans (probabilityOf_mono (fun z hz =>
    hz (c k) plus minus (hn k) hpr hmr hcl hpl hml hop hom))
  let : Nonempty (Draw (t k)) := draw_nonempty (t k)
  have hsum := add_le_add hpTest (show ρ ≤ probabilityOf Q from hpeak)
  obtain ⟨z, hz, hq⟩ := peak_probability_intersects
    ((show 1 < (1 - γ) + ρ by linarith only [hγρ]).trans_le hsum)
  obtain ⟨hc, hp, hm, hz⟩ := hz
  obtain ⟨hc', hp', hm', hnPlus, hnMinus⟩ := hq
  have hRight := hz (γ * scale k) (center k) (ε / 16) v hv hG hnPlus hnMinus
  have hab : 0 < g (x k) := (half_pos ha).trans hlo
  have hquot : (γ * scale k / scale k + 3 * γ) / (u * g (x k)) ≤ ε / 8 := by
    rw [mul_div_cancel_right₀ _ (hpos k).ne']
    apply (div_le_iff₀ (mul_pos hu hab)).mpr
    have h := mul_le_mul_of_nonneg_left hlo.le (mul_nonneg hε.le hu.le)
    nlinarith only [h, hγbudget]
  have htie : 2 * K * (g (x k) * u) ≤ ε / 8 := by
    exact (show 2 * K * (g (x k) * u) ≤ 4 * K * (a * u) by
      calc
        _ ≤ 2 * K * ((2 * a) * u) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hhi.le hu.le) (by positivity)
        _ = _ := by ring).trans hbudgetTie
  have hreturn : |thermalPeakOldReturn (t k) (m k) (p k) -
      thermalPeakReturnRatio d F (x k)| ≤ ε / 2 := by
    refine hRight.1.trans ?_
    change (γ * scale k / scale k + 3 * γ) / (u * g (x k)) +
      2 * K * (g (x k) * u) + 2 * (ε / 16) ≤ ε / 2
    linarith only [hquot, htie, hε]
  have hGaussian : |thermalPeakOldGaussianReturn (R := scale k) (p k) (center k) v -
      thermalPeakReturnRatio d F (x k)| ≤ ε / 2 := by
    refine hRight.2.trans ?_
    change (γ * scale k / scale k + 3 * γ) / (u * g (x k)) +
      2 * K * (g (x k) * u) + 3 * (ε / 16) ≤ ε / 2
    linarith only [hquot, htie, hε]
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨(abs_sub_le _ (thermalPeakReturnRatio d F (x k)) _).trans_lt
    (by linarith only [hreturn, hnear]), (abs_sub_le _ (thermalPeakReturnRatio d F (x k)) _).trans_lt
    (by linarith only [hGaussian, hnear])⟩

end ReleasedTests

/-- A canonical release at a prescribed interior mass has the two return
limits and both window estimates. The actual retained near-maximum
condition on the original old columns is the remaining entropy input. -/
theorem thermalCanonicalReleasedPeak_limits (d : Mesh) (F : Barrier)
    {M target initial Bextra ρ : ℝ} (hM : d.θ ≤ M) (hθ : d.θ < target)
    (htarget : target < initial) (hBextra : 0 ≤ Bextra) (hρ : 0 < ρ)
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop atTop) (hR : ∀ k, 1 ≤ scale k)
    (s extra : ℕ → ℕ) (hj : ∀ k, 1 ≤ jMax d (scale k))
    (hm : ∀ k, d.θ < massLevel d (scale k) (s k) / scale k)
    (hcap : ∀ k, massLevel d (scale k) (s k) / scale k ≤ M)
    (hextra : ∀ k, (extra k : ℝ) ≤ Bextra * scale k ^ 2)
    (hinit : Tendsto (fun k => massLevel d (scale k) (s k) / scale k) atTop (𝓝 initial))
    (A : ℕ → Type) [∀ k, Fintype (A k)]
    (τ : ∀ k, Path (schedule d F (scale k) (s k) (extra k) (hj k) (hm k)))
    (V : ∀ k, Matrix (Fin (D d (scale k) (s k))) (A k) ℂ)
    (p : ∀ k, A k → ℝ) (hA : ∀ k, Fintype.card (A k) ≤ D d (scale k) (s k))
    (hV : ∀ k, (V k)ᴴ * V k = Matrix.diagonal (fun j => (p k j : ℂ)))
    (hp₁ : ∀ k, ∑ j, p k j = 1)
    (hpeak : ∀ u > 0, ∀ loss > 0, ∀ᶠ k in atTop,
      let t := schedule d F (scale k) (s k) (extra k) (hj k) (hm k)
      let c := thermalReleasedRound d (scale k) (thermalReleasedMassDate d F (scale k) (s k) target)
      let q := thermalNeighborRounds d (scale k) u
      ρ ≤ probabilityOf (thermalPeakRetainedNeighborMaximum t c (c + q) (c - q)
        (τ k) (V k) (loss * scale k))) :
    let t (k : ℕ) := schedule d F (scale k) (s k) (extra k) (hj k) (hm k)
    let y (k : ℕ) := thermalReleasedMassDate d F (scale k) (s k) target
    let c (k : ℕ) := thermalReleasedRound d (scale k) (y k)
    let m (k : ℕ) := (t k).slots * c k
    let center (k : ℕ) := thermalPeakReferenceCenter (t k) (c k)
    let v := thermalPeakScoreVariance d F target initial
    Tendsto (fun k => (thermalPeakOldReturn (t k) (m k) (p k),
      thermalPeakOldGaussianReturn (R := scale k) (p k) (center k) v)) atTop
      (𝓝 (thermalPeakReturnRatio d F target, thermalPeakReturnRatio d F target)) ∧
    (∀ ε > 0, ∀ᶠ k in atTop, ∀ r ≥ 0, thermalPeakOldTieWeight (t k) (m k) (p k) r ≤
      2 * thermalPeakGaussianDensityBound v * r + ε) ∧
    ∀ radius : ℕ → ℝ, (∀ᶠ k in atTop, 0 ≤ radius k) → Tendsto radius atTop (𝓝 0) →
      Tendsto (fun k => thermalPeakOldTieWeight (t k) (m k) (p k) (radius k)) atTop (𝓝 0) := by
  intro t y c m center v
  have hpos (k : ℕ) := zero_lt_one.trans_le (hR k)
  obtain ⟨B, hB, hbound⟩ := schedule_rounds_uniform_quadratic d F hM hBextra
  have hround (k : ℕ) : ((t k).rounds : ℝ) ≤ B * scale k ^ 2 :=
    hbound (hR k) (hj k) (hm k) (hcap k) (hextra k)
  obtain ⟨hdate, hterm, hinterior⟩ := thermalReleasedMassDate_calendar d F hM hθ htarget
    scale hscale hpos s extra hj hm hcap hinit
  have hp (k : ℕ) (j : A k) : 0 ≤ p k j := by
    have h := (Matrix.posSemidef_conjTranspose_mul_self (V k)).diag_nonneg (i := j)
    simpa only [hV k, Matrix.diagonal_apply_eq, Complex.ofReal_re] using (Complex.nonneg_iff.mp h).1
  have hreturn := thermalReleasedPeakReturn_tendsto scale s t y A hM hB hρ hscale hpos
    hcap hround hdate hinterior hterm hinit htarget τ V p hA hV hp₁ hpeak
  obtain ⟨hfixed, hvanishing⟩ := thermalReleasedPeak_comparison scale s t y A hM hB hscale hpos
    hcap hround hdate hterm hinit htarget p hp hp₁
  refine ⟨hreturn, ?_, hvanishing⟩
  intro ε hε
  filter_upwards [hfixed (ε / 2) (half_pos hε)] with k hk r hr
  exact (hk.2 r hr).trans_eq (by ring)

/-- Enforce the outer degree and mesh order before taking the large-radius
return limit. The limiting mass may be any point of the given positive compact
interval, uniformly in the chosen finite line menu. -/
theorem thermalReleasedPeakReturn_frozen_fraction (F : Barrier) {x₀ x₁ ε : ℝ}
    (hx₀ : 0 < x₀) (hx₁ : x₀ ≤ x₁) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ lines : Finset ModeIndex, degreeLines N ⊆ lines →
      ∃ η > (0 : ℝ), ∀ d : Mesh, d.list = lines →
        d.δ < η → |d.rate - 4 * Real.pi| < η → |d.v - 1| < η →
        ∀ x ∈ Icc x₀ x₁, ∀ returnPair : ℕ → ℝ × ℝ,
          Tendsto returnPair atTop
            (𝓝 (thermalPeakReturnRatio d F x, thermalPeakReturnRatio d F x)) →
          ∀ᶠ k in atTop,
            |(returnPair k).1 - ScalarModel.BH.Page.fraction F| < ε ∧
            |(returnPair k).2 - ScalarModel.BH.Page.fraction F| < ε := by
  obtain ⟨N, hN⟩ := thermalPeak_fraction_frozen F hx₀ hx₁ (half_pos hε)
  refine ⟨N, fun lines hlines => ?_⟩
  obtain ⟨η, hη, hmesh⟩ := hN lines hlines
  refine ⟨η, hη, fun d hlist hδ hrate hv x hx returnPair hreturn => ?_⟩
  have hmesh := hmesh d hlist hδ hrate hv x hx
  change |thermalPeakReturnRatio d F x - ScalarModel.BH.Page.fraction F| < ε / 2 at hmesh
  filter_upwards [Metric.tendsto_nhds.mp hreturn (ε / 2) (half_pos hε)] with k hk
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hk
  exact ⟨(abs_sub_le _ (thermalPeakReturnRatio d F x) _).trans_lt
    (by linarith only [hk.1, hmesh]), (abs_sub_le _ (thermalPeakReturnRatio d F x) _).trans_lt
    (by linarith only [hk.2, hmesh])⟩

section NumericalMaximum

variable (scale : ℕ → ℝ) (s : ℕ → ℕ) (t : ∀ k, Schedule F d (scale k) (s k))
variable (date : ℕ → ℝ) (A : ℕ → Type) [∀ k, Fintype (A k)]

/-- A numerical approximate maximum at the released cut supplies the
retained near-maximum event. The same draw controls all live prefixes,
and the logarithmic retained entropy loss is negligible after division by the radius. -/
theorem thermalReleasedPeak_numericalMaximum_eventually {M B : ℝ}
    (hM : d.θ ≤ M) (hB : 0 < B)
    (hscale : Tendsto scale atTop atTop) (hpos : ∀ k, 0 < scale k)
    (hcap : ∀ k, massLevel d (scale k) (s k) / scale k ≤ M)
    (hround : ∀ k, ((t k).rounds : ℝ) ≤ B * scale k ^ 2)
    (hdate : ∀ k, date k ∈ Icc 120 (t k).endDate)
    (hinterior : ∀ u > 0, ∀ᶠ k in atTop,
      120 + u / scale k ≤ date k ∧ date k + u / scale k ≤ (t k).endDate)
    (τ : ∀ k, Path (t k))
    (V : ∀ k, Matrix (Fin (D d (scale k) (s k))) (A k) ℂ)
    (p : ∀ k, A k → ℝ) (hA : ∀ k, Fintype.card (A k) ≤ D d (scale k) (s k))
    (hV : ∀ k, (V k)ᴴ * V k = Matrix.diagonal (fun j => (p k j : ℂ)))
    (hp₁ : ∀ k, ∑ j, p k j = 1)
    (hmax : ∀ e > 0, ∀ᶠ k in atTop, ∀ n ≤ (t k).rounds,
      thermalPrefixDate (t k) ((t k).slots * n) ≤ (t k).endDate →
      thermalPeakNumericalEntropy (t k) ((t k).slots * n) (p k) -
        thermalPeakNumericalEntropy (t k)
          ((t k).slots * thermalReleasedRound d (scale k) (date k)) (p k) ≤ e * scale k) :
    ∀ u > 0, ∀ loss > 0, ∀ᶠ k in atTop,
      let c := thermalReleasedRound d (scale k) (date k)
      let q := thermalNeighborRounds d (scale k) u
      (1 / 2 : ℝ) ≤ probabilityOf (thermalPeakRetainedNeighborMaximum (t k) c (c + q) (c - q)
        (τ k) (V k) (loss * scale k)) := by
  intro u hu loss hloss
  have hθ := d.positive.2.2.2.1.1
  obtain ⟨C, hC, hentropy⟩ := thermalPeakRetainedEntropy_eventually_allPrefixes (F := F)
    hM hB (half_pos hθ) (half_lt_self hθ)
  have hlim : Tendsto (fun R : ℝ => 2 * C * (1 + Real.log R) / R) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.add Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul
      (2 * C)
    have he : (fun R : ℝ => 2 * C * (1 + Real.log R) / R) =
        fun R : ℝ => 2 * C * (R⁻¹ + Real.log R / id R) := by
      funext R
      rw [mul_div_assoc, add_div, one_div]
      rfl
    rw [he]
    simpa only [add_zero, mul_zero] using h
  have hsmall := (hlim.comp hscale).eventually_lt_const (half_pos hloss)
  filter_upwards [hscale.eventually (hentropy (1 / 2) (by norm_num)), hsmall,
    hinterior u hu, hmax (loss / 2) (half_pos hloss)] with k hk hsmall hint hmax
  intro c q
  let plus := c + q
  let minus := c - q
  have hcd := (thermalReleasedRound_bounds (t k) (hpos k) (hdate k)).2.1
  obtain ⟨_, hpr, hmr, hpd, hmd, _, _⟩ :=
    thermalReleasedRound_neighbors (t k) (hpos k) hu.le hint.1 hint.2
  let last := thermalFinalPrefix (t k)
  have hlast : last ≤ (t k).slots * (t k).rounds := thermalFinalPrefix_le_total (t k) (hpos k)
  have hlive : thermalPrefixDate (t k) last ≤ (t k).endDate :=
    (thermalPrefixDate_le_endDate_iff (t k) (hpos k) _).mpr le_rfl
  have hcl := (thermalPrefixDate_le_endDate_iff (t k) (hpos k) _).mp hcd
  have hpl := (thermalPrefixDate_le_endDate_iff (t k) (hpos k) _).mp hpd
  have hml := (thermalPrefixDate_le_endDate_iff (t k) (hpos k) _).mp hmd
  have htest := hk (t k) (hcap k) (hround k) hlast hlive (hA k) (τ k) (V k) (p k) (hV k) (hp₁ k)
  have hprice := (div_lt_iff₀ (hpos k)).mp hsmall
  have hlplus := hmax plus hpr hpd
  have hlminus := hmax minus hmr hmd
  refine (show (1 / 2 : ℝ) = 1 - 1 / 2 by norm_num).le.trans (htest.trans
    (probabilityOf_mono fun z hz => ?_))
  obtain ⟨hc, hec⟩ := hz ((t k).slots * c) hcl
  obtain ⟨hp, hep⟩ := hz ((t k).slots * plus) hpl
  obtain ⟨hm, hem⟩ := hz ((t k).slots * minus) hml
  refine ⟨hc, hp, hm, ?_, ?_⟩
  · linarith only [(abs_le.mp hec).1, (abs_le.mp hep).2, hlplus, hprice]
  · linarith only [(abs_le.mp hec).1, (abs_le.mp hem).2, hlminus, hprice]

end NumericalMaximum

end QG.Scalar.Records
