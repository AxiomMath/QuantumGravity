import QG.Scalar.BlackHoles.Records.Histories.ThermalMassWindow
import QG.Scalar.BlackHoles.Records.Histories.ThermalScheduleBounds

/-! Entry to the low-mass phase on the actual rounded calendar. -/

noncomputable section
open Filter
open scoped Classical Topology

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- First completed round whose calendar reaches the thermal endpoint. -/
def thermalEndRound : ℕ := ⌈(t.endDate - 120) * R ^ 2 / τ₀ d⌉₊

theorem thermalFinalPrefix_le_endRound (hR : 0 < R) :
    thermalFinalPrefix t ≤ t.slots * thermalEndRound t := by
  have hstep : 0 < thermalSlotStep t := by
    unfold thermalSlotStep
    have hτ : 0 < τ₀ d :=
      div_pos (by positivity) (mul_pos (by linarith [d.positive.2.2.2.2.1.1]) d.positive.2.1)
    exact div_pos (div_pos hτ (sq_pos_of_pos hR)) (Nat.cast_pos.mpr t.nonempty)
  have hτ : 0 < τ₀ d :=
    div_pos (by positivity) (mul_pos (by linarith [d.positive.2.2.2.2.1.1]) d.positive.2.1)
  have hround := Nat.le_ceil ((t.endDate - 120) * R ^ 2 / τ₀ d)
  have hdiv := (div_le_iff₀ hτ).mp hround
  have hdate : t.endDate ≤ thermalPrefixDate t (t.slots * thermalEndRound t) := by
    rw [thermalPrefixDate_eq_slotStep, Nat.cast_mul]
    have he : (t.slots : ℝ) * (thermalEndRound t : ℝ) * thermalSlotStep t =
        (thermalEndRound t : ℝ) * τ₀ d / R ^ 2 := by
      unfold thermalSlotStep
      field_simp [hR.ne', (Nat.cast_pos.mpr t.nonempty : (0 : ℝ) < t.slots).ne']
    rw [he]
    have hh := (le_div_iff₀ (sq_pos_of_pos hR)).mpr hdiv
    change t.endDate - 120 ≤ (thermalEndRound t : ℝ) * τ₀ d / R ^ 2 at hh
    linarith only [hh]
  have hf := (thermalPrefixDate_le_endDate_iff t hR _).mpr le_rfl
  rw [thermalPrefixDate_eq_slotStep] at hf hdate
  exact_mod_cast (le_of_mul_le_mul_right (le_of_add_le_add_left (hf.trans hdate)) hstep :
    (thermalFinalPrefix t : ℝ) ≤ (t.slots * thermalEndRound t : ℕ))

/-- At the rounded thermal endpoint the level is below the cap at twice
the design floor, with exponential failure in the squared radius. -/
theorem thermalEndRound_entry_uniform {F : Barrier} {d : Mesh} {M B : ℝ}
    (hM : d.θ ≤ M) (hB : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in atTop, ∀ {s₀ : ℕ} (t : Schedule F d R s₀),
      massLevel d R s₀ / R ≤ M → (t.rounds : ℝ) ≤ B * R ^ 2 →
      pathEventWeight t (fun π => thermalMassFloor d (2 * d.θ) R <
        prior t π (t.slots * thermalEndRound t)) ≤
        (thermalFinalPrefix t + 1 : ℝ) * (2 * Real.exp (-(c * R ^ 2))) := by
  have hθ := d.positive.2.2.2.1.1
  obtain ⟨ε, W, K, ηmax, hε, _, hK, hη, hwin⟩ :=
    thermalMassWindow_allPrefixes_uniform (F := F) (d := d)
      (show 0 < d.θ / 2 by positivity) (show d.θ / 2 < d.θ by linarith) hM hB
  obtain ⟨C, hC, hflow⟩ := thermalFinalPrefix_flow_uniform d F hM
  let η := min ηmax (d.θ / (4 * (B * Real.exp W)))
  have hη₀ : 0 < η := lt_min hη (by positivity)
  let c := η ^ 2 * B / (4 * K)
  have hc : 0 < c := by dsimp [c]; positivity
  have hscale : ∀ᶠ R : ℝ in atTop, C + ε * Real.exp W ≤ (d.θ / 2) * R ^ 2 :=
    (tendsto_const_mul_pow_atTop (by decide) (half_pos hθ)).eventually
      (eventually_ge_atTop _)
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hwin, hscale] with R hR hwin hscale
  intro s₀ t hstart hround
  let m := thermalFinalPrefix t
  let cap := thermalMassFloor d (2 * d.θ) R
  have hηd : η * (B * Real.exp W) ≤ d.θ / 4 := by
    have hh := (le_div_iff₀ (show 0 < 4 * (B * Real.exp W) by positivity)).mp
      (show η ≤ d.θ / (4 * (B * Real.exp W)) from min_le_right _ _)
    linarith only [hh]
  obtain ⟨hlo, hhi⟩ := hflow t hR hstart
  have hRef : thermalPrefixReference t m ≤ d.θ * R ^ 2 + C := by
    have hh := (le_div_iff₀ (sq_pos_of_pos hR)).mp hhi
    change R ^ 2 * t.flow (thermalPrefixDate t m) ≤ _
    nlinarith only [hh]
  have hcap : (2 * d.θ) * R ^ 2 ≤ d.δ * (cap : ℝ) := by
    have h : (2 * d.θ) * R ^ 2 / d.δ ≤ (cap : ℝ) := Nat.le_ceil _
    simpa only [mul_comm d.δ] using (div_le_iff₀ d.positive.2.1).mp h
  have hηR := mul_le_mul_of_nonneg_right hηd (sq_nonneg R)
  have hbudget : thermalPrefixReference t m + (η * (B * R ^ 2) + ε) * Real.exp W ≤
      d.δ * (cap : ℝ) := by
    calc
      _ = thermalPrefixReference t m + η * (B * Real.exp W) * R ^ 2 + ε * Real.exp W := by ring
      _ ≤ (2 * d.θ) * R ^ 2 := by nlinarith only [hRef, hηR, hscale, mul_nonneg hθ.le (sq_nonneg R)]
      _ ≤ _ := hcap
  have htail := hwin t hstart hround (thermalFinalPrefix_le_total t hR)
    ((thermalPrefixDate_le_endDate_iff t hR _).mpr le_rfl) (sub_nonneg.mp hlo) hη₀.le (min_le_left _ _)
  have hEvent : pathEventWeight t (fun π => cap < prior t π (t.slots * thermalEndRound t)) ≤
      (m + 1 : ℝ) * (2 * Real.exp (-(η ^ 2 * (B * R ^ 2) / (4 * K)))) := by
    refine (pathEventWeight_mono t hR ?_).trans htail
    intro π _ hπ
    have hp := hπ.trans_le (prior_antitone t π (thermalFinalPrefix_le_endRound t hR))
    have hp' := mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hp) d.positive.2.1
    refine ⟨⟨m, Nat.lt_succ_self m⟩, Or.inr ?_⟩
    exact (by linarith only [hbudget, hp'] :
      (η * (B * R ^ 2) + ε) * Real.exp W <
        d.δ * (prior t π m : ℝ) - thermalPrefixReference t m).trans_le (le_abs_self _)
  have he : η ^ 2 * (B * R ^ 2) / (4 * K) = c * R ^ 2 := by unfold c; ring
  rwa [he] at hEvent

end QG.Scalar.Records
