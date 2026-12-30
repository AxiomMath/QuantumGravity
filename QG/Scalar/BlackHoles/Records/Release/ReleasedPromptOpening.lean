import QG.Scalar.BlackHoles.Records.Release.ReleasedPromptSchedule
import QG.Scalar.BlackHoles.Records.Release.ReleasedPromptOptics
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinStoppedPromptOpening

/-! A uniform stopped-prompt estimate on the physical opening, independent
of the order used in the smooth-symbol comparison. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.OldPrompt QG.Canonical.ReleasedColumn
open QG.Scalar.Barriers
open QG.Scalar.Integration
open QG.Scalar.Evaporation.ClockJoinStoppedPrompt
open QG.Scalar.Evaporation.ClockJoinStoppedPromptTransmission
open QG.Scalar.Evaporation.ClockJoinStoppedPromptOpening
open QG.Scalar.Evaporation.ClockJoinStoppedPromptDiagonal

namespace QG.Scalar.Records

open private stoppedDifference_sq_eq from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinStoppedPromptTransmission

theorem release_promptWeight_bounds {s : Schedule} {l : Tag}
    (h : QG.Canonical.BH.valid s l) : 0 ≤ promptWeight l ∧ promptWeight l ≤ r l.1 ^ 2 := by
  obtain ⟨ht,hp,hm,_⟩ := label_factors h
  have hu : total l ≤ 2.1 * r l.1 := h.2.1.2
  have hM : M l ≤ total l := mul_le_of_le_one_right ht.le (by linarith)
  have hr : 0 ≤ r l.1 := by unfold r; positivity
  unfold promptWeight
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (2.1 * r l.1) * (2.1 * r l.1) * (1/16) :=
      mul_le_mul (mul_le_mul (hM.trans hu) hu ht.le (by positivity))
        (min_le_right _ _) hp (by positivity)
    _ ≤ _ := by nlinarith [sq_nonneg (r l.1)]

private theorem moment_ratio {w E u : ℝ} (hw : w ≤ u ^ 2) (hE : 0 ≤ E)
    (hu : 0 < u) {k : ℕ} (h : 2 ^ (2*(k+2)) * E ≤ u) :
    w * (E / (u/2) ^ (2*(k+2))) ≤ (u ^ (2*k+1))⁻¹ := by
  rw [div_pow, div_div_eq_mul_div, ← mul_div_assoc, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm E]
  calc
    _ ≤ u ^ 2 * u * u ^ (2*k+1) := by
      gcongr
    _ = _ := by rw [← pow_succ, ← pow_add]; congr 1; omega

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
  {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System field f J F}
  (I : QG.Canonical.BH.Inputs B)
  (hFloor : releasePromptFloor B.designs ≤ B.clock.s.floor)
  (hWindows : InstalledWindowEquations (B := B) I.released.optical)
  {R : ℝ} (hR : 0 < R) {q : ScalarModel.BH.Front.Fine} (hl : QG.Canonical.BH.valid B.clock.s q.1)
  (s : IdleLaw.Setting) (hAge : joinAge R q.1 = opens s) (hKey : key q.1 = s)

include hFloor hWindows in
/-- No working-age condition at the matched opening. Only the explicit
shutter and the actual pulse's fixed-order derivative energy enter. -/
theorem release_openingExterior_bound (k : ℕ)
    (hCost : 2 ^ (2*(k+2)) * apertureWaveEnergy
      (iteratedDeriv (k+2) (QG.Canonical.BH.Front.pulse I.profile q.1 q.2.2)) ≤ r q.1.1) :
    openingExteriorNorm I hR hl s hAge hKey ^ 2 ≤ (r q.1.1 ^ (2*k+1))⁻¹ := by
  have hFit := releasePromptOptics_fit (B := B) hFloor hl (I.released.optical q.1 hl)
    (hWindows q.1 hl).1 (joinAge R q.1 / M q.1)
  have hp : positiveBand (QG.Canonical.BH.Front.pulse I.profile q.1 q.2.2) :=
    (I.profile.unit _ _ _).1
  have hm := release_synthesis_evenMoment hp (k+2)
  have hj : q.1.1 = s.1 := congrArg Prod.fst hKey
  unfold openingExteriorNorm
  rw [stoppedDifference_sq_eq]
  refine (transmittedPrompt_tail_le_dyadic_moment I (R := R) (q := q) hl s hj
    hFit (2*(k+2)) hm.1).trans ?_
  unfold incidentSample
  rw [hm.2, ← hj]
  exact moment_ratio (release_promptWeight_bounds hl).2 (integral_nonneg fun _ => sq_nonneg _)
    (by unfold r; positivity) hCost

include hFloor hWindows in
/-- All symbol orders and all margins can use the same exterior price.
Both remaining terms are evaluated on the original stopped output. -/
theorem release_openingPromptTimeBudget {χ : Wave} (hχ : Measurable χ)
    (hχ₁ : ∀ t, ‖χ t‖ ≤ 1) (n : ℕ) (margin : ℝ) (k : ℕ)
    (hCost : 2 ^ (2*(k+2)) * apertureWaveEnergy
      (iteratedDeriv (k+2) (QG.Canonical.BH.Front.pulse I.profile q.1 q.2.2)) ≤ r q.1.1) :
    openingPromptTimeBudget I hR hl s hAge hKey hχ hχ₁ n margin ≤
      4 * (r q.1.1 ^ (2*k+1))⁻¹ +
      4 * openingMaskDiscrepancy I hR hl s hAge hKey hχ hχ₁ ^ 2 +
      2 * stoppedSymbolBudget s χ (transmittedPrompt I (R := R) hl) n margin := by
  unfold openingPromptTimeBudget
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (release_openingExterior_bound I hFloor hWindows hR hl s hAge hKey k hCost)
    (by norm_num : (0:ℝ) ≤ 4)) le_rfl) le_rfl

include hFloor hWindows in
/-- A fixed stage schedule pays every inverse power on all active dyads
and every actual readout of each pulse. The selected lists may differ
between adjacent stages. -/
theorem release_openingExterior_uniform {A : ScheduleInputs} (S : StageSchedule A)
    (menu : ℕ → Finset Wave)
    (hTest : ∀ n u, A.test n u → releasePromptTest menu n u)
    (hPick : ∀ᶠ j in atTop, ∀ u z, ∃ m ≤ S.index (r j) + 1, I.profile.pick j u z ∈ menu m)
    (p : ℝ) (_hp : 0 < p) :
    ∀ᶠ R in atTop, ∀ hR : 0 < R, ∀ q : ScalarModel.BH.Front.Fine, active R q.1.1 →
      ∀ hl : QG.Canonical.BH.valid B.clock.s q.1, ∀ s : IdleLaw.Setting,
      ∀ hAge : joinAge R q.1 = opens s, ∀ hKey : key q.1 = s,
      openingExteriorNorm I hR hl s hAge hKey ^ 2 ≤ R ^ (-p) := by
  obtain ⟨k, hk⟩ := exists_nat_ge p
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp hPick
  obtain ⟨u₀,hu₀⟩ := eventually_atTop.mp
    (S.indexEventually.and (S.indexTop.eventually_ge_atTop k))
  filter_upwards [eventually_ge_atTop (4 * r j₀), eventually_ge_atTop (4 * u₀),
    eventually_ge_atTop (16 : ℝ)] with R h₁ h₂ h₃
  intro hR q hAct hl s hAge hKey
  let j := q.1.1
  have hL : R / 4 ≤ r j := hAct.1
  have hj : j₀ ≤ j :=
    (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).le_iff_le.mp
      (show r j₀ ≤ r j by linarith)
  have hr : 4 ≤ r j := by linarith
  obtain ⟨hStage,hk'⟩ := hu₀ (r j) (by linarith)
  obtain ⟨m,hm,hg⟩ := hj₀ j hj (M q.1 / r j) ((Real.sqrt 2 / r j) • q.2.2)
  have ht := hTest _ _ (hStage.2.1 (S.index (r j) + 1) le_rfl).1
  have hCost := ht m (Finset.mem_range.mpr (by omega)) _ hg k (Finset.mem_range.mpr (by omega))
  apply (release_openingExterior_bound I hFloor hWindows hR hl s hAge hKey k hCost).trans
  rw [Real.rpow_neg hR.le, ← one_div, ← one_div]
  apply one_div_le_one_div_of_le (Real.rpow_pos_of_pos hR _)
  calc
    R ^ p ≤ R ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hk
    _ = R ^ k := Real.rpow_natCast _ _
    _ ≤ (r j ^ 2) ^ k := pow_le_pow_left₀ hR.le (by nlinarith [sq_nonneg (r j - 4)]) k
    _ ≤ r j ^ (2*k+1) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by linarith) (Nat.le_succ _)

end QG.Scalar.Records
