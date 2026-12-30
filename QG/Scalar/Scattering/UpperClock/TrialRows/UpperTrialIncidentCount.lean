import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedCount
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalCoarseMesh

/-! The actual stage schedule can pay the small-leg margin on every dyad
meeting a coarse compression. -/

noncomputable section
open MeasureTheory Set QG.Recognition

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellRegion Canonical.RadialDelay
open Canonical.CellReserve (Blocks coarseEdge)

private theorem reserveCoarseEdge_mono (first : ℤ) :
    Monotone (coarseEdge first) := by
  intro i j hij
  unfold coarseEdge
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- A bounded incident dyad sees only active legs above the frozen small-leg
cut, provided the selected stage has paid the exponential price. -/
theorem trialIncidentSmallLegThreshold {c : Constants} {M : Canonical.RadialDelay.UpperMesh}
    (B : Blocks M) {a : ℝ} (ha : 0 < a) (hFloor : 16/a ≤ B.Eres)
    (j i k : ℕ) (hPay : Real.exp ((k : ℝ)^4) ≤ scale i)
    (hIncident : (c.mass*a) * scale i / 2 ≤ 32 * trialPhysicalCoarseEdge c B (B.block j)) :
    scale i * (B.d j)^(-4 : ℤ) ≤ Real.exp (-(k : ℝ)^4) := by
  let r := scale i
  let b := B.d j
  have hr : 0 < r := by unfold r scale; positivity
  have hb : 0 < b := by unfold b Blocks.d coarseEdge; positivity
  have hm : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  have hB : 4*B.Eres ≤ b := B.firstUpper.trans (reserveCoarseEdge_mono B.firstPower (Nat.zero_le _))
  have hFloor' : 16 ≤ B.Eres*a := (div_le_iff₀ ha).mp hFloor
  have hAb : 64 ≤ a*b := by
    have hm := mul_le_mul_of_nonneg_left hB ha.le
    nlinarith only [hFloor',hm]
  have hInc : a*r ≤ 64*b := by
    have h := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hIncident
    change c.mass*a*r ≤ 32 * (c.mass*b) * 2 at h
    apply le_of_mul_le_mul_left _ hm
    calc
      c.mass * (a*r) = c.mass*a*r := by ring
      _ ≤ 32 * (c.mass*b) * 2 := h
      _ = c.mass * (64*b) := by ring
  have hrb : r ≤ b^2 := by
    apply le_of_mul_le_mul_left _ ha
    have h := mul_le_mul_of_nonneg_right hAb hb.le
    nlinarith only [hInc,h]
  have hSq : r*r ≤ b^4 := by
    have h := mul_le_mul hrb hrb hr.le (sq_nonneg b)
    nlinarith only [h]
  change r * b ^ (-4 : ℤ) ≤ Real.exp (-(k : ℝ)^4)
  rw [show (-4 : ℤ) = -(4 : ℤ) by rfl, zpow_neg,
    show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast, Real.exp_neg, ← div_eq_mul_inv]
  refine (show r / b^4 ≤ r⁻¹ from ?_).trans ((inv_le_inv₀ hr (Real.exp_pos _)).mpr hPay)
  rw [← one_div]
  apply (div_le_div_iff₀ (by positivity) hr).mpr
  simpa only [one_mul] using hSq

variable {c : Constants} (x : Realized c) {M : Canonical.RadialDelay.UpperMesh} (d : Design c M)
  {a : ℝ} {m : ℕ} (A : Data x d.windows a m) {C₀ b₀ ε : ℝ}
  (b L : ℕ → ℝ) (ps : ℕ → List TrialRealTaylorTerm) {J : ℕ} (hJ : 3 ≤ J)
  (hb : ∀ j ≥ J, 0 < b j) (hbj : ∀ j ≥ J, b j ≤ (j : ℝ)^18) (hL : ∀ j ≥ J, 0 < L j)
  (S : ∀ j : {j : ℕ // J ≤ j}, TrialOrderedGramStageData x A.profiles A.a_pos C₀ b₀ ε
    (hJ.trans j.property) (hb j j.property) (hbj j j.property) (hL j j.property) (ps j))
  (hpay : ∀ i ≥ m, ∃ hj : J ≤ d.windows.stage (scale i),
    (S ⟨d.windows.stage (scale i), hj⟩).onset ≤ scale i)

/-- The selected soft middle commutes with the physical frozen count class
on each incident dyad. -/
theorem trialOrderedGramDyadic_legCount (B : Blocks M) (hFloor : 16/a ≤ B.Eres)
    (hScale : ∀ i ≥ m, Real.exp ((d.windows.stage (scale i) : ℝ)^4) ≤ scale i)
    (j i : ℕ) (I : Set ℕ)
    (hIncident : (c.mass*a) * scale i / 2 ≤ 32 * trialPhysicalCoarseEdge c B (B.block j)) :
    Commute (trialOrderedGramDyadic x d A b L ps hJ hb hbj hL S hpay i)
      (shellLegCountProjection x (trialSmallLegRegion_measurable c (B.d j)) I) := by
  unfold trialOrderedGramDyadic
  split_ifs with hi
  · let k := d.windows.stage (scale i)
    let hk := (hpay i hi).choose
    let T := S ⟨k, hk⟩
    have hr : 1 ≤ scale i := T.onset_le.trans (hpay i hi).choose_spec
    have ht := trialIncidentSmallLegThreshold B A.a_pos hFloor j i k (hScale i hi) hIncident
    exact trialOrderedGramSoft_legCount x I A.profiles k (hJ.trans hk) A.a_pos hr
      (hb k hk) (hbj k hk) T.saturation T.slack (L k) (hL k hk) (ps k) ht
  · exact Commute.zero_left _

end QG.Scalar.Scattering
