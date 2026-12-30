import QG.Scalar.Fields.Occupation.ScalarConversionStage
import QG.ScalarModel.BlackHoles.ClockScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The fixed scalar dyads on the high-energy tail of the moving square partition. -/

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace QG.Scalar.Integration.RegisteredConversionWindow

open ScalarModel ScalarModel.BH
open Fields.ScalarConversion

set_option autoImplicit false

/-- On a fixed conversion dyad the large stage contains its entire incident band,
and the physical frequency floor also holds throughout the outgoing annulus. -/
structure Window (c : Constants) (a B : ℝ) (j : ℕ) : Prop where
  stage_one_le : 1 ≤ B
  weight : stageWeight B j = 1
  label : j ∈ stageLabels B
  band : stageBand c a B j = lowBand a j
  incident : ∀ ⦃p : Space3⦄, p ∈ lowBand a j → B ^ (-(1 / 8) : ℝ) ≤ frequency c p
  outgoing : ∀ ⦃p : Space3⦄, p ∈ annulus a j → B ^ (-(1 / 8) : ℝ) ≤ frequency c p

private theorem eventually_window (c : Constants) {a : ℝ} (ha : 0 < a) (j : ℕ) :
    ∀ᶠ B : ℝ in atTop, Window c a B j := by
  have hLength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hLow : 0 < lowLower a j := by unfold lowLower; positivity
  have hFreq : 0 < c.length * lowLower a j := mul_pos hLength hLow
  have hScale : Tendsto stageScale atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp
      (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop 2 tendsto_id))
  have hFloor : Tendsto (fun B : ℝ => B ^ (-(1 / 8) : ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hScale.eventually (eventually_ge_atTop ((2 : ℝ) ^ j)),
    hFloor.eventually (eventually_lt_nhds hFreq)] with B hB hS hF
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hWeight := stageWeight_plateau hB₀ hS
  have hLabel : j ∈ stageLabels B := by
    by_contra hj
    exact one_ne_zero (hWeight.symm.trans (stageWeight_zero_outside hB₀ hj))
  have hIncident {p : Space3} (hp : p ∈ lowBand a j) :
      B ^ (-(1 / 8) : ℝ) ≤ frequency c p :=
    hF.le.trans (mul_le_mul_of_nonneg_left hp.1.le hLength.le)
  have hBand : stageBand c a B j = lowBand a j :=
    subset_antisymm inter_subset_left fun _ hp => ⟨hp, hIncident hp⟩
  have hOutgoing {p : Space3} (hp : p ∈ annulus a j) :
      B ^ (-(1 / 8) : ℝ) ≤ frequency c p := by
    have hLowUpper : lowLower a j ≤ a := by
      unfold lowLower
      exact mul_le_of_le_one_left ha.le (pow_le_one₀ (by norm_num) (by norm_num))
    have hNorm : lowLower a j ≤ ‖p‖ := by
      have hAnn : annulusLower a j < ‖p‖ := hp.1
      unfold annulusLower at hAnn
      linarith only [hLowUpper, hAnn, ha]
    exact hF.le.trans (mul_le_mul_of_nonneg_left hNorm hLength.le)
  exact ⟨hB, hWeight, hLabel, hBand, @hIncident, @hOutgoing⟩

/-- A single stage cutoff works for the prescribed finite set of conversion labels. -/
theorem commonStage (c : Constants) {a : ℝ} (ha : 0 < a) (labels : Finset ℕ) :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ B ≥ B₀, ∀ j ∈ labels, Window c a B j := by
  have hAll : ∀ᶠ B : ℝ in atTop, ∀ j ∈ labels, Window c a B j :=
    (eventually_all_finset labels).2 fun j _ => eventually_window c ha j
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.1 hAll
  exact ⟨max 1 B₀, le_max_left .., fun B hB => hB₀ B ((le_max_right ..).trans hB)⟩

/-- Every window with nonzero moving weight is above the common cutoff. The
normalized frozen angle is exactly one on the same energy tail for every label. -/
theorem movingAngle (s : Schedule) (c : Constants) {a : ℝ} (ha : 0 < a) (labels : Finset ℕ) :
    ∃ E₀ : ℝ, 0 ≤ E₀ ∧ ∀ E ≥ E₀, ∀ j ∈ labels,
      (∀ k, s.χ k E ≠ 0 → Window c a (r k) j) ∧
      HasSum (fun k => s.χ k E ^ 2 * stageWeight (r k) j) 1 := by
  obtain ⟨B₀, hB₀, hWindow⟩ := commonStage c ha labels
  refine ⟨max (2 * B₀) (2 * r s.floor), ?_, ?_⟩
  · exact (by linarith only [hB₀] : 0 ≤ 2 * B₀).trans (le_max_left ..)
  intro E hE j hj
  have hHigh : 2 * B₀ ≤ E := (le_max_left ..).trans hE
  have hUnit : 2 * r s.floor ≤ E := (le_max_right ..).trans hE
  have hActive (k : ℕ) (hk : s.χ k E ≠ 0) : Window c a (r k) j := by
    have hSupport := (s.support k).2.1 (subset_tsupport _ (Function.mem_support.mpr hk))
    exact hWindow (r k) (by linarith only [hHigh, hSupport.2]) j hj
  refine ⟨hActive, ?_⟩
  let term (k : ℕ) : ℝ := s.χ k E ^ 2 * stageWeight (r k) j
  have hTerm (k : ℕ) : (s.χ k E)^2 = term k := by
    by_cases hk : s.χ k E = 0
    · simp [term, hk]
    · simp [term, (hActive k hk).weight]
  have hTail : HasSum (fun k => term (k + s.floor)) 1 :=
    (s.unit E hUnit).congr_fun fun k => (hTerm (k + s.floor)).symm
  have hHead : ∑ k ∈ Finset.range s.floor, term k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hInactive := s.inactive.1 k (Finset.mem_range.mp hk)
    simp [term, hInactive]
  simpa only [hHead, add_zero] using (hasSum_nat_add_iff (f := term) s.floor).mp hTail

/-- Both staged transfer orientations have their full dyad amplitude. -/
theorem Window.transfers {c : Constants} {a B : ℝ} {j : ℕ} (h : Window c a B j)
    (ha : 0 < a) (η : MomentumL2) :
    stageTransfer c ha B (stageSource c a B j η) = stageDyad c ha B j η ∧
    (stageTransfer c ha B).adjoint (stageDyad c ha B j η) = stageSource c a B j η := by
  have hB : 0 ≤ B := zero_le_one.trans h.stage_one_le
  exact ⟨by simpa only [h.weight, one_smul] using stageTransfer_onDyad c ha hB j η,
    by simpa only [h.weight, one_smul] using stageTransfer_adjoint_onDyad c ha hB j η⟩

end QG.Scalar.Integration.RegisteredConversionWindow
