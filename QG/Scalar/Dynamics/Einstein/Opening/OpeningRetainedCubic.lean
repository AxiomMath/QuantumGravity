import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadJointSingle

/-! Exact joint-core translation on all shells below the opening ceiling. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral Radiation
open private broad_retained_middle from QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadRetained

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {c : Constants} {N : ℕ}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ (movingEnergyCore Jc)

private theorem opening_retained_cubic_regime (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) {L : ℕ → ℝ} {i : ℕ → ℕ} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y) (hp : BroadPrices w L y)
    (hw : ∀ᶠ n in atTop, BroadLowPrice (L n) (toAmp c (y n)))
    {k : ℕ} (hk : 1 ≤ k) (hi : ∀ᶠ n in atTop, r (w.d+i n) ≤ (L n^k)^32)
    (hRegime : (∀ᶠ n in atTop, r (w.d+i n) ≤ L n^32) ∨
      (∀ᶠ n in atTop, L n^32 ≤ r (w.d+i n))) :
    ∃ M : ℕ → EndJ, BroadJointCubic C w i L y M := by
  obtain ⟨_, _, _, _, V, Q, _, _, hCoeffs⟩ :=
    broad_joint_coefficients C w hL hy (fun _ => 0) i
  rcases hRegime with hMiddle | hExtreme
  · obtain ⟨T, _, _, _, _, hM⟩ := broad_retained_middle C w hL hp hMiddle hCoeffs
    exact ⟨fun n => newtonCubicNormal (L n)
      (newtonCubicScalar C w (i n) (L n) (toAmp c (y n)) / L n^2)
      (newtonCubicLine c (L n) (V n)) (Q n) (T n), hM⟩
  · have hStage := broad_precision_stage hL w hk hi
    have hCenter := ((hL.eventually_gt_atTop 0).and (hy.smooth.and hw)).mono fun n hn =>
      broad_precision_low w hn.1 hn.2.1.2 hn.2.2 (i n)
    obtain ⟨M, hM, _⟩ := broad_extreme_sandwich C w hL hExtreme hStage hCenter hCoeffs
    exact ⟨M, hM⟩

/-- Keep each index in a cofinal set and replace every other index by a
later member of the set. -/
private theorem opening_cofinal_reindex {P : ℕ → Prop} (hP : ∃ᶠ n in atTop, P n) :
    ∃ g : ℕ → ℕ, Tendsto g atTop atTop ∧ (∀ n, P (g n)) ∧ ∀ n, P n → g n = n := by
  classical
  choose f hAfter hIn using frequently_atTop.mp hP
  let g n := if P n then n else f n
  refine ⟨g, tendsto_atTop.mpr fun a => (eventually_ge_atTop a).mono ?_, ?_, ?_⟩
  · intro n hn
    by_cases h : P n
    · simpa only [g, ite_eq_left h] using hn
    · simpa only [g, ite_eq_right h] using hn.trans (hAfter n)
  · intro n
    by_cases h : P n
    · simpa only [g, ite_eq_left h] using h
    · simpa only [g, ite_eq_right h] using hIn n
  · intro n hn
    exact ite_eq_left hn

/-- Any sequence of retained shells below the polynomial ceiling has a
controlled cubic with its exact translation on the joint core. -/
theorem opening_retained_cubic (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    {L : ℕ → ℝ} {i : ℕ → ℕ} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y) (hp : BroadPrices w L y)
    (hw : ∀ᶠ n in atTop, BroadLowPrice (L n) (toAmp c (y n)))
    {k : ℕ} (hk : 1 ≤ k) (hi : ∀ᶠ n in atTop, r (w.d+i n) ≤ (L n^k)^32) :
    ∃ M : ℕ → EndJ, BroadJointCubic C w i L y M := by
  classical
  let P n := r (w.d+i n) ≤ L n^32
  by_cases hMiddle : ∀ᶠ n in atTop, P n
  · exact opening_retained_cubic_regime C w hL hy hp hw hk hi (.inl hMiddle)
  by_cases hExtreme : ∀ᶠ n in atTop, ¬ P n
  · exact opening_retained_cubic_regime C w hL hy hp hw hk hi
      (.inr (hExtreme.mono fun _ hn => le_of_lt (lt_of_not_ge hn)))
  have hMiddleOften : ∃ᶠ n in atTop, P n := by
    simpa only [not_not] using not_eventually.mp hExtreme
  obtain ⟨f, hf, hfMiddle, hfFix⟩ := opening_cofinal_reindex hMiddleOften
  obtain ⟨g, hg, hgExtreme, hgFix⟩ := opening_cofinal_reindex (not_eventually.mp hMiddle)
  obtain ⟨M, hM⟩ := opening_retained_cubic_regime C w (i := i ∘ f) (hL.comp hf)
    (hy.comp hf) (hp.comp hf) (hf.eventually hw) hk (hf.eventually hi)
    (.inl (.of_forall hfMiddle))
  obtain ⟨A, hA⟩ := opening_retained_cubic_regime C w (i := i ∘ g) (hL.comp hg)
    (hy.comp hg) (hp.comp hg) (hg.eventually hw) hk (hg.eventually hi)
    (.inr (.of_forall fun n => le_of_lt (lt_of_not_ge (hgExtreme n))))
  refine ⟨fun n => if P n then M n else A n, ⟨?_, ?_⟩⟩
  · intro v hv m ξ hξ
    obtain ⟨B, hB, hMBound⟩ := hM.controlled (v ∘ f) (broad_joint_select hv hf) m ξ hξ
    obtain ⟨D, _, hABound⟩ := hA.controlled (v ∘ g) (broad_joint_select hv hg) m ξ hξ
    refine ⟨max B D, hB.trans (le_max_left _ _), ?_⟩
    filter_upwards [hMBound, hABound, hL.eventually_gt_atTop 0] with n hMn hAn hLn
    by_cases hn : P n
    · obtain ⟨z, hz, hBound⟩ := hMn
      simp only [Function.comp_apply, hfFix n hn] at hz hBound
      simp only [ite_eq_left hn]
      exact ⟨z, hz, hBound.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hLn.le _))⟩
    · obtain ⟨z, hz, hBound⟩ := hAn
      simp only [Function.comp_apply, hgFix n hn] at hz hBound
      simp only [ite_eq_right hn]
      exact ⟨z, hz, hBound.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hLn.le _))⟩
  · filter_upwards [hM.translates, hA.translates] with n hMn hAn
    intro v
    by_cases hn : P n
    · simpa only [Function.comp_apply, hfFix n hn, ite_eq_left hn] using hMn v
    · simpa only [Function.comp_apply, hgFix n hn, ite_eq_right hn] using hAn v

end QG.Scalar.Dynamics.Einstein
