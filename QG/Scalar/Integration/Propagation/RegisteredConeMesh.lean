import QG.Scalar.Integration.Propagation.RegisteredConeStages
import QG.Scalar.Scattering.UpperClock.Calibration.PaidTrialMesh
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinRoundedWitness
import QG.Scalar.Fields.Newton.Activation.NewtonTaperPrice

/-! Pay the inverse angular width only after selecting the controlled
Einstein polynomials. Use the same onsets for the trial, both clocks
and every subsequent subpower estimate. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.RegisteredContinuation

open ScalarModel Recognition Canonical Canonical.CellRegion Canonical.RadialDelay Scattering Fields

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

/-- The exponent also covers arbitrary fixed powers of the cost of
differentiating the angular cutoff. -/
def coneWidthPrice (F : Profiles) (j : ℕ) : ℝ := (1 + (F.epsilon j)⁻¹) ^ (j+1)

theorem cone_taper_subpower (F : Profiles) {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ j : ℕ, Real.exp ((j : ℝ)^4) ≤ B*L →
      coneWidthPrice F j ≤ B*L →
      newtonTaperPrice j ≤ L^δ ∧ 1 + (F.epsilon j)⁻¹ ≤ L^δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / δ)
  have hn₀ : n ≠ 0 := by
    have h : (0 : ℝ) < n := lt_trans (by positivity) hn
    exact Nat.ne_of_gt (by exact_mod_cast h)
  filter_upwards [eventually_ge_atTop (max 1 B), newton_taper_subpower hB hδ,
    (tendsto_rpow_atTop hδ).eventually_ge_atTop (1 + (F.epsilon n)⁻¹)] with L hL hT hLarge
  intro j hExp hWidth
  refine ⟨(hT j hExp).1, ?_⟩
  rcases le_total j n with h | h
  · exact (add_le_add le_rfl (inv_anti₀ (F.epsilon_pos n) (F.epsilon_decreasing h))).trans hLarge
  have hOne := (le_max_left _ _).trans hL
  have hpos := zero_lt_one.trans_le hOne
  have hδn : 2 ≤ δ * n := (div_le_iff₀' hδ).mp hn.le
  apply le_of_pow_le_pow_left₀ hn₀ (Real.rpow_nonneg hpos.le _)
  calc
    _ ≤ coneWidthPrice F j :=
      pow_le_pow_right₀ (le_add_of_nonneg_right (inv_nonneg.mpr (F.epsilon_pos j).le))
        (h.trans (Nat.le_succ _))
    _ ≤ B * L := hWidth
    _ ≤ L ^ 2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hL) hpos.le
    _ ≤ (L ^ δ) ^ n := by
      rw [← Real.rpow_mul_natCast hpos.le]
      simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hOne hδn

/-- The kernels and both polynomials are available before specifying
the local shell constants. The window costs may in turn depend on
the selected profile. The thresholds hold at every active radius. -/
theorem exists_paid_cone_stages {c : Constants} (x : Realized c) (C₀ : ℝ) :
    ∃ b₀ > 0, ∃ a₀ > 0, ∃ bmin > 0,
      ∀ {a : ℝ} (ha : 0 < a), a ≤ a₀ → a ≤ 4 →
      ∀ (b L : ℕ → ℝ) (J : ℕ) (hJ : 3 ≤ J) (hb : ∀ j ≥ J, 0 < b j),
      (∀ j ≥ J, bmin ≤ b j) →
      ∀ (hbj : ∀ j ≥ J, b j ≤ (j : ℝ)^18) (hL : ∀ j ≥ J, 0 < L j),
      ∃ S : ∀ j : {j : ℕ // J ≤ j},
        TrialOrderedGramStageData x trialProfiles ha C₀ b₀ (c.mass/4800) (hJ.trans j.property)
          (hb j j.property) (hbj j j.property) (hL j j.property) (trialOrderedEinsteinTerms c j),
      (∀ j, (S j).controls) ∧
      ∀ K cap : {j : ℕ // J ≤ j} → ℝ, (∀ j, 0 < cap j) →
      ∃ (F : Profiles) (T : ∀ j : {j : ℕ // J ≤ j},
        TrialOrderedGramStageData x F ha C₀ b₀ (c.mass/4800) (hJ.trans j.property)
          (hb j j.property) (hbj j j.property) (hL j j.property) (trialOrderedEinsteinTerms c j)),
      F.step = trialProfiles.step ∧ F.turn = trialProfiles.turn ∧ F.lambda = trialProfiles.lambda ∧
      F.epsilon ≤ trialProfiles.epsilon ∧
      (∀ j, (T j).controls ∧ (T j).saturation = (S j).saturation ∧
        (T j).slack = (S j).slack ∧ (T j).onset = (S j).onset ∧
        F.epsilon j < cap j ∧
        ∀ t, 0 < t → t ≤ F.epsilon j →
          K j * Real.sqrt t * Real.log (2 / t) ^ 2 ≤ coneJetPrice j) ∧
      ∀ {B εM high δ : ℝ}, 0 < B → 0 < εM → 0 < high → δ ∈ Ioo 0 1 →
      ∀ (fastStart : ℕ) (floor : ℝ) (cost : ℕ → ℝ),
      ∃ (W : Windows) (M : RadialDelay.UpperMesh) (C : CellReserve.Blocks M),
        W.high = high ∧ W.δ = δ ∧ W.fastStart = fastStart ∧
        (∀ r, 3 ≤ W.stage r) ∧ TrialOnsets W ∧ M.B = B ∧ M.ε = εM ∧ C.a = a ∧
        1 ≤ C.Eres ∧ floor < C.Eres ∧ 4 / c.mass ≤ C.Eres ∧
        16 ≤ C.Eres ∧ 16/a ≤ C.Eres ∧
        (∀ r ≥ C.Eres, (W.stage r : ℝ) ≤ 1 + Real.log (1+r)) ∧
        ∀ r ≥ scale C.trialPower, ∃ hj : J ≤ W.stage r, let j := ⟨W.stage r,hj⟩
          (T j).onset ≤ r ∧
          trialOrderedGramCutWidth c j 1 (T j).saturation (T j).slack (j.val ^ 4) ≤ r ∧
          Real.exp ((j.val : ℝ)^4) ≤ r ∧ coneWidthPrice F j ≤ r ∧ cost j ≤ r := by
  have hε : 0 < c.mass / 4800 := div_pos (planck_pos c) (by norm_num)
  obtain ⟨b₀,hb₀,a₀,ha₀,bmin,hmin,hStages⟩ :=
    exists_controlledGramStageFamily x trialProfiles C₀ (trialPhysicalLogCutoff c) hε
  refine ⟨b₀,hb₀,a₀,ha₀,bmin,hmin,?_⟩
  intro a ha ha₀' h4 b L J hJ hb hbmin hbj hL
  obtain ⟨S,ctrl⟩ := hStages ha ha₀' b L (trialOrderedEinsteinTerms c) J hJ hb hbmin hbj hL
  refine ⟨S,ctrl,?_⟩
  intro K cap hcap
  obtain ⟨F,T,hStep,hTurn,hLambda,hSmall,hT⟩ :=
    exists_cone_stages (hJ := hJ) (hb := hb) (hbj := hbj) (hL := hL) S ctrl K cap hcap
  refine ⟨F,T,hStep,hTurn,hLambda,hSmall,hT,?_⟩
  intro B εM high δ hB hεM hhigh hδ fastStart floor cost
  let price (j : {j : ℕ // J ≤ j}) := max (T j).onset
    (max (trialOrderedGramCutWidth c j 1 (T j).saturation (T j).slack (j.val ^ 4))
      (max (Real.exp ((j.val : ℝ)^4)) (max (coneWidthPrice F j) (cost j))))
  obtain ⟨W,M,C,hHigh,hδ',hFast,hStage,hOnsets,hMB,hMε,hCa,hRes,hFloor,hSlow,hPay⟩ :=
    exists_paidTrialMesh J hJ price ⟨ha,h4⟩ hB hεM hhigh hδ fastStart
      (max (max floor (4 / c.mass)) (max 16 (16/a)))
  obtain ⟨⟨hf,hm⟩,h16,hSoft⟩ := (show (floor < C.Eres ∧ 4 / c.mass < C.Eres) ∧
      16 < C.Eres ∧ 16/a < C.Eres by simpa only [max_lt_iff] using hFloor)
  refine ⟨W,M,C,hHigh,hδ',hFast,hStage,hOnsets,hMB,hMε,hCa,hRes,hf,hm.le,
    h16.le,hSoft.le,hSlow,?_⟩
  intro r hr
  obtain ⟨hj,h⟩ := hPay r hr
  exact ⟨hj, by simpa only [price, max_le_iff] using h⟩

end QG.Scalar.Integration.RegisteredContinuation
