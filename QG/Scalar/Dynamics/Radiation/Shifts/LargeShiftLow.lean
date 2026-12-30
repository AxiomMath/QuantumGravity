import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseTTRetained
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftExclusionGuard
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftExclusionHard
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellReturnEnergy

/-! Exclusion of the low faces on a propagated retained column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition
open QG.Canonical QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

open private ttWindow from QG.Scalar.Fields.Probes.Moments.ResponsePhysicalShells
open private frequency_nonneg from QG.Scalar.Fields.Occupation.Rounding
open private impulseHardLegs_mem from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseHard
open private maxTT_common_frequency maxTT_mono tt_retained_support
  tt_retained_old_test tt_retained_carrier_test
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseTTRetained
open private returnShell_energy from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellReturnEnergy

def ShiftLowTest (c : Constants) (K : ℝ) (w : ℝ → ℝ)
    (patch : SpinShellObservable (ResponseRetainedRow → Prop))
    (n : ℕ) (k : Shell n) (σ : Spins n) : Prop :=
  let D := Body.energy c k
  D ≤ K ∨ Guard.B c k ≤ K*D^(3/4 : ℝ) ∨
    (0 < w D ∧ (1/K)*D/w D ≤ Guard.B c k ∧ ∀ i, frequency c (k i) ≤ D/20) ∨
    (∃ i, D/4 < frequency c (k i)) ∨ 8 ≤ (impulseHardLegs c (D/K) k).card ∨
    ((∃ i, D/K < frequency c (k i)) ∧ ∀ i, ¬ patch.value k σ i) ∨
    ResponseMaxTTIn c (Ioi (D^(4/5 : ℝ))) k σ

private theorem lowTest_hard_guard {K E : ℝ} (hK : 0 < K) (hE : (4*K)^4 < E) :
    K*E^(3/4 : ℝ) < E/4 := by
  have hEpos := (show 0 ≤ (4*K)^4 by positivity).trans_lt hE
  have hQuarter : 4*K < E^(1/4 : ℝ) := by
    have h := Real.rpow_lt_rpow (show 0 ≤ (4*K)^4 by positivity) hE
      (by norm_num : (0 : ℝ) < 1/4)
    rw [← Real.rpow_natCast (4*K) 4, ← Real.rpow_mul (by positivity)] at h
    norm_num at h
    exact h
  have h := mul_lt_mul_of_pos_right hQuarter (Real.rpow_pos_of_pos hEpos (3/4 : ℝ))
  rw [← Real.rpow_add hEpos, show (1/4 : ℝ)+(3/4)=1 by norm_num, Real.rpow_one] at h
  linarith only [h]

private theorem lowTest_retained_maxTT (c : Constants) {C R₀ : ℝ} (hC : 1 ≤ C)
    (patch : SpinShellObservable (ResponseRetainedRow → Prop)) (hR₀ : Real.exp 1 ≤ R₀)
    {i : ResponseRetainedRow} {n : ℕ} {k : Shell n} {σ : Spins n}
    (hd : 1 ≤ (2 : ℝ)^i.2.2)
    (hGap : C^2 ≤ ((2 : ℝ)^i.2.2)^(7/10-2/3 : ℝ))
    (ht : responseRetainedTest c C R₀ patch i k σ) :
    ¬ ResponseMaxTTIn c (Ioi (((2 : ℝ)^i.2.2)^(7/10 : ℝ))) k σ := by
  let d : ℝ := 2^i.2.2
  have hdpos : 0 < d := zero_lt_one.trans_le hd
  by_cases hi : i.1 = 2
  · have hCarrier := tt_retained_carrier_test C R₀ patch hi ht
    have hRexp := hR₀.trans ht.1
    simp only [responseRetainedTest, hi, ite_true] at ht
    obtain ⟨_, _, _, hR, _, _, _, _⟩ := ht
    let R := r i.2.1
    intro hHigh
    obtain ⟨e, he, hWindow⟩ := maxTT_common_frequency hHigh hCarrier
    have hRpos : 0 < R := (Real.exp_pos 1).trans_le hRexp
    have hLog : 1 ≤ Real.log R := (Real.le_log_iff_exp_le hRpos).mpr hRexp
    have hRoot : 1 ≤ Real.sqrt (Real.log R) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hLog
    have hCap : e ≤ d^(7/10 : ℝ) := calc
      e ≤ C*(R/Real.sqrt (Real.log R)) := hWindow.2
      _ ≤ C*R := mul_le_mul_of_nonneg_left (div_le_self hRpos.le hRoot)
        (zero_le_one.trans hC)
      _ ≤ C*(C*d^(2/3 : ℝ)) := mul_le_mul_of_nonneg_left hR (zero_le_one.trans hC)
      _ = C^2*d^(2/3 : ℝ) := by ring
      _ ≤ d^(7/10-2/3 : ℝ)*d^(2/3 : ℝ) :=
        mul_le_mul_of_nonneg_right hGap (Real.rpow_nonneg hdpos.le _)
      _ = d^(7/10 : ℝ) := by rw [← Real.rpow_add hdpos]; norm_num
    exact (not_lt_of_ge hCap) he
  · exact fun h => tt_retained_old_test C R₀ patch hi ht
      (maxTT_mono (Ioi_subset_Ioi (Real.rpow_le_rpow_of_exponent_le hd
        (by norm_num : (3/20 : ℝ) ≤ 7/10))) h)

/-- The tagged shell and the transported maximum TT test exclude the low faces
uniformly in the retained row once its ordinary dyad is large enough. -/
theorem shiftLowTest_miss (c : Constants) {K C D H ρ θ : ℝ} {w : ℝ → ℝ}
    (hK : 20 ≤ K) (hw : subpower atTop id w 0) (hC : 1 ≤ C) (hD : C ≤ D)
    (hρ : 0 ≤ ρ) (hρθ : ρ < θ/10) (hθ : 0 < θ) (hθ' : θ < 1/10000) :
    ∃ d₀ ≥ (1 : ℝ), ∀ (R₀ : ℝ), Real.exp 1 ≤ R₀ →
      ∀ (patch : SpinShellObservable (ResponseRetainedRow → Prop)) (top : ℝ)
        (order : ResponseRetainedRow ≃ ℕ) (v z : completedHilbert.E) (i : ResponseRetainedRow),
        let d : ℝ := 2^i.2.2
        d₀ ≤ d →
        Supported (base c) z (fun _ k σ =>
          ShiftFillingShell c D d ρ θ k ∨ (ShiftHardShell c D C d θ k σ ∧ patch.value k σ i)) →
        ShiftOuterTT c H (responseRetainedVector (x := base c) completedSectors C R₀ patch top order v i) z →
        Supported (base c) z (fun n k σ => ¬ ShiftLowTest c K w patch n k σ) := by
  have hKpos : 0 < K := by linarith
  have hD₁ := hC.trans hD
  have hDpos := zero_lt_one.trans_le hD₁
  have hScale : ∀ᶠ d : ℝ in atTop,
      1 ≤ d ∧ K ≤ d^(1/500 : ℝ) ∧ K ≤ d^(θ/2) ∧
      D*max K ((4*K)^4) < d^(1-ρ) ∧ H ≤ d^(7/10 : ℝ) ∧
      C^2 ≤ d^(7/10-2/3 : ℝ) ∧ D^(4/5 : ℝ) ≤ d^((1-ρ)*(4/5)-7/10) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/500)).eventually_ge_atTop K,
      (tendsto_rpow_atTop (half_pos hθ)).eventually_ge_atTop K,
      (tendsto_rpow_atTop (by linarith : 0 < 1-ρ)).eventually_gt_atTop (D*max K ((4*K)^4)),
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7/10)).eventually_ge_atTop H,
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7/10-2/3)).eventually_ge_atTop (C^2),
      (tendsto_rpow_atTop (by linarith : 0 < (1-ρ)*(4/5)-7/10)).eventually_ge_atTop
        (D^(4/5 : ℝ))] with d hd hGuard hLeg hFloor hHigh hCarry hTT
    exact ⟨hd, hGuard, hLeg, hFloor, hHigh, hCarry, hTT⟩
  obtain ⟨s, hs⟩ := eventually_atTop.mp (hScale.and
    ((shifted_filling_guard_bounds c hD₁ hρθ hθ hθ').and
      ((shifted_filling_guard_exclusions c hD₁ hρ hρθ hθ hθ'
        (one_div_pos.mpr hKpos) hw).and
        (shifted_hard_guard_exclusions c hD₁ (zero_lt_one.trans_le hC) hρθ hθ hθ'))))
  refine ⟨max 1 s, le_max_left .., ?_⟩
  intro R₀ hR₀ patch top order v z i d hd hz hTT
  obtain ⟨⟨hd₁, hGuard, hLeg, hFloor, hHigh, hCarry, hScaleTT⟩, hFilling, hWidth, hHard⟩ :=
    hs d ((le_max_right ..).trans hd)
  have hdpos := zero_lt_one.trans_le hd₁
  have hTTfloor : d^(7/10 : ℝ) ≤ (d^(1-ρ)/D)^(4/5 : ℝ) := by
    rw [Real.div_rpow (Real.rpow_nonneg hdpos.le _) hDpos.le, ← Real.rpow_mul hdpos.le,
      le_div_iff₀ (Real.rpow_pos_of_pos hDpos _)]
    calc
      _ ≤ d^(7/10 : ℝ)*d^((1-ρ)*(4/5)-7/10) :=
        mul_le_mul_of_nonneg_left hScaleTT (Real.rpow_nonneg hdpos.le _)
      _ = _ := by
        rw [← Real.rpow_add hdpos]
        congr 1
        ring
  have hSource : Supported (base c)
      (responseRetainedVector (x := base c) completedSectors C R₀ patch top order v i)
      (fun _ k σ => ResponseMaxTTIn c (Ioi (d^(7/10 : ℝ))) k σ ↔ False) := by
    have hFock : (base c).F = completedSectors.fock c.hbar := rfl
    intro n
    exact (tt_retained_support (x := base c) completedSectors hFock C R₀ patch top order v i n).mono
      (fun _ hk σ hσ => iff_false_intro (lowTest_retained_maxTT c hC patch hR₀ hd₁ hCarry (hk σ hσ)))
  have hTransferred := hTT measurableSet_Ioi (Ioi_subset_Ioi hHigh) False hSource
  have hUntagged : ShiftShellColumn c D C d ρ θ z := by
    intro n
    exact (hz n).mono fun _ hk σ hσ => (hk σ hσ).imp id And.left
  have hEnergy := returnShell_energy hD₁ hd₁ hρ hθ.le hUntagged
  intro n
  filter_upwards [hz n, hTransferred n, hEnergy n] with k hk hkt he σ hσ
  let E := Body.energy c k
  have hElo : d^(1-ρ)/D ≤ E := (he σ hσ).1
  have hEbig : max K ((4*K)^4) < E :=
    ((lt_div_iff₀ hDpos).2 (by simpa only [mul_comm] using hFloor)).trans_le hElo
  have hEpos : 0 < E := hKpos.trans (lt_of_le_of_lt (le_max_left ..) hEbig)
  have hEtt : ¬ ResponseMaxTTIn c (Ioi (E^(4/5 : ℝ))) k σ := by
    have hFloor₀ : 0 ≤ d^(1-ρ)/D := div_nonneg (Real.rpow_nonneg hdpos.le _) hDpos.le
    have hPower := Real.rpow_le_rpow hFloor₀ hElo (by norm_num : (0 : ℝ) ≤ 4/5)
    exact fun h => (hkt σ hσ).mp (maxTT_mono (Ioi_subset_Ioi (hTTfloor.trans hPower)) h)
  have hOne : 1 ≤ d^(θ/2) := (by linarith : 1 ≤ K).trans hLeg
  have hLegLt {a : Fin n} (h : d^(θ/2)*frequency c (k a) < E) :
      frequency c (k a) < E/K :=
    (lt_div_iff₀ hKpos).2 (by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hLeg (frequency_nonneg c (k a))).trans_lt h)
  simp only [ShiftLowTest, not_or]
  refine ⟨(lt_of_le_of_lt (le_max_left ..) hEbig).not_ge, ?_⟩
  rcases hk σ hσ with hf | ⟨hh, hPatch⟩
  · have hOutside : (responseBandSums c
        (Icc (d^(-(247/1000 : ℝ))/D) (D*d^(-(143/1000 : ℝ)))) k).1 ≤ D*d^(1-θ) :=
      hf.2.trans (le_mul_of_one_le_left (Real.rpow_nonneg hdpos.le _) hD₁)
    obtain ⟨hLower, _, hSmall⟩ := hFilling k Subset.rfl hf.1.1 hf.1.2 hOutside
    have hRecip := (hWidth k Subset.rfl hf.1.1 hf.1.2 hOutside).2.1
    have hCut (a : Fin n) : frequency c (k a) ≤ E/K := (hLegLt ((hSmall a).trans_lt (by linarith))).le
    have hNone : impulseHardLegs c (E/K) k = ∅ := by
      ext a
      simp [impulseHardLegs_mem, not_lt_of_ge (hCut a)]
    refine ⟨?_, ?_, ?_, ?_, ?_, hEtt⟩
    · have h := (mul_le_mul_of_nonneg_left hGuard (Real.rpow_nonneg hEpos.le (3/4 : ℝ))).trans_lt hLower
      simpa only [mul_comm] using h.not_ge
    · exact fun h => (hRecip h.1).not_ge h.2.1
    · rintro ⟨a, ha⟩
      exact ha.not_ge ((le_mul_of_one_le_left (frequency_nonneg c (k a)) hOne).trans (hSmall a))
    · change ¬ 8 ≤ (impulseHardLegs c (E/K) k).card
      simp [hNone]
    · exact fun h => let ⟨a, ha⟩ := h.1; ha.not_ge (hCut a)
  · let T := impulseHardThreshold C d
    let I := impulseHardLegs c T k
    have hOutside : (responseBandSums c (Ioi T) k).1 ≤ D*d^(1-θ) :=
      hh.2.2.trans (le_mul_of_one_le_left (Real.rpow_nonneg hdpos.le _) hD₁)
    obtain ⟨hGuardLow, hHardSum, hRounded, _, hCount, hMem, hOther, _⟩ :=
      hHard k σ hElo hOutside hh.1
    have hCut : impulseHardLegs c (E/K) k = I := by
      ext a
      rw [impulseHardLegs_mem]
      constructor
      · intro h
        by_contra ha
        exact h.not_ge (hLegLt ((hOther a ha).trans_lt (by linarith))).le
      · intro ha
        exact (div_le_div_of_nonneg_left hEpos.le (by norm_num) hK).trans_lt ((hMem a).mp ha)
    change I.card = 5 ∨ I.card = 6 at hCount
    have hNonempty : I.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hNonempty
    have hStrictGuard := (lowTest_hard_guard hKpos ((le_max_right ..).trans_lt hEbig)).trans_le hGuardLow
    refine ⟨hStrictGuard.not_ge, fun h => ((hMem a).mp ha).not_ge (h.2.2 a),
      ?_, ?_, fun h => h.2 i hPatch, hEtt⟩
    · rintro ⟨b, hb⟩
      by_cases hbI : b ∈ I
      · have hFraction := ((impulseHardGroup_iff c T k σ).mp hh.1).2 b hbI
        have hSum := hHardSum.trans hRounded
        exact hb.not_ge (hFraction.2.2.le.trans
          ((mul_le_mul_of_nonneg_left hSum (by norm_num)).trans (by linarith)))
      · exact hb.not_ge ((le_mul_of_one_le_left (frequency_nonneg c (k b)) hOne).trans
          ((hOther b hbI).trans (by linarith)))
    · rw [hCut]
      omega

end QG.Scalar.Dynamics.Radiation
