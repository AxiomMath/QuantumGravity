import QG.Scalar.Dynamics.Radiation.Shifts.ShiftEnclosed

/-! Specialize `shiftLowTest_miss` for the large shift to zero widening. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

open private frequency_nonneg from QG.Scalar.Fields.Occupation.Rounding
open private impulseHardLegs_mem from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseHard
open private maxTT_mono tt_retained_support
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseTTRetained
open private returnShell_energy from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellReturnEnergy
open private lowTest_hard_guard lowTest_retained_maxTT
  from QG.Scalar.Dynamics.Radiation.Shifts.LargeShiftLow

/-- In Theorem 4's zero-widening shell the TT event above `d^(7/10)` suffices to exclude
the final low face. The transfer controls that event at `d^(3/20)`. -/
theorem Enclosed.miss_high {c : Constants} {R : ShiftRows c} (hr : R.Enclosed)
    {D θ : ℝ} (hD : R.C ≤ D) (hθ : 0 < θ) (hθ' : θ < 1/10000) :
    ∃ d₀ ≥ (1 : ℝ), ∀ (v z : completedHilbert.E) (i : ResponseRetainedRow),
      let d : ℝ := 2^i.2.2
      d₀ ≤ d → Supported (base c) z (fun _ k σ =>
        ShiftFillingShell c D d 0 θ k ∨ (ShiftHardShell c D R.C d θ k σ ∧ R.patch.value k σ i)) →
      ShiftOuterTT c (d^(3/20 : ℝ)) (R.col v i) z →
      Supported (base c) z (fun n k σ => ¬ R.low n k σ) := by
  obtain ⟨K, hK, w, hw, hLow⟩ := hr.1
  have hKpos : 0 < K := by linarith
  have hD₁ := R.hC.trans hD
  have hDpos := zero_lt_one.trans_le hD₁
  have hθ₀ : 0 < θ/10 := by positivity
  have hScale : ∀ᶠ d : ℝ in atTop,
      1 ≤ d ∧ K ≤ d^(1/500 : ℝ) ∧ K ≤ d^(θ/2) ∧
      D*max K ((4*K)^4) < d ∧ R.C^2 ≤ d^(7/10-2/3 : ℝ) ∧
      D^(4/5 : ℝ) ≤ d^(1/10 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/500)).eventually_ge_atTop K,
      (tendsto_rpow_atTop (half_pos hθ)).eventually_ge_atTop K,
      eventually_gt_atTop (D*max K ((4*K)^4)),
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7/10-2/3)).eventually_ge_atTop (R.C^2),
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/10)).eventually_ge_atTop
        (D^(4/5 : ℝ))] with d hd hGuard hLeg hFloor hCarry hTT
    exact ⟨hd, hGuard, hLeg, hFloor, hCarry, hTT⟩
  obtain ⟨s, hs⟩ := eventually_atTop.mp (hScale.and
    ((shifted_filling_guard_bounds c hD₁ hθ₀ hθ hθ').and
      ((shifted_filling_guard_exclusions c hD₁ le_rfl hθ₀ hθ hθ'
        (one_div_pos.mpr hKpos) hw).and
        (shifted_hard_guard_exclusions c hD₁ (zero_lt_one.trans_le R.hC) hθ₀ hθ hθ'))))
  refine ⟨max 1 s, le_max_left .., ?_⟩
  intro v z i d hd hz hTT
  rw [hLow]
  obtain ⟨⟨hd₁, hGuard, hLeg, hFloor, hCarry, hScaleTT⟩, hFilling, hWidth, hHard⟩ :=
    hs d ((le_max_right ..).trans hd)
  simp only [sub_zero, Real.rpow_one] at hHard
  have hdpos := zero_lt_one.trans_le hd₁
  have hTTfloor : d^(7/10 : ℝ) ≤ (d/D)^(4/5 : ℝ) := by
    rw [Real.div_rpow hdpos.le hDpos.le, le_div_iff₀ (Real.rpow_pos_of_pos hDpos _)]
    calc
      _ ≤ d^(7/10 : ℝ)*d^(1/10 : ℝ) :=
        mul_le_mul_of_nonneg_left hScaleTT (Real.rpow_nonneg hdpos.le _)
      _ = _ := by rw [← Real.rpow_add hdpos]; norm_num
  have hSource : Supported (base c) (R.col v i)
      (fun _ k σ => ResponseMaxTTIn c (Ioi (d^(7/10 : ℝ))) k σ ↔ False) := by
    have hFock : (base c).F = completedSectors.fock c.hbar := rfl
    intro n
    exact (tt_retained_support (x := base c) completedSectors hFock
      R.C R.R₀ R.patch R.top R.order v i n).mono
        (fun _ hk σ hσ => iff_false_intro (lowTest_retained_maxTT c R.hC R.patch R.hR
          hd₁ hCarry (hk σ hσ)))
  have hThreshold : d^(3/20 : ℝ) ≤ d^(7/10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hd₁ (by norm_num)
  have hTransferred := hTT measurableSet_Ioi (Ioi_subset_Ioi hThreshold) False hSource
  have hUntagged : ShiftShellColumn c D R.C d 0 θ z := by
    intro n
    exact (hz n).mono fun _ hk σ hσ => (hk σ hσ).imp id And.left
  have hEnergy := returnShell_energy hD₁ hd₁ le_rfl hθ.le hUntagged
  intro n
  filter_upwards [hz n, hTransferred n, hEnergy n] with k hk hkt he σ hσ
  let E := Body.energy c k
  have hElo : d/D ≤ E := by simpa only [sub_zero, Real.rpow_one] using (he σ hσ).1
  have hEbig : max K ((4*K)^4) < E :=
    ((lt_div_iff₀ hDpos).2 (by simpa only [mul_comm] using hFloor)).trans_le hElo
  have hEpos : 0 < E := hKpos.trans (lt_of_le_of_lt (le_max_left ..) hEbig)
  have hEtt : ¬ ResponseMaxTTIn c (Ioi (E^(4/5 : ℝ))) k σ := by
    have hFloor₀ : 0 ≤ d/D := div_nonneg hdpos.le hDpos.le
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
    have hCut (a : Fin n) : frequency c (k a) ≤ E/K :=
      (hLegLt ((hSmall a).trans_lt (by linarith))).le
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
  · let T := impulseHardThreshold R.C d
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

end QG.Scalar.Dynamics.Radiation.ShiftRows
