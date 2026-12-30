import QG.Scalar.Dynamics.Einstein.Response.BroadFromValues
import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingBand
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseBands
import QG.Scalar.Dynamics.Einstein.Response.ResponseBroadPhase
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement

/-! Low-band response from broad values and operated comparisons on a shrinking ball. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private closing_pair_subpower_mul from QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c}

/-- The operated comparison at the radius supplies the slope subtraction
for wider signals through their common broad value comparisons. -/
theorem response_low_of_broad (w : Field x) (e : Canonical.Background x)
    (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    (hJ : ComovingPrice x x.J.symm) (hw : ComovingWaits x)
    (s : TestsAtMarks)
    (hFit : ∀ L : ℕ → ℝ, Tendsto L atTop atTop → ResponseBroadPhase w e s L ∧
      ∃ r : ℕ → ℝ, (∀ᶠ n in atTop, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
        subpower atTop L (fun n => (r n)⁻¹) 0 ∧
        ∀ t, SmallSignal L t → (∀ᶠ n in atTop, |t n| ≤ r n) →
          ∃ (p : ℕ → ℝ → ℝ) (M : ℕ → ℝ), ResponsePhaseJets e s p t ∧
            subpower atTop L M 0 ∧
            ∀ᶠ n in atTop, 0 ≤ M n ∧ ResponseOperated w s (L n) (t n) (M n) (p n)) :
    ResponseLowPrice w e s := by
  intro D hD L b hb
  obtain ⟨hValues, r, hrPos, hrLim, hrSlow, hOperated⟩ := hFit L hb.1
  have hr : SmallSignal L r :=
    ⟨hb.1, tendsto_nhdsWithin_iff.mpr ⟨hrLim, hrPos.mono fun _ hn => hn.ne'⟩⟩
  let small (n : ℕ) := |b n| ≤ r n
  let u (n : ℕ) := if small n then b n else r n
  let wide (n : ℕ) := if small n then r n else b n
  have hu : SmallSignal L u := ⟨hb.1, hb.2.if' (p := small) hr.2⟩
  have hWide : SmallSignal L wide := ⟨hb.1, hr.2.if' (p := small) hb.2⟩
  have huRange : ∀ᶠ n in atTop, |u n| ≤ r n := by
    filter_upwards [hrPos] with n hn
    dsimp only [u]
    split
    · assumption
    · exact (abs_of_pos hn).le
  have hWideRange : ∀ᶠ n in atTop, r n ≤ |wide n| := by
    filter_upwards [hrPos] with n hn
    dsimp only [wide]
    split
    · exact (abs_of_pos hn).ge
    · exact le_of_not_ge ‹¬small n›
  have hWideSlow : subpower atTop L (fun n => (wide n)⁻¹) 0 := by
    intro ξ hξ
    filter_upwards [hrSlow ξ hξ, hWideRange, hrPos] with n hRate hRange hn
    simp only [abs_inv, abs_of_pos hn] at hRate ⊢
    exact ((inv_le_inv₀ (hn.trans_le hRange) hn).mpr hRange).trans hRate
  obtain ⟨pU, MU, hJetsU, hMU, hOpU⟩ := hOperated u hu huRange
  obtain ⟨pR, MR, hJetsR, hMR, hOpR⟩ :=
    hOperated r hr (hrPos.mono fun _ hn => (abs_of_pos hn).le)
  obtain ⟨α, hα, hAtU⟩ := response_low_small w e s D hD hu (fun _ => True) pU
    (by simpa only [ite_true] using hJetsU) hMU (hOpU.mono fun _ h _ => h)
  obtain ⟨ρ, hρ, hAtR⟩ := response_low_small w e s D hD hr (fun _ => True) pR
    (by simpa only [ite_true] using hJetsR) hMR (hOpR.mono fun _ h _ => h)
  simp only [true_implies] at hAtU hAtR
  obtain ⟨⟨C, hC, hSlope⟩, γ, hγ, hInterior⟩ :=
    response_comoving_band w e a S B hx hF hJ hw s D hD hb
  obtain ⟨R, hTop, hR, hWindow⟩ := response_broad_window hb.1 hC hrSlow
  have hR₁ := hWindow.mono fun _ hn => hn.1
  obtain ⟨p, hp, hValue⟩ := hValues wide hWide hWideSlow
  obtain ⟨q, hq, hValueR⟩ := hValues r hr hrSlow
  obtain ⟨K, hK, hZero⟩ := response_comoving_marked w a S B hx hF hw hJ s
  let M (n : ℕ) := (L n)^(1/2 : ℝ)
  have hCost : Tendsto (fun n => 3 * R n * (M n / L n)) atTop (𝓝 0) := by
    have hDecay := (response_subpower_decay hb.1 hR (by norm_num : (0 : ℝ) < 1/2)).const_mul 3
    simp only [mul_zero] at hDecay
    refine hDecay.congr' ?_
    filter_upwards [hb.1.eventually_gt_atTop 0] with n hn
    change 3 * (R n * (L n)^(-(1/2) : ℝ)) = 3 * R n * ((L n)^(1/2 : ℝ) / L n)
    rw [← Real.rpow_sub_one hn.ne', show (1/2 : ℝ) - 1 = -(1/2) by norm_num, mul_assoc]
  have hKR := closing_pair_subpower_mul hb.1 (response_constant_cost hb.1 K) hR
  obtain ⟨β, hβ, hBroad⟩ := response_broad_from_values_core w e s D hD hWide hr small
    hTop hWindow hCost hp hq hSlope (by
      filter_upwards [hb.1.eventually_ge_atTop 1, hb.1.eventually hZero, hWindow,
        hValue R hR hR₁, hValueR R hR hR₁, hKR (1/2) (by norm_num), hrPos, hWideRange]
        with n hL hZero hWin hValue hValueR hKR hrPos hWideRange
      intro _
      refine ⟨hrPos, hWideRange, le_rfl, Real.rpow_nonneg (zero_le_one.trans hL) _, ?_⟩
      intro v hv
      refine ⟨hValue v hv, hValueR v hv, ?_⟩
      have hRL := hWin.2.1.trans (Real.rpow_le_self_of_one_le hL (by norm_num))
      have hv' := hv.mono fun _ hv => hv.trans (le_mul_of_one_le_left
        (zero_le_one.trans hWin.1) (by norm_num : (1 : ℝ) ≤ 2))
      have hValZero := (hZero (R n) hWin.1 hRL v hv').1
      have hSqrt : Real.sqrt (R n) ≤ R n := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_self_of_one_le hWin.1 (by norm_num)
      have hSize : K * Real.sqrt (R n) ≤ M n :=
        (mul_le_mul_of_nonneg_left hSqrt hK).trans
          ((le_abs_self _).trans (by simpa only [zero_add] using hKR))
      rw [← mul_div_assoc] at hValZero
      exact hValZero.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hSize (zero_le_one.trans hL)) (norm_nonneg _)))
    ⟨ρ, hρ, hAtR⟩
  refine ⟨fun n => α n + β n + γ n, by simpa using (hα.add hβ).add hγ, ?_⟩
  filter_upwards [hb.1.eventually_ge_atTop 1, hAtU, hBroad, hInterior] with n hn hU hB hI
  have hAB := add_nonneg hU.1 hB.1
  refine ⟨add_nonneg hAB hI.1, fun v z hv hz =>
    response_lowBand_of_interior w e s D hn hAB hI.1 (hD _ hn) ?_ hI.2 hv hz⟩
  intro v z hv hz
  by_cases hs : small n
  · have hBound := hU.2 v z hv hz
    rw [show u n = b n from ite_eq_left hs] at hBound
    exact hBound.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.1) (norm_nonneg _))
  · have hBound := hB.2 hs v z hv hz
    rw [show wide n = b n from ite_eq_right hs] at hBound
    exact hBound.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hU.1) (norm_nonneg _))

end QG.Scalar.Fields
