import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadTimeSteps

/-! The soft radial insertion supplies both sequential broad time estimates. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Canonical Scattering Fields QG.Spectral
open private graphBound_mono_carry from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareCarry

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData}

theorem softBroadTimeSteps (R₀ : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hControl : GraphControl x.F.energy f.radial)
    (hLower : ∀ loss : ℝ, 0 < loss → loss < 1 → ∀ m : ℕ, AppliedLowerGain R₀ S loss 0 m)
    (hUpper : RareReturnUpperInsertionGain R₀ S)
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hRadial : ClosingListHomogeneous (x := x) f.radial d₀)
    (hRadialInv : ClosingListHomogeneous (x := x) f.radial.symm d₀)
    (hOrders : ∀ n : ℕ, QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ n n ∧
      QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm univ n n) :
    ∃ ε > (0 : ℝ), ∀ M : ℕ → ℝ, (∀ i, 0 ≤ M i) → ∀ {L b : ℕ → ℝ}, SmallSignal L b →
      ∀ {y : ℕ → Amp}, (∀ᶠ n in atTop, SmoothEnergy (y n) ∧ (∀ i, xNorm i (y n) ≤ M i) ∧
        Amplitude (toAmp c (y n)) ∧
        xNorm 1 (y n)^2 * (1 + (R₀.d.windows.stage (L n^5) : ℝ)) ≤ ε) →
      BroadTimeSteps f S L b y y (fun n => (normAmp (y n))^2) := by
  have hOrder : QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ 1 1 := by
    simpa only [Nat.cast_one] using (hOrders 1).1
  obtain ⟨εBand, hεBand, hBand⟩ :=
    softEnergy_reached_radial_pullback R₀ S hF hControl hLower hUpper hOrder
  obtain ⟨εGraph, hεGraph, hGraph⟩ :=
    softEnergy_reached_radial_graph R₀ S hF hControl hLower hUpper hd₀ hRadial hRadialInv hOrders
  refine ⟨min εBand εGraph, lt_min hεBand hεGraph, ?_⟩
  intro M hM L b hsmall y hCentre φ hφ R D v hInput m
  have hL : Tendsto (L ∘ φ) atTop atTop := hsmall.1.comp hφ
  have hb : ∀ᶠ n in atTop, b n ≠ 0 := hsmall.2.eventually self_mem_nhdsWithin
  have hTwo := (tendsto_rpow_atTop (show 0 < (1/2 : ℝ) by norm_num)).eventually_ge_atTop 2
  by_cases hm : m = 0
  · subst m
    obtain ⟨k, _, hBand⟩ := hBand M hM (ξ := 1/2) (by norm_num)
    filter_upwards [hL.eventually hBand, hL.eventually_ge_atTop 1, hL.eventually hTwo,
      hφ.eventually hb, hφ.eventually hCentre, hInput.1, hInput.2 k]
      with n hBand hl hAbsorb hb hCentre hInput hTop
    intro _
    obtain ⟨hSmooth, hBound, hAmp, hStage⟩ := hCentre
    obtain ⟨hR, hRange, hNorm⟩ := hInput
    let l := L (φ n)
    have hl₀ : 0 < l := zero_lt_one.trans_le hl
    have hR₀ := zero_le_one.trans hR
    have hD := (norm_nonneg _).trans hNorm
    have hNorm' : ‖v n‖ ≤ 2 * D n := hNorm.trans (le_mul_of_one_le_left hD (by norm_num))
    have hRange' : R n ≤ l^(9/10 : ℝ) := hRange.trans
      (Real.rpow_le_rpow_of_exponent_le hl (show (41/100 : ℝ) ≤ 9/10 by norm_num))
    right
    refine ⟨rfl, rfl, ?_⟩
    intro a hEval
    rw [fittedDisplacement_eq_soft S hb] at hEval ⊢
    obtain ⟨err, hEval', hErr⟩ := hBand hSmooth hBound hAmp (hStage.trans (min_le_left _ _))
      hR hRange' hNorm' hTop hEval
    refine ⟨err, hEval', err, ?_, hErr.trans ?_⟩
    · simpa only [Nat.cast_zero] using (powerZero (S.fock c.hbar).energy err err).mpr rfl
    have hFactor : 2 * l^(-3+1/2 : ℝ) * (R n)^2 ≤ l^(-31/32 : ℝ) := calc
      _ ≤ l^(1/2 : ℝ) * l^(-3+1/2 : ℝ) * (l^(41/100 : ℝ))^2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hAbsorb (by positivity))
          (pow_le_pow_left₀ hR₀ hRange 2) (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_mul_natCast hl₀.le, ← Real.rpow_add hl₀, ← Real.rpow_add hl₀]
        exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
    calc
      _ = (2 * l^(-3+1/2 : ℝ) * (R n)^2) * R n * D n := by
        change l^(-3+1/2 : ℝ) * (R n)^3 * (2 * D n) = _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFactor hR₀) hD
  · obtain ⟨k, _, hGraph⟩ := hGraph M hM m (ξ := 1/2) (by norm_num) (by norm_num)
    filter_upwards [hL.eventually hGraph, hL.eventually_ge_atTop 1, hL.eventually hTwo,
      hφ.eventually hb, hφ.eventually hCentre, hInput.1, hInput.2 k]
      with n hGraph hl hAbsorb hb hCentre hInput hTop
    intro hmR
    have hR := hmR.resolve_left hm
    obtain ⟨hSmooth, hBound, hAmp, hStage⟩ := hCentre
    let l := L (φ n)
    have hl₀ : 0 < l := zero_lt_one.trans_le hl
    have hD := (norm_nonneg _).trans hInput.2.2
    have hTop' : x.F.energy.graphBound k (v n) (2 * D n) := by
      simpa only [hR, one_pow, mul_one] using hTop
    right
    refine ⟨rfl, rfl, ?_⟩
    intro a hEval
    rw [fittedDisplacement_eq_soft S hb] at hEval ⊢
    obtain ⟨err, hEval', hErr⟩ := hGraph hSmooth hBound hAmp (hStage.trans (min_le_right _ _))
      hTop' hEval
    rw [hF] at hErr
    refine ⟨err, hEval', graphBound_mono_carry (S.fock c.hbar).energy hErr ?_⟩
    have hFactor : 2 * l^(-3+1/2 : ℝ) ≤ l^(-31/32 : ℝ) := calc
      _ ≤ l^(1/2 : ℝ) * l^(-3+1/2 : ℝ) := mul_le_mul_of_nonneg_right hAbsorb (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add hl₀]
        exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
    rw [hR, mul_one]
    calc
      _ = (2 * l^(-3+1/2 : ℝ)) * D n := by
        change l^(-3+1/2 : ℝ) * (2 * D n) = _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hFactor hD

end QG.Scalar.Dynamics.Radiation
