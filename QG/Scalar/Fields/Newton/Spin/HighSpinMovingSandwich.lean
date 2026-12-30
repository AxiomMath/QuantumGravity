import QG.Scalar.Fields.Newton.Spin.HighSpinMovingBinomial
import QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability
import QG.Scalar.Fields.Newton.Spin.NewtonSpinShift
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Continuous shifted spin coefficients and their annular matrix entries. -/

noncomputable section

open Filter
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open private annulus_indicator_contracts from QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability
open private spinProduct_congr from QG.Scalar.Fields.Newton.Spin.NewtonSpinShift

set_option autoImplicit false

private theorem moving_indicator_continuous {V : Set Space3} (hV : MeasurableSet V)
    {f : ℝ → Amp} (hf : ∀ t, Amplitude (f t)) (hc : Continuous (fun t => ampLp (f t))) :
    Continuous (fun t => ampLp (V.indicator (f t))) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hCut (u : ℝ) := newton_indicator_amp hV (hf u)
  apply (ampLp_tendsto hCut (hCut t)).mpr
  refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun u => ?_)
    ((ampLp_tendsto hf (hf t)).mp (hc.continuousAt (x := t)).tendsto)
  have hDiff : V.indicator (f u) - V.indicator (f t) = V.indicator (f u - f t) := by
    funext q
    by_cases hq : q ∈ V <;> simp [hq, Pi.sub_apply]
  rw [hDiff]
  exact annulus_indicator_contracts hV (amplitude_sub (hf u) (hf t))

/-- The energy budget on the physical annulus gives time-uniform coefficient bounds
and operator-norm continuity for each order of the spin shift. -/
theorem high_spin_moving_shift (c : Constants) (j k : ℕ) {a : ℝ} (ha : 0 < a) :
    let V := trialPhysicalAnnulus c j 1
    let hV : MeasurableSet V := trialPhysicalAnnulus_measurable c j 1
    ∃ C ≥ (1 : ℝ), ∀ {f : ℝ → Amp} (hf : ∀ t, Amplitude (f t)),
      Continuous (fun t => ampLp (f t)) → (∀ t, Amplitude (toEnergy c (f t))) →
      (∀ t, normAmp (toEnergy c (f t)) ^ 2 ≤ 4 * c.mass * a) →
      ∃ U : (l : ℕ) → ℝ → NewtonSpin l →L[ℂ] NewtonSpin k,
        (∀ l, Continuous (U l)) ∧ (∀ l t, ‖U l t‖ ≤ C) ∧
        (∀ t {g : Amp} (hg : Amplitude g) (s : ℝ),
          newtonSpinProduct k (newton_indicator_amp hV (amplitude_add (hf t) (line_valid hg s))) =
            ∑ l ∈ Finset.range (k + 1),
              (s : ℂ) ^ l • U l t (newtonSpinProduct l (newton_indicator_amp hV hg))) ∧
        ∀ t {g : Amp} (hg : Amplitude g),
          U 0 t (newtonSpinProduct 0 (newton_indicator_amp hV hg)) =
            newtonSpinProduct k (newton_indicator_amp hV (hf t)) := by
  intro V hV
  obtain ⟨_, _, B, hB, _, hBudget⟩ := newton_spin_budget c j ha
  obtain ⟨C, hC, hBinomial⟩ := high_spin_moving_binomial k hB
  refine ⟨C, hC, ?_⟩
  intro f hf hc hEnergy hfBudget
  have hfV (t : ℝ) := newton_indicator_amp hV (hf t)
  have hfNorm (t : ℝ) : normAmp (V.indicator (f t)) ≤ B := by
    simpa only [newtonSpinProduct_norm, pow_one] using hBudget (hf t) (hEnergy t) (hfBudget t) 1
  obtain ⟨U, hContinuous, hU, hExpand⟩ := hBinomial hfV (moving_indicator_continuous hV hf hc) hfNorm
  refine ⟨U, hContinuous, hU, ?_, ?_⟩
  · intro t g hg s
    have hgV := newton_indicator_amp hV hg
    have hShift : V.indicator (f t + s • g) = V.indicator (f t) + s • V.indicator g := by
      funext q
      by_cases hq : q ∈ V
      · simp only [Pi.add_apply, Pi.smul_apply, Set.indicator_of_mem hq]
      · simp only [Pi.add_apply, Pi.smul_apply, Set.indicator_of_notMem hq, smul_zero, add_zero]
    exact (spinProduct_congr k _ (amplitude_add (hfV t) (line_valid hgV s)) hShift).trans
      (hExpand t hgV s)
  · intro t g hg
    have hgV := newton_indicator_amp hV hg
    calc
      _ = ∑ l ∈ Finset.range (k + 1), (0 : ℂ) ^ l • U l t (newtonSpinProduct l hgV) := by
        rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ k))]
        · rw [pow_zero, one_smul]
        · intro l _ hl
          rw [zero_pow hl, zero_smul]
      _ = newtonSpinProduct k (amplitude_add (hfV t) (line_valid hgV 0)) := by
        simpa only [Complex.ofReal_zero] using (hExpand t hgV 0).symm
      _ = _ := spinProduct_congr k _ _ (by rw [zero_smul, add_zero])

set_option maxHeartbeats 400000 in
/-- The adjoints and compositions of the two moving shifts give continuous
sandwich coefficients with the same uniform annular energy bound. -/
theorem high_spin_moving_sandwich (c : Constants) (j m n : ℕ) {a : ℝ} (ha : 0 < a) :
    let V := trialPhysicalAnnulus c j 1
    let hV : MeasurableSet V := trialPhysicalAnnulus_measurable c j 1
    ∃ C ≥ (1 : ℝ), ∀ {f : ℝ → Amp} (hf : ∀ t, Amplitude (f t)),
      Continuous (fun t => ampLp (f t)) → (∀ t, Amplitude (toEnergy c (f t))) →
      (∀ t, normAmp (toEnergy c (f t)) ^ 2 ≤ 4 * c.mass * a) →
      ∀ B : NewtonSpin n →L[ℂ] NewtonSpin m,
        ∃ A : (l d : ℕ) → ℝ → NewtonSpin d →L[ℂ] NewtonSpin l,
          (∀ l d, Continuous (A l d)) ∧ (∀ l d t, ‖A l d t‖ ≤ C * ‖B‖) ∧
          ∀ t {g h : Amp} (hg : Amplitude g) (hh : Amplitude h),
            (⟪newtonSpinProduct 0 (newton_indicator_amp hV hg),
                A 0 0 t (newtonSpinProduct 0 (newton_indicator_amp hV hh))⟫_ℂ =
              ⟪newtonSpinProduct m (newton_indicator_amp hV (hf t)),
                B (newtonSpinProduct n (newton_indicator_amp hV (hf t)))⟫_ℂ) ∧
            ∀ s : ℝ,
              ⟪newtonSpinProduct m (newton_indicator_amp hV (amplitude_add (hf t) (line_valid hg s))),
                B (newtonSpinProduct n
                  (newton_indicator_amp hV (amplitude_add (hf t) (line_valid hh s))))⟫_ℂ =
                ∑ l ∈ Finset.range (m + 1), ∑ d ∈ Finset.range (n + 1),
                  (s : ℂ) ^ (l + d) *
                    ⟪newtonSpinProduct l (newton_indicator_amp hV hg),
                      A l d t (newtonSpinProduct d (newton_indicator_amp hV hh))⟫_ℂ := by
  intro V hV
  obtain ⟨C₁, hC₁, hLeft⟩ := high_spin_moving_shift c j m ha
  obtain ⟨C₂, hC₂, hRight⟩ := high_spin_moving_shift c j n ha
  refine ⟨C₁ * C₂, one_le_mul_of_one_le_of_one_le hC₁ hC₂, ?_⟩
  intro f hf hc hEnergy hBudget B
  obtain ⟨U, hContU, hU, hExpandL, hZeroL⟩ := hLeft hf hc hEnergy hBudget
  obtain ⟨T, hContT, hT, hExpandR, hZeroR⟩ := hRight hf hc hEnergy hBudget
  let A (l d : ℕ) (t : ℝ) : NewtonSpin d →L[ℂ] NewtonSpin l :=
    (U l t).adjoint.comp (B.comp (T d t))
  have hEntry (l d : ℕ) (t : ℝ) (x : NewtonSpin l) (y : NewtonSpin d) :
      ⟪x, A l d t y⟫_ℂ = ⟪U l t x, B (T d t y)⟫_ℂ :=
    (U l t).adjoint_inner_right x (B (T d t y))
  refine ⟨A, ?_, ?_, ?_⟩
  · intro l d
    exact (ContinuousLinearMap.adjoint.continuous.comp (hContU l)).clm_comp
      ((continuous_const : Continuous (fun _ : ℝ => B)).clm_comp (hContT d))
  · intro l d t
    calc
      ‖A l d t‖ ≤ ‖(U l t).adjoint‖ * ‖B.comp (T d t)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C₁ * (‖B‖ * C₂) := by
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact mul_le_mul (hU l t)
          ((ContinuousLinearMap.opNorm_comp_le B (T d t)).trans
            (mul_le_mul_of_nonneg_left (hT d t) (norm_nonneg B)))
          (norm_nonneg _) (zero_le_one.trans hC₁)
      _ = C₁ * C₂ * ‖B‖ := by ac_rfl
  · intro t g h hg hh
    refine ⟨?_, ?_⟩
    · rw [hEntry, hZeroL t hg, hZeroR t hh]
    · intro s
      rw [hExpandL t hg s, hExpandR t hh s, map_sum, sum_inner]
      apply Finset.sum_congr rfl
      intro l _
      rw [inner_sum]
      apply Finset.sum_congr rfl
      intro d _
      let x : NewtonSpin l := newtonSpinProduct l (newton_indicator_amp hV hg)
      let y : NewtonSpin d := newtonSpinProduct d (newton_indicator_amp hV hh)
      let r := (s : ℂ)
      have hr : conj r = r := Complex.conj_ofReal _
      change ⟪r ^ l • U l t x, B (r ^ d • T d t y)⟫_ℂ =
        r ^ (l + d) * ⟪x, A l d t y⟫_ℂ
      rw [B.map_smul (r ^ d) (T d t y),
        inner_smul_left (U l t x) (r ^ d • B (T d t y)) (r ^ l),
        inner_smul_right (U l t x) (B (T d t y)) (r ^ d)]
      rw [map_pow, hr, ← hEntry l d t x y, pow_add, mul_assoc]

end QG.Scalar.Fields
