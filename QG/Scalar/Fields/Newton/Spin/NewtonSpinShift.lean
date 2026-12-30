import QG.Scalar.Fields.Newton.Spin.NewtonSpinBinomial
import QG.Scalar.Fields.Newton.Spin.NewtonSpinBudget

/-! The normalized shift of a Cartesian spin product on the physical annulus. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering

set_option autoImplicit false

private theorem spinProduct_congr (k : ℕ) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (h : f = g) :
    newtonSpinProduct k hf = newtonSpinProduct k hg := by
  subst g
  rfl

/-- Move the overall scale of a translated label to the input leg. -/
theorem newton_spin_rescale {V : Set Space3} (hV : MeasurableSet V) (k : ℕ)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) {r : ℝ} (hr : 0 < r) :
    ((r : ℂ)^k)⁻¹ • newtonSpinProduct k
        (newton_indicator_amp hV (amplitude_add (line_valid hf r) hg)) =
      newtonSpinProduct k (newton_indicator_amp hV (amplitude_add hf (line_valid hg r⁻¹))) := by
  have hShift : V.indicator (r • f + g) = r • V.indicator (f + r⁻¹ • g) := by
    funext q
    by_cases hq : q ∈ V
    · simp only [Pi.add_apply, Pi.smul_apply, Set.indicator_of_mem hq, smul_add, smul_smul,
        mul_inv_cancel₀ hr.ne', one_smul]
    · simp only [Pi.smul_apply, Set.indicator_of_notMem hq, smul_zero]
  have hBase := newton_indicator_amp hV (amplitude_add hf (line_valid hg r⁻¹))
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hScale (x : NewtonSpin k) : (r ^ k : ℝ) • x = (r : ℂ) ^ k • x := by
    rw [← Complex.ofReal_pow]
    exact (Complex.coe_smul (r ^ k) x).symm
  rw [spinProduct_congr k _ (line_valid hBase r) hShift, newtonSpinProduct_smul,
    hScale, smul_smul, inv_mul_cancel₀ (pow_ne_zero k hrC), one_smul]

/-- The physical energy budget bounds the shift coefficients
uniformly over the fixed input amplitude and all coefficient orders. The
degree-zero term is the spin product of the fixed annular amplitude. -/
theorem newton_spin_shift (c : Constants) (j k : ℕ) {a : ℝ} (ha : 0 < a) :
    let V := trialPhysicalAnnulus c j 1
    let hV : MeasurableSet V := trialPhysicalAnnulus_measurable c j 1
    ∃ C ≥ (1 : ℝ), ∀ {f : Amp} (hf : Amplitude f), Amplitude (toEnergy c f) →
      normAmp (toEnergy c f) ^ 2 ≤ 4 * c.mass * a →
      ∃ U : (l : ℕ) → NewtonSpin l →L[ℂ] NewtonSpin k, (∀ l, ‖U l‖ ≤ C) ∧
        (∀ {g : Amp} (hg : Amplitude g) (s : ℝ),
          newtonSpinProduct k (newton_indicator_amp hV (amplitude_add hf (line_valid hg s))) =
            ∑ l ∈ Finset.range (k + 1),
              (s : ℂ) ^ l • U l (newtonSpinProduct l (newton_indicator_amp hV hg))) ∧
        ∀ {g : Amp} (hg : Amplitude g),
          U 0 (newtonSpinProduct 0 (newton_indicator_amp hV hg)) =
            newtonSpinProduct k (newton_indicator_amp hV hf) := by
  intro V hV
  obtain ⟨_, _, B, hB, _, hBudget⟩ := newton_spin_budget c j ha
  obtain ⟨C, hC, hBinomial⟩ := newton_spin_binomial k hB
  refine ⟨C, hC, ?_⟩
  intro f hf hEnergy hfBudget
  have hfV := newton_indicator_amp hV hf
  have hfNorm : normAmp (V.indicator f) ≤ B := by
    simpa only [newtonSpinProduct_norm, pow_one] using hBudget hf hEnergy hfBudget 1
  obtain ⟨U, hU, hExpand⟩ := hBinomial hfV hfNorm
  refine ⟨U, hU, ?_, ?_⟩
  · intro g hg s
    have hgV := newton_indicator_amp hV hg
    have hShift : V.indicator (f + s • g) = V.indicator f + s • V.indicator g := by
      funext q
      by_cases hq : q ∈ V
      · simp only [Pi.add_apply, Pi.smul_apply, Set.indicator_of_mem hq]
      · simp only [Pi.add_apply, Pi.smul_apply, Set.indicator_of_notMem hq, smul_zero, add_zero]
    exact (spinProduct_congr k _ (amplitude_add hfV (line_valid hgV s)) hShift).trans
      (hExpand hgV s)
  · intro g hg
    have hgV := newton_indicator_amp hV hg
    calc
      _ = ∑ l ∈ Finset.range (k + 1), (0 : ℂ) ^ l • U l (newtonSpinProduct l hgV) := by
        rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ k))]
        · rw [pow_zero, one_smul]
        · intro l _ hl
          rw [zero_pow hl, zero_smul]
      _ = newtonSpinProduct k (amplitude_add hfV (line_valid hgV 0)) := by
        simpa only [Complex.ofReal_zero] using (hExpand hgV 0).symm
      _ = _ := spinProduct_congr k _ _ (by rw [zero_smul, add_zero])

end QG.Scalar.Fields
