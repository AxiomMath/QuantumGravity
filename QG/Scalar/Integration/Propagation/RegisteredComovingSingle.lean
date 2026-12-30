import QG.Scalar.Integration.Propagation.RegisteredComovingPole

/-! Move the graph test to the shear symbol on the momentum
plane. Use the same weight on the two contracted labels. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel Boson Removal Fields
open private integral_firstLeg from QG.Boson.Removal.Spin
open private frame_normAmp from QG.Scalar.Fields.Returns.Closing.RareReturnWickCost

set_option autoImplicit false
set_option maxHeartbeats 1100000

private def weightedSymbol (m : ℕ) (w : Space3 → ℝ) (K : Shell 3 → ℂ) (k : Shell 3) :=
  if ∑ i, k i = 0 then
    K k * (labelWeight m (k 1) : ℂ) / ((w (k 0) : ℂ) * (w (k 2) : ℂ)) else 0

private theorem measurable_weightedSymbol (m : ℕ) {w : Space3 → ℝ} (hw : Measurable w)
    {K : Shell 3 → ℂ} (hK : Measurable K) :
    Measurable (weightedSymbol m w K) := by
  have h : MeasurableSet {k : Shell 3 | ∑ i, k i = 0} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  exact Measurable.ite h
    ((hK.mul ((LabelBounds.measurable_labelWeight m).comp (measurable_pi_apply 1)).complex_ofReal).div
      (((hw.comp (measurable_pi_apply 0)).complex_ofReal).mul
        (hw.comp (measurable_pi_apply 2)).complex_ofReal)) measurable_const

private theorem bound_weightedSymbol (m : ℕ) {w : Space3 → ℝ} (hw : ∀ k, 0 < w k)
    {K : Shell 3 → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ k, (∑ j, k j = 0) → ‖K k‖ * labelWeight m (k 1) ≤
      B * pole (k 1) * (w (k 0) * w (k 2))) (k : Shell 3) :
    ‖weightedSymbol m w K k‖ ≤ B * pole (k 1) := by
  by_cases hk : ∑ j, k j = 0
  · have hw₁ : 0 ≤ labelWeight m (k 1) := by unfold labelWeight; positivity
    rw [weightedSymbol, ite_eq_left hk, norm_div, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hw _).le,
      Real.norm_of_nonneg (hw _).le, Real.norm_of_nonneg hw₁]
    exact (div_le_iff₀ (mul_pos (hw _) (hw _))).mpr (hb k hk)
  · simpa [weightedSymbol, hk] using mul_nonneg hB (pole_nonneg (k 1))

private theorem absorb_test (m : ℕ) {w : Space3 → ℝ} (hw : ∀ k, 0 < w k)
    (i : Spins 3) (K : Shell 3 → ℂ) (f : Amp)
    {u d : realFrameSpace} (hd : frameRep d =ᵐ[volume] weightAmp (labelWeight m) (frameRep u))
    (v : realFrameSpace) :
    (∫ p, firstLeg (i 0) K f p * frameRep d p.1 (i 1) * frameRep v p.2 (i 2)) =
      ∫ p, spinTriple (i 0) (i 1) (i 2) (weightedSymbol m w K)
        (weightAmp w f) (frameRep u) (weightAmp w (frameRep v)) p := by
  rw [integral_firstLeg]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hd] with p hp
  have hsum : ∑ i, planeTriple p i = 0 := by
    rw [Fin.sum_univ_three]
    change p.1 + p.2 + (-p.1 - p.2) = 0
    abel
  have h₀ : (w p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw _).ne'
  have h₂ : (w (-p.1-p.2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw _).ne'
  change frameRep d p.2 = _ at hp
  simp only [spinTriple, weightedSymbol, ite_eq_left hsum, hp, weightAmp, Pi.smul_apply,
    smul_eq_mul, show planeTriple p 0 = p.1 from rfl, show planeTriple p 1 = p.2 from rfl,
    show planeTriple p 2 = -p.1-p.2 from rfl]
  field_simp

/-- Place the remaining pole on the test leg in the actual momentum plane. -/
theorem single_test (m : ℕ) {w : Space3 → ℝ} (hw : Measurable w) (hpos : ∀ k, 0 < w k)
    {K : Shell 3 → ℂ} {B : ℝ} (hB : 0 ≤ B) (hK : Measurable K)
    (hb : ∀ k, (∑ j, k j = 0) → ‖K k‖ * labelWeight m (k 1) ≤
      B * pole (k 1) * (w (k 0) * w (k 2)))
    {f : Amp} (hf : Amplitude (weightAmp w f)) (u d : realFrameSpace)
    (hd : frameRep d =ᵐ[volume] weightAmp (labelWeight m) (frameRep u))
    (v : realFrameSpace) (hv : Amplitude (weightAmp w (frameRep v))) (i : Spins 3) :
    ‖∫ p, firstLeg (i 0) K f p * frameRep d p.1 (i 1) * frameRep v p.2 (i 2)‖ ≤
      B * Real.sqrt (∫ k, pole k ^ 2) * normAmp (weightAmp w f) * ‖u‖ *
        normAmp (weightAmp w (frameRep v)) := by
  have hn : Real.sqrt (∫ k, (B * pole k) ^ 2) = B * Real.sqrt (∫ k, pole k ^ 2) := by
    simp_rw [mul_pow]
    rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB]
  rw [absorb_test m hpos i K f hd v]
  refine (spinTriple_bound (i 0) (i 1) (i 2) (measurable_weightedSymbol m hw hK)
    (pole_mem.const_mul B) (bound_weightedSymbol m hpos hB hb)
    hf (frameRep_real u).1 hv).trans_eq ?_
  rw [hn, frame_normAmp]

end QG.Scalar.Integration.RegisteredQuiet
