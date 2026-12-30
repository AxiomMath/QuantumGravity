import QG.Scalar.Fields.Operators.Continuity
import QG.Boson.Removal.Spin

/-! A weighted shift estimate for the dilated energy data. -/

noncomputable section
open Filter MeasureTheory
namespace QG.Scalar.Fields

open ScalarModel Boson

def legWeight (L : ℝ) (k : Space3) : ℝ :=
  Real.sqrt ‖k‖ * bracket (L • k) ^ 6

private theorem legWeight_even (L : ℝ) (k : Space3) : legWeight L (-k) = legWeight L k := by
  simp only [legWeight, norm_neg, smul_neg, bracket]

private theorem weightedAmp_eq_weightAmp (f : Amp) (w : Space3 → ℝ) :
    weightedAmp f w = weightAmp w f := by
  funext k a
  simp only [weightedAmp, weightAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul]

private theorem legWeight_factor (c : Constants) {L : ℝ} (hL : 0 < L)
    {k : Space3} (hk : k ≠ 0) :
    legWeight L k * L * (Real.sqrt (c.hbar * ‖L • k‖))⁻¹ =
      (Real.sqrt L / Real.sqrt c.hbar) * bracket (L • k) ^ 6 := by
  have hk' : Real.sqrt ‖k‖ ≠ 0 := (Real.sqrt_pos.2 (norm_pos_iff.2 hk)).ne'
  have hL' : Real.sqrt L ≠ 0 := (Real.sqrt_pos.2 hL).ne'
  have hc : Real.sqrt c.hbar ≠ 0 := (Real.sqrt_pos.2 c.quantum).ne'
  have hfactor : Real.sqrt ‖k‖ * L * (Real.sqrt (c.hbar * ‖L • k‖))⁻¹ =
      Real.sqrt L / Real.sqrt c.hbar := by
    rw [norm_smul, Real.norm_of_nonneg hL.le, Real.sqrt_mul c.quantum.le, Real.sqrt_mul hL.le]
    nth_rw 1 [← Real.sq_sqrt hL.le]
    field_simp [hk', hL', hc]
  unfold legWeight
  rw [show Real.sqrt ‖k‖ * bracket (L • k) ^ 6 * L * (Real.sqrt (c.hbar * ‖L • k‖))⁻¹ =
    (Real.sqrt ‖k‖ * L * (Real.sqrt (c.hbar * ‖L • k‖))⁻¹) * bracket (L • k) ^ 6 by ring, hfactor]

private theorem weighted_dilated_eq (c : Constants) (y : Amp) {L : ℝ} (hL : 0 < L) :
    weightAmp (legWeight L) (L • dilate L (toAmp c y)) =ᵐ[volume]
      ((Real.sqrt L / Real.sqrt c.hbar : ℝ) : ℂ) • dilate L (xWeight 6 y) := by
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : Space3))] with k hk
  have hk' : k ≠ 0 := hk
  funext a
  have he :
      (legWeight L k : ℂ) * (L : ℂ) * ((Real.sqrt (c.hbar * ‖L • k‖))⁻¹ : ℝ) =
        ((Real.sqrt L / Real.sqrt c.hbar : ℝ) : ℂ) * ((bracket (L • k) ^ 6 : ℝ) : ℂ) := by
    exact_mod_cast legWeight_factor c hL hk'
  simp only [weightAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul, dilate,
    toAmp, weightedAmp, xWeight]
  linear_combination ((L ^ (3 / 2 : ℝ) : ℝ) : ℂ) * y (L • k) a * he

theorem shift_energy (c : Constants) {y : Amp} (hy : X 6 y)
    (hin : Amplitude (toAmp c y)) {L : ℝ} (hL : 0 < L) :
    let u := L • dilate L (toAmp c y)
    let f := weightedAmp (frameRep (shift u)) (legWeight L)
    Amplitude f ∧ normAmp f ≤ 2 * (Real.sqrt L / Real.sqrt c.hbar) * xNorm 6 y := by
  dsimp only
  rw [weightedAmp_eq_weightAmp]
  let u := L • dilate L (toAmp c y)
  let q : ℝ := Real.sqrt L / Real.sqrt c.hbar
  let g : Amp := (q : ℂ) • dilate L (xWeight 6 y)
  have hu : Amplitude u := line_valid (dilate_valid hL hin) L
  have hd : Amplitude (dilate L (xWeight 6 y)) := dilate_valid hL hy
  have hg : Amplitude g := amplitude_smul _ hd
  have he : weightAmp (legWeight L) u =ᵐ[volume] g := weighted_dilated_eq c y hL
  have hw : Amplitude (weightAmp (legWeight L) u) := by
    refine ⟨fun a => (hg.1 a).ae_eq (he.symm.mono fun _ hk => congrFun hk a), ?_⟩
    filter_upwards [he, hg.2] with k hk hscreen
    rwa [hk]
  obtain ⟨ha, hb⟩ := Removal.weighted_shift_bound (legWeight L) (legWeight_even L) hu hw
  refine ⟨ha, hb.trans_eq ?_⟩
  have hnorm :
      normAmp (weightAmp (legWeight L) u) = q * xNorm 6 y := by
    rw [← ampLp_norm hw, ampLp_congr hw hg he, ampLp_smul _ hd, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (by dsimp [q]; positivity), ampLp_norm hd]
    simp only [normAmp, dilate_pair hL, xNorm]
  rw [hnorm]
  dsimp only [q]
  ring

end QG.Scalar.Fields
