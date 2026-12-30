import QG.Scalar.Dynamics.Einstein.MarkedWords.CutKick
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleLabelOps
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleSteps

/-! Weighted label jets at the start of a cut. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson
open private kick_toAmp from QG.Scalar.Dynamics.Einstein.MarkedWords.CutKick
open private toAmp_add from QG.Scalar.Fields.Operators.Restart
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false

/-- The mark contributes its fixed amplitude multiplied by the current
strength. This preserves the weighted jet and smallness at the base date. -/
theorem scale_cut_start_labels {L b : ℕ → ℝ} {c : Constants}
    {Y : ℕ → History → ℝ → Amp} {d : History} {i : ℕ}
    (hi : i < d.length) (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0)) :
    let f := fun n t => toAmp c (Y n (d.take i) (b n + t))
    let g := fun n t => toAmp c (scaleCutStart c d i Y b n t)
    ScaleLabelJet L f →
      (∀ j, Tendsto (fun n => normAmp (weightAmp (labelWeight j) (f n 0))) atTop (𝓝 0)) →
      ScaleLabelJet L g ∧
        (∀ j, Tendsto (fun n => normAmp (weightAmp (labelWeight j) (g n 0))) atTop (𝓝 0)) := by
  intro f g hJet hSmall
  let q := amplitude c.hbar d[i].1
  have hCut : g = fun n t => f n t + (b n + t) • q := by
    funext n t
    change toAmp c (scaleCutStart c d i Y b n t) = _
    simp only [scaleCutStart, toAmp_add, kick_toAmp, scaled, List.getElem?_map,
      List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, amplitude_smul_label, q, f]
  have hq : Amplitude q := amplitude_valid c.quantum _
  have hWeight (j : ℕ) : Amplitude (weightAmp (labelWeight j) q) :=
    weighted_amplitude_valid j c.quantum _
  have hNorm (j : ℕ) (a : ℝ) : normAmp (weightAmp (labelWeight j) (a • q)) =
      |a| * normAmp (weightAmp (labelWeight j) q) := by
    rw [weightAmp_real_smul, normAmp_real_smul _ (hWeight j)]
  have hScale (a : ℕ → ℝ) (ha : ∀ᶠ n in atTop, |a n| ≤ 1) :
      ScaleLabel L (fun n => a n • q) := by
    refine ⟨Eventually.of_forall fun n => ⟨line_valid hq (a n), fun j => ?_⟩, ?_⟩
    · rw [weightAmp_real_smul]
      exact line_valid (hWeight j) (a n)
    · intro j ε hε
      filter_upwards [ha, ((tendsto_rpow_atTop hε).comp hL).eventually_ge_atTop
        (normAmp (weightAmp (labelWeight j) q))] with n hn hLarge
      rw [hNorm]
      exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) hn).trans hLarge
  have hbAbs : Tendsto (fun n => |b n|) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs, abs_zero] using hb.norm
  have hBase := hScale b (((tendsto_order.1 hbAbs).2 1 zero_lt_one).mono fun _ hn => hn.le)
  have hLinear : ScaleLabel L (fun _ => q) := by
    simpa only [one_smul] using hScale (fun _ => 1) (Eventually.of_forall fun _ => by simp)
  obtain ⟨hf, df, ef, rf, hd, he, hRem⟩ := hJet
  rw [hCut]
  constructor
  · refine ⟨by simpa only [add_zero] using hf.add hL hBase,
      (fun n => df n + q), ef, rf, hd.add hL hLinear, he, ?_⟩
    filter_upwards [hRem] with n hn
    refine ⟨?_, hn.2⟩
    filter_upwards [hn.1] with t ht
    refine ⟨ht.1, ht.2.1, (ht.2.2.add (EventuallyEq.rfl (f := (b n + t) • q))).trans
      (EventuallyEq.of_eq ?_)⟩
    simp only [add_zero, add_smul, smul_add]
    abel
  · intro j
    simp only [add_zero]
    have hMarkSmall : Tendsto (fun n => normAmp (weightAmp (labelWeight j) (b n • q)))
        atTop (𝓝 0) := by
      simp_rw [hNorm]
      simpa only [zero_mul] using hbAbs.mul_const (normAmp (weightAmp (labelWeight j) q))
    have hBound : ∀ᶠ n in atTop, normAmp (weightAmp (labelWeight j) (f n 0 + b n • q)) ≤
        normAmp (weightAmp (labelWeight j) (f n 0)) +
        normAmp (weightAmp (labelWeight j) (b n • q)) := by
      filter_upwards [hf.valid] with n hn
      rw [weighted_amp_add]
      apply normAmp_add_bound (hn.2 j)
      rw [weightAmp_real_smul]
      exact line_valid (hWeight j) (b n)
    exact squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) hBound
      (by simpa only [add_zero] using (hSmall j).add hMarkSmall)

end QG.Scalar.Fields
