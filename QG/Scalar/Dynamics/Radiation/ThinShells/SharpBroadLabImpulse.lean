import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseUndo
import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadLabBound
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadLabKick

/-! Weighted laboratory readouts of the fitted kick, its inverse and its increment. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- In laboratory coordinates the weighted impulse and inverse impulse are
expressed through the scale-one drift. -/
theorem broad_lab_impulse {c : Constants} (A : Shear c) {l : ℝ} (hl : 1 ≤ l)
    (b : ℝ) (z : Label) {x : Amp} (hx : Amplitude x)
    (hw : ∀ k, Amplitude (weightAmp (labelWeight k) x)) :
    let y := b • amplitude c.hbar z
    let W := fun f : Amp => ampLp (weightAmp (labelWeight 2) (dilate l (l • f)))
    let F := responseLargeKickCenterLabel A
      (show 0 < max 1 l from zero_lt_one.trans_le (le_max_left ..))
    let D := fun f : Amp => let u := dilate l (l • f)
      ampLp (weightAmp (labelWeight 2)
        (responseLargeKickCenterLabel A (show (0 : ℝ) < 1 from zero_lt_one) u - u))
    W (scaleKickCentre A l (x+y)) = W x + W y + D (x+y) ∧
      W (responseUndo A l x) = W x - D x ∧
      W (x + (F (x+y) - F x)) = W x + W y + D (x+y) - D x := by
  intro y W F D
  let lab (f : Amp) := dilate l (l • f)
  let G := responseLargeKickCenterLabel A (L := 1) zero_lt_one
  have hp : 0 < l := zero_lt_one.trans_le hl
  have hScale (f : Amp) : scaleKickCentre A l f = F f := by
    have h : scaleKickCentre A (max 1 l) f = F f :=
      dite_eq_left (zero_lt_one.trans_le (le_max_left ..))
    rwa [max_eq_right hl] at h
  have hAdd {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
      (hfW : Amplitude (weightAmp (labelWeight 2) f))
      (hgW : Amplitude (weightAmp (labelWeight 2) g)) : W (f+g) = W f + W g := by
    simpa only [one_smul] using broad_lab_sum hl hf hg hfW hgW 1
  have hSub {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
      (hfW : Amplitude (weightAmp (labelWeight 2) f))
      (hgW : Amplitude (weightAmp (labelWeight 2) g)) : W (f-g) = W f - W g := by
    simpa only [neg_smul, one_smul, sub_eq_add_neg] using broad_lab_sum hl hf hg hfW hgW (-1)
  have hF {f : Amp} (hf : Amplitude f) (hfW : ∀ k, Amplitude (weightAmp (labelWeight k) f)) :
      Amplitude (F f) ∧ ∀ k, Amplitude (weightAmp (labelWeight k) (F f)) := by
    have h := newtonFittedCenter_amplitudes A
      (zero_lt_one.trans_le (le_max_left 1 l)) hf hfW
    exact ⟨h.1, h.2.2.1⟩
  have hLab {f : Amp} (hf : Amplitude f) (hfW : ∀ k, Amplitude (weightAmp (labelWeight k) f)) :
      Amplitude (lab f) ∧ ∀ k, Amplitude (weightAmp (labelWeight k) (lab f)) := by
    have hs := line_valid hf l
    refine ⟨dilate_valid hp hs, fun k => ?_⟩
    have hWeighted : Amplitude (weightAmp (labelWeight k) (l • f)) := by
      rw [weightAmp_real_smul]
      exact line_valid (hfW k) l
    exact (response_dilated_label_weight_bound hl hs k hWeighted).1
  have hRead {f : Amp} (hf : Amplitude f) (hfW : ∀ k, Amplitude (weightAmp (labelWeight k) f)) :
      W (F f) = W f + D f := by
    have hUnit := newtonFittedCenter_amplitudes A (L := 1) zero_lt_one
      (hLab hf hfW).1 (hLab hf hfW).2
    have hKick : lab (F f) =ᵐ[volume] G (lab f) := by
      have h : lab (scaleKickCentre A l f) =ᵐ[volume] G (lab f) := by
        simpa only [scaleKickCentre, dite_eq_left hp, G, lab] using broad_lab_kick A hp f
      rwa [hScale] at h
    have hSame : W (F f) = ampLp (weightAmp (labelWeight 2) (G (lab f))) :=
      ampLp_congr ((hLab (hF hf hfW).1 (hF hf hfW).2).2 2) (hUnit.2.2.1 2)
        (hKick.mono fun k hk => congrArg (fun v => (labelWeight 2 k : ℂ) • v) hk)
    have hDrift : D f = ampLp (weightAmp (labelWeight 2) (G (lab f))) - W f := by
      change ampLp (weightAmp (labelWeight 2) (G (lab f) - lab f)) = _
      rw [weightAmp_sub, ampLp_sub (hUnit.2.2.1 2) ((hLab hf hfW).2 2)]
    rw [hSame, hDrift]
    abel
  have hy : Amplitude y := line_valid (amplitude_valid c.quantum z) b
  have hyW (k : ℕ) : Amplitude (weightAmp (labelWeight k) y) := by
    change Amplitude (weightAmp (labelWeight k) (b • amplitude c.hbar z))
    rw [weightAmp_real_smul]
    exact line_valid (weighted_amplitude_valid k c.quantum z) b
  have hxy : Amplitude (x+y) := amplitude_add hx hy
  have hxyW (k : ℕ) : Amplitude (weightAmp (labelWeight k) (x+y)) := by
    rw [weighted_amp_add]
    exact amplitude_add (hw k) (hyW k)
  have hFx := hF hx hw
  have hFxy := hF hxy hxyW
  have hInput := hAdd hx hy (hw 2) (hyW 2)
  refine ⟨?_, ?_, ?_⟩
  · rw [hScale, hRead hxy hxyW, hInput]
  · have hDrift : Amplitude (weightAmp (labelWeight 2) (F x - x)) := by
      rw [weightAmp_sub]
      exact amplitude_sub (hFx.2 2) (hw 2)
    rw [responseUndo, hScale, hSub hx (amplitude_sub hFx.1 hx) (hw 2) hDrift,
      hSub hFx.1 hx (hFx.2 2) (hw 2), hRead hx hw]
    abel
  · have hDiff : Amplitude (weightAmp (labelWeight 2) (F (x+y) - F x)) := by
      rw [weightAmp_sub]
      exact amplitude_sub (hFxy.2 2) (hFx.2 2)
    rw [hAdd hx (amplitude_sub hFxy.1 hFx.1) (hw 2) hDiff,
      hSub hFxy.1 hFx.1 (hFxy.2 2) (hFx.2 2), hRead hxy hxyW, hRead hx hw, hInput]
    abel

end QG.Scalar.Dynamics.Radiation
