import QG.Scalar.Dynamics.Einstein.MarkedWords.Transport
import QG.Scalar.Fields.Operators.MarkedInstantaneous

/-! The exact change of cut frame across a physical kick. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private marked_field_mul marked_field_zero from QG.Scalar.Fields.Operators.MarkedInstantaneous
open private toAmp_zero toAmp_add from QG.Scalar.Fields.Operators.Restart
open private dilate_add_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

private theorem kick_toAmp (c : Constants) (z : Label) :
    toAmp c (energyData c z) = amplitude c.hbar z := by
  funext k
  by_cases hk : k = 0
  · subst k
    funext i
    simp [toAmp, energyData, toEnergy, weightedAmp, amplitude]
  · have hs : 0 < Real.sqrt (c.hbar * ‖k‖) :=
      Real.sqrt_pos.2 (mul_pos c.quantum (norm_pos_iff.mpr hk))
    simp only [toAmp, energyData, toEnergy, weightedAmp, smul_smul,
      inv_mul_cancel₀ hs.ne', one_smul]

/-- The zero-centre cut frame is the entry identification. -/
theorem cutFrame_zero (w : Field x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) (L : ℝ) :
    cutFrame w L 0 = cutEntry x L := by
  ext v
  have hd : dilate L (0 : Amp) = 0 := by
    funext k i
    simp [dilate]
  rw [cutFrame, LinearIsometryEquiv.trans_apply, toAmp_zero, hd, smul_zero,
    marked_field_zero w A S B hx]

/-- The installed kick adds the label's energy data to the cut centre.
The Weyl phase has modulus one and is the same for every input vector. -/
theorem cutFrame_kick (w : Field x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    {L : ℝ} (hL : 0 < L) {y : Amp} (hy : Amplitude (toAmp c y)) (z : Label) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ v : x.H.E,
      w.W (L • dilate L (amplitude c.hbar z)) (cutFrame w L y v) =
        ω • cutFrame w L (y + energyData c z) v := by
  let f := L • dilate L (amplitude c.hbar z)
  let g := L • dilate L (toAmp c y)
  have hf : Amplitude f := line_valid (dilate_valid hL (amplitude_valid c.quantum z)) L
  have hg : Amplitude g := line_valid (dilate_valid hL hy) L
  refine ⟨ordinaryPhase f g, ?_, fun v => ?_⟩
  · simp [ordinaryPhase, Complex.norm_exp]
  · have hfg : f + g = L • dilate L (toAmp c (y + energyData c z)) := by
      rw [toAmp_add, kick_toAmp, dilate_add_amp, smul_add, add_comm]
    simpa only [cutFrame, LinearIsometryEquiv.trans_apply, hfg] using
      marked_field_mul w A S B hx hf hg (cutEntry x L v)

end QG.Scalar.Dynamics.Einstein
