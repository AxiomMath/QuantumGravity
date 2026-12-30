import QG.Scalar.Fields.Operators.Extension

/-! The initial commuting pulse has the exact ordinary Weyl action after
the prescribed dilation and strength scaling. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson

private theorem shiftAmp_dilate (L : ℝ) (f : Amp) :
    shiftAmp (dilate L f) = dilate L (shiftAmp f) := by
  funext k i
  by_cases hi : i = sc <;>
    simp only [shiftAmp, rotateScalar, signAmp, undoScalar, realMate, dilate, smul_neg, hi,
      ite_true, ite_false, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, map_mul, map_neg,
      Complex.conj_ofReal, Complex.conj_I] <;> ring

private theorem shift_dilate_eq_zero {L : ℝ} (hL : 0 < L) {f : Amp}
    (hf : Amplitude f) (hzero : shift f = 0) : shift (dilate L f) = 0 := by
  have he := shift_rep hf
  rw [hzero] at he
  have hsoft : shiftAmp f =ᵐ[volume] 0 := he.symm.trans realFrame_rep_zero
  have hd : shiftAmp (dilate L f) =ᵐ[volume] 0 := by
    rw [shiftAmp_dilate]
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae hsoft]
      with k hk
    funext i
    simp only [dilate, hk, Pi.zero_apply, mul_zero]
  have hz := (shift_rep (dilate_valid hL hf)).trans hd
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [realFrame_inner_rep, realFrame_pair_congr hz hz]
  simp [pairAmp]

/-- The first displacement in the actual closing history is a conjugated
ordinary Weyl displacement for every positive scale and real strength. -/
theorem sharpReturn_firstKick_eq_ordinary {c : Constants} {x : Realized c}
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (w : Field x) (z : Label) (hz : commutingShift z = 0) {L : ℝ} (hL : 0 < L) (b : ℝ)
    (v : x.H.E) :
    w.W ((L*b) • dilate L (amplitude c.hbar z)) (x.J v) =
      x.J (S.displacement ((L*b) • dilate L (amplitude c.hbar z)) v) := by
  have hvalid := amplitude_valid c.quantum z
  have hbase := shift_dilate_eq_zero hL hvalid (shift_zero_of_commuting c.quantum hz)
  have hd := dilate_valid hL hvalid
  have he : (L*b) • dilate L (amplitude c.hbar z) =
      (↑(L*b) : ℂ) • dilate L (amplitude c.hbar z) := by
    funext k i
    rfl
  rw [he]
  have hs : shift ((↑(L*b) : ℂ) • dilate L (amplitude c.hbar z)) = 0 := by
    rw [shift_smul (L*b) hd, hbase, smul_zero]
  rw [field_action x A S B hx w (amplitude_smul _ hd), A.W_apply, hs, A.twist_zero]

end QG.Scalar.Fields
