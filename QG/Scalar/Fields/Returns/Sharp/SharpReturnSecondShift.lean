import QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick
import QG.Boson.FreeFlight
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! A free flight of a nonzero commuting label acquires a nonzero shift
at every nonzero duration. The exceptional radial spheres are null. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson

private theorem shiftAmp_dilate' (L : ℝ) (f : Amp) :
    shiftAmp (dilate L f) = dilate L (shiftAmp f) := by
  funext k i
  by_cases hi : i = sc <;>
    simp only [shiftAmp,rotateScalar,signAmp,undoScalar,realMate,dilate,smul_neg,hi,
      ite_true,ite_false,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,map_mul,map_neg,
      Complex.conj_ofReal,Complex.conj_I] <;> ring

private theorem shift_zero_iff_shiftAmp_zero {f : Amp} (hf : Amplitude f) :
    shift f = 0 ↔ shiftAmp f =ᵐ[volume] 0 := by
  constructor
  · intro h
    exact (shift_rep hf).symm.trans (h ▸ realFrame_rep_zero)
  · intro h
    have hz := (shift_rep hf).trans h
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [realFrame_inner_rep,realFrame_pair_congr hz hz]
    simp [pairAmp]

private theorem shift_dilate_zero {f : Amp} (hf : Amplitude f) {L : ℝ} (hL : 0 < L)
    (hz : shift f = 0) : shift (dilate L f) = 0 := by
  rw [shift_zero_iff_shiftAmp_zero (dilate_valid hL hf),shiftAmp_dilate']
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae
    ((shift_zero_iff_shiftAmp_zero hf).mp hz)] with k hk
  funext i
  simp only [dilate,hk,Pi.zero_apply,mul_zero]

private theorem shift_zero_mate {f : Amp} (hf : Amplitude f) (hz : shift f = 0) :
    rotateScalar f =ᵐ[volume] realMate (rotateScalar f) := by
  filter_upwards [(shift_zero_iff_shiftAmp_zero hf).mp hz] with k hk
  funext i
  have hi := congrFun hk i
  change -Complex.I * (rotateScalar f k i - realMate (rotateScalar f) k i) = 0 at hi
  exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero))

private theorem rotate_freeFlight' (t : ℝ) (g : Amp) :
    rotateScalar (freeFlight t g) = freeFlight t (rotateScalar g) := by
  funext k i
  by_cases hi : i = sc <;> simp [rotateScalar,signAmp,undoScalar,freeFlight,hi,mul_left_comm]

private theorem mate_freeFlight' (t : ℝ) (g : Amp) :
    realMate (freeFlight t g) = freeFlight (-t) (realMate g) := by
  funext k i
  simp [realMate,freeFlight,← Complex.exp_conj]

private theorem flight_phases_ne_ae {t : ℝ} (ht : t ≠ 0) :
    ∀ᵐ k : Space3 ∂volume,
      Complex.exp (-Complex.I * (t * ‖k‖ : ℝ)) ≠ Complex.exp (Complex.I * (t * ‖k‖ : ℝ)) := by
  have hSpheres : ∀ᵐ k : Space3 ∂volume, ∀ n : ℤ,
      k ∉ Metric.sphere 0 (-(n : ℝ) * Real.pi / t) := by
    apply ae_all_iff.mpr
    intro n
    apply ae_iff.mpr
    rw [show {k : Space3 | ¬ k ∉ Metric.sphere 0 (-(n : ℝ) * Real.pi / t)} =
      Metric.sphere 0 (-(n : ℝ) * Real.pi / t) by ext k; simp]
    exact Measure.addHaar_sphere (volume : Measure Space3) _ _
  filter_upwards [hSpheres] with k hk he
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hi := congrArg Complex.im hn
  norm_num [Complex.add_im,Complex.mul_im,Complex.mul_re] at hi
  apply hk n
  rw [Metric.mem_sphere,dist_zero_right,eq_div_iff ht]
  linarith

private theorem freeFlight_shift_ne_zero {g : Amp} (hg : Amplitude g) (hgN : 0 < normAmp g)
    (hgshift : shift g = 0) {t : ℝ} (ht : t ≠ 0) : shift (freeFlight t g) ≠ 0 := by
  intro hz
  have hin := shift_zero_mate hg hgshift
  have hout := shift_zero_mate (freeFlight_valid t hg) hz
  rw [rotate_freeFlight',mate_freeFlight'] at hout
  have hrot : rotateScalar g =ᵐ[volume] 0 := by
    filter_upwards [hin,hout,flight_phases_ne_ae ht] with k hk he hphase
    funext i
    have hh := congrFun he i
    change Complex.exp (-Complex.I * (t * ‖k‖ : ℝ)) * rotateScalar g k i =
      Complex.exp (-Complex.I * ((-t) * ‖k‖ : ℝ)) * realMate (rotateScalar g) k i at hh
    rw [← hk,show -Complex.I * ((-t) * ‖k‖ : ℝ) = Complex.I * (t * ‖k‖ : ℝ) by push_cast; ring] at hh
    exact (mul_eq_zero.mp (show (_ - _) * rotateScalar g k i = 0 by rw [sub_mul,hh,sub_self])).resolve_left
      (sub_ne_zero.mpr hphase)
  have hgZero : g =ᵐ[volume] 0 := by
    filter_upwards [hrot] with k hk
    funext i
    rw [← undo_rotate g]
    simp [undoScalar,hk]
  have hPair := realFrame_pair_congr hgZero hgZero
  rw [normAmp,hPair] at hgN
  simp [pairAmp] at hgN

/-- The negative freely flown configuration kick has nonzero commuting
shift at every nonzero date, physical dilation and nonzero strength. -/
theorem sharpReturn_second_shift_ne_zero {c : Constants} (z : Label)
    (hz : commutingShift z = 0) (hgN : 0 < normAmp (amplitude c.hbar z))
    {L : ℝ} (hL : 0 < L) {b t : ℝ} (hb : b ≠ 0) (ht : t ≠ 0) :
    shift ((L*b) • dilate L (-freeFlight t (amplitude c.hbar z))) ≠ 0 := by
  let g := amplitude c.hbar z
  have hg : Amplitude g := amplitude_valid c.quantum z
  have hn : Amplitude (-freeFlight t g) := amplitude_neg (freeFlight_valid t hg)
  intro h
  change shift (((L*b : ℝ) : ℂ) • dilate L (-freeFlight t g)) = 0 at h
  rw [shift_smul _ (dilate_valid hL hn)] at h
  have hd := (smul_eq_zero.mp h).resolve_left (mul_ne_zero hL.ne' hb)
  have hi := shift_dilate_zero (dilate_valid hL hn) (inv_pos.mpr hL) hd
  have hInv := dilate_inverse (L := L⁻¹) (inv_pos.mpr hL) (-freeFlight t g)
  rw [inv_inv] at hInv
  rw [hInv,shift_neg (freeFlight_valid t hg)] at hi
  exact freeFlight_shift_ne_zero hg hgN (shift_zero_of_commuting c.quantum hz) ht (neg_eq_zero.mp hi)

end QG.Scalar.Fields
