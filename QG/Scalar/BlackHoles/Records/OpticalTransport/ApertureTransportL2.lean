import QG.Scalar.BlackHoles.Records.OpticalTransport.CompactSliceDerivative
import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalTransportSpectrum
import QG.Scalar.BlackHoles.Records.OpticalTransport.AperturePullbackEquation
import QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalTransport
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! The strong transport equation of the exact aperture pullback on
the full Lebesgue line. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open private opticalBplus_smooth opticalTransportCorrection_support from
  QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalTransportSpectrum
open private opticalBplus_memLp from QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalTransport

variable {d : Mesh} {R : ℝ}

private def opticalCorrectionSupport : Set ℝ := Icc (0.6 * Lw d R) (5.4 * Lw d R)

private theorem opticalCorrection_joint_smooth (a : Aperture d R) (hR : 0 < R)
    {f : Wave} (hf : positiveBand f) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => opticalTransportCorrection a p.1 f p.2) := by
  let L := Lw d R
  let K := fun p : ℝ × ℝ => (p.1 / L, p.2 / L)
  have hL : 0 < L := Real.rpow_pos_of_pos hR _
  have he (z : ℝ) : L * (z / L) = z := by field_simp [hL.ne']
  have hG (p : ℝ × ℝ) : a.G p.1 p.2 = L * normalizedApertureFlow a (K p) := by
    unfold normalizedApertureFlow
    change a.G p.1 p.2 = L * (a.G (L * (p.1/L)) (L * (p.2/L)) / L)
    rw [he, he, he]
  have hJ (p : ℝ × ℝ) : deriv (a.G p.1) p.2 = normalizedApertureJacobian a (K p) := by
    change _ = normalizedApertureJacobian a (p.1/L, p.2/L)
    rw [normalizedApertureJacobian_eq a hR, he, he]
  have hK : ContDiff ℝ ∞ K := by dsimp only [K]; fun_prop
  have hFlow : ContDiff ℝ ∞ (fun p : ℝ × ℝ => a.G p.1 p.2) := by
    simp_rw [hG]
    exact contDiff_const.mul ((normalizedApertureFlow_contDiff a hR).comp hK)
  have hJac : ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv (a.G p.1) p.2) := by
    simp_rw [hJ]
    exact (normalizedApertureJacobian_contDiff a hR).comp hK
  have hB := opticalBplus_smooth hf
  unfold opticalTransportCorrection aperturePullback
  exact ((Complex.ofRealCLM.contDiff.comp
    (hJac.sqrt fun p => (aperture_flow_jacobian_pos a hR p.1 p.2).ne')).mul (hB.comp hFlow)).sub
      (hB.comp contDiff_snd)

private theorem opticalCorrection_zeros (a : Aperture d R) (hR : 0 < R)
    (f : Wave) (s x : ℝ) (hx : x ∉ opticalCorrectionSupport (d := d) (R := R)) :
    opticalTransportCorrection a s f x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (opticalTransportCorrection_support a hR s f h)

private def opticalCorrectionDerivative (a : Aperture d R) (f : Wave) (p : ℝ × ℝ) : ℂ :=
  fderiv ℝ (fun z : ℝ × ℝ => opticalTransportCorrection a z.1 f z.2) p (1, 0)

private theorem opticalCorrectionDerivative_hasDerivAt (a : Aperture d R) (hR : 0 < R)
    {f : Wave} (hf : positiveBand f) (s x : ℝ) :
    HasDerivAt (fun b => opticalTransportCorrection a b f x)
      (opticalCorrectionDerivative a f (s, x)) s := by
  have hl : HasDerivAt (fun b : ℝ => (b, x)) ((1, 0) : ℝ × ℝ) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s x)
  exact (((opticalCorrection_joint_smooth a hR hf).differentiable (by simp)) (s, x)).hasFDerivAt.comp_hasDerivAt s hl

private theorem opticalCorrectionDerivative_eq (a : Aperture d R) (hR : 0 < R)
    {f : Wave} (hf : positiveBand f) (s x : ℝ) :
    opticalCorrectionDerivative a f (s, x) =
      aperturePullback a s (apertureTransportVector a (Bplus f)) x := by
  have h := (aperturePullback_hasDerivAt a hR ((opticalBplus_smooth hf).differentiable (by simp)) s x).sub_const
    (Bplus f x)
  exact (opticalCorrectionDerivative_hasDerivAt a hR hf s x).deriv.symm.trans h.deriv

private theorem opticalCorrectionDerivative_continuous (a : Aperture d R) (hR : 0 < R)
    {f : Wave} (hf : positiveBand f) : Continuous (opticalCorrectionDerivative a f) :=
  ((opticalCorrection_joint_smooth a hR hf).fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const

private theorem opticalCorrectionDerivative_zeros (a : Aperture d R) (hR : 0 < R)
    {f : Wave} (hf : positiveBand f) (s x : ℝ) (hx : x ∉ opticalCorrectionSupport (d := d) (R := R)) :
    opticalCorrectionDerivative a f (s, x) = 0 := by
  have hd := opticalCorrectionDerivative_hasDerivAt a hR hf s x
  rw [show (fun b => opticalTransportCorrection a b f x) = (fun _ => 0) from
    funext fun b => opticalCorrection_zeros a hR f b x hx] at hd
  exact hd.deriv.symm.trans (hasDerivAt_const s (0 : ℂ)).deriv

/-- The exact half-density transport acting on the full-line prepared
wave in Lebesgue (L^2). -/
def opticalPullbackLp (a : Aperture d R) (hR : 0 < R) {f : Wave}
    (hf : positiveBand f) (b : ℝ) : ℝ →₂[volume] ℂ :=
  compactSliceLp (S := opticalCorrectionSupport (d := d) (R := R)) isCompact_Icc
    ((opticalCorrection_joint_smooth a hR hf).continuous.comp (continuous_const.prodMk continuous_id))
    (opticalCorrection_zeros a hR f b) + (opticalBplus_memLp hf).toLp (Bplus f)

/-- The transported first-order spatial generator in the same
whole-line (L^2) carrier. -/
def opticalPullbackDerivativeLp (a : Aperture d R) (hR : 0 < R) {f : Wave}
    (hf : positiveBand f) (b : ℝ) : ℝ →₂[volume] ℂ :=
  compactSliceLp (S := opticalCorrectionSupport (d := d) (R := R)) isCompact_Icc
    ((opticalCorrectionDerivative_continuous a hR hf).comp (continuous_const.prodMk continuous_id))
    (opticalCorrectionDerivative_zeros a hR hf b)

theorem opticalPullbackLp_ae (a : Aperture d R) (hR : 0 < R) {f : Wave}
    (hf : positiveBand f) (b : ℝ) :
    (opticalPullbackLp a hR hf b : Wave) =ᵐ[volume] aperturePullback a b (Bplus f) := by
  unfold opticalPullbackLp
  refine (Lp.coeFn_add _ _).trans ?_
  filter_upwards [compactSliceLp_ae (S := opticalCorrectionSupport (d := d) (R := R)) isCompact_Icc
    ((opticalCorrection_joint_smooth a hR hf).continuous.comp (continuous_const.prodMk continuous_id))
    (opticalCorrection_zeros a hR f b), (opticalBplus_memLp hf).coeFn_toLp] with x ha hb
  change _ = opticalTransportCorrection a b f x at ha
  rw [Pi.add_apply, ha, hb, opticalTransportCorrection, sub_add_cancel]

theorem opticalPullbackDerivativeLp_ae (a : Aperture d R) (hR : 0 < R) {f : Wave}
    (hf : positiveBand f) (b : ℝ) :
    (opticalPullbackDerivativeLp a hR hf b : Wave) =ᵐ[volume]
      aperturePullback a b (apertureTransportVector a (Bplus f)) :=
  (compactSliceLp_ae _ _ _).mono fun x h => h.trans (opticalCorrectionDerivative_eq a hR hf b x)

/-- The spatial transport generator commutes with the full flow on
prepared waves. This converts the derivative to an action on the
current, rather than initial, packet. -/
theorem opticalPullbackDerivativeLp_generator_ae (a : Aperture d R) (hR : 0 < R) {f : Wave}
    (hf : positiveBand f) (b : ℝ) :
    (opticalPullbackDerivativeLp a hR hf b : Wave) =ᵐ[volume]
      apertureTransportVector a (aperturePullback a b (Bplus f)) := by
  have hX : Differentiable ℝ (aperturePullback a b (Bplus f)) := by
    have hs := (opticalCorrection_joint_smooth a hR hf).comp
      ((contDiff_const (c := b)).prodMk contDiff_id)
    have hC := (hs.add (opticalBplus_smooth hf)).differentiable (by simp)
    have he : (fun x => opticalTransportCorrection a b f x + Bplus f x) =
        aperturePullback a b (Bplus f) := by
      funext x
      simp [opticalTransportCorrection]
    rw [← he]
    exact hC
  refine (opticalPullbackDerivativeLp_ae a hR hf b).mono fun x hx => hx.trans ?_
  have hh := aperturePullback_hasDerivAt a hR hX 0 x
  have hcomp (s : ℝ) :
      aperturePullback a (b + s) (Bplus f) x =
        aperturePullback a s (aperturePullback a b (Bplus f)) x :=
    congrFun (aperturePullback_add a hR b s _) x
  have hs' : HasDerivAt
      (fun s => aperturePullback a s (aperturePullback a b (Bplus f)) x)
      (aperturePullback a b (apertureTransportVector a (Bplus f)) x) 0 := by
    have hs₀ : HasDerivAt (fun s => aperturePullback a (b + s) (Bplus f) x)
        (aperturePullback a b (apertureTransportVector a (Bplus f)) x) 0 := by
      have hp := aperturePullback_hasDerivAt a hR
        ((opticalBplus_smooth hf).differentiable (by simp)) (b + 0) x
      simpa only [add_zero] using hp.comp_const_add b 0
    exact hs₀.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => (hcomp s).symm)
  rw [hs'.unique hh, aperturePullback_zero]

/-- The uncompressed transport uses the actual first-order graph
generator as a strong derivative, for every signed flow date. -/
theorem opticalPullbackLp_hasDerivAt (a : Aperture d R) (hR : 0 < R) {f : Wave}
    (hf : positiveBand f) (b : ℝ) :
    HasDerivAt (opticalPullbackLp a hR hf) (opticalPullbackDerivativeLp a hR hf b) b := by
  have hd := compactSliceLp_hasDerivAt
    (S := opticalCorrectionSupport (d := d) (R := R)) isCompact_Icc
    ((opticalCorrection_joint_smooth a hR hf).continuous)
    (opticalCorrectionDerivative_continuous a hR hf)
    (opticalCorrection_zeros a hR f) (opticalCorrectionDerivative_zeros a hR hf)
    (opticalCorrectionDerivative_hasDerivAt a hR hf) b
  exact hd.add_const ((opticalBplus_memLp hf).toLp (Bplus f))

end QG.Scalar.Records
