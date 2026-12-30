import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxPole
import QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi

/-! Quotient derivatives on the zero angular coordinate slice. -/

noncomputable section

open Filter QG.ScalarModel
open QG.ScalarModel.Null (QuotientPoint)
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq
  radial_angular_comm radialSliceDeriv_contDiffAt from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedFluxPole_radial_derivative from QG.Scalar.Measurements.NullFaces.Flux.SeedFluxPole

set_option autoImplicit false

private def seedMasterScalarPole (a : QuotientPoint) : Four := facePastArealPole a.1 a.2

private theorem seedMasterScalarPole_smooth : ContDiff ℝ ∞ seedMasterScalarPole :=
  (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)

private theorem seedMasterScalarPole_d4_u {f : Function4} {a : QuotientPoint}
    (hf : DifferentiableAt ℝ f (seedMasterScalarPole a)) :
    d4 f 0 (seedMasterScalarPole a) = angularSliceDeriv (f ∘ seedMasterScalarPole) a := by
  have hLine : HasDerivAt (fun s : ℝ => seedMasterScalarPole (s,a.2)) (unit4 0) a.1 := by
    simpa only [seedMasterScalarPole,facePastArealPole,one_smul] using
      ((hasDerivAt_id' a.1).smul_const (unit4 0)).add_const (a.2 • unit4 1)
  exact (hf.hasFDerivAt.comp_hasDerivAt a.1 hLine).deriv.symm

private theorem seedMasterScalarPole_d4_r {f : Function4} {a : QuotientPoint}
    (hf : DifferentiableAt ℝ f (seedMasterScalarPole a)) :
    d4 f 1 (seedMasterScalarPole a) = radialSliceDeriv (f ∘ seedMasterScalarPole) a :=
  seedFluxPole_radial_derivative hf

private theorem seedMasterScalar_angularSmooth {f : QuotientPoint → ℝ} {a : QuotientPoint}
    (hf : ContDiffAt ℝ 2 f a) : ContDiffAt ℝ 1 (angularSliceDeriv f) a := by
  have h : ContDiffAt ℝ 1 (fderiv ℝ f) a := hf.fderiv_right (by norm_num)
  apply (h.clm_apply (contDiffAt_const (c := ((1,0) : QuotientPoint)))).congr_of_eventuallyEq
  exact (hf.eventually (by simp)).mono fun _ hq => angularSliceDeriv_eq
    (hq.differentiableAt two_ne_zero)

private theorem seedMasterScalar_quotient_divergence {ψ A B : QuotientPoint → ℝ} {a : QuotientPoint}
    (hψ : ContDiffAt ℝ 2 ψ a) (hA : DifferentiableAt ℝ A a) (hB : DifferentiableAt ℝ B a) :
    angularSliceDeriv (fun q => -(q.2^2) * radialSliceDeriv ψ q) a +
      radialSliceDeriv (fun q => -(q.2^2) * angularSliceDeriv ψ q + A q + B q) a =
      -(2 * a.2 * radialSliceDeriv (angularSliceDeriv (fun q => q.2 * ψ q)) a) +
        radialSliceDeriv A a + radialSliceDeriv B a := by
  have hu := (seedMasterScalar_angularSmooth hψ).differentiableAt_one
  have hr := (radialSliceDeriv_contDiffAt (m := 1) hψ).differentiableAt_one
  have h1 : angularSliceDeriv (fun q => -(q.2^2) * radialSliceDeriv ψ q) a =
      -(a.2^2) * angularSliceDeriv (radialSliceDeriv ψ) a :=
    ((seedUpper_sliceU hr).const_mul (-(a.2^2))).deriv
  have h2 := (((((hasDerivAt_id' a.2).pow 2).neg.fun_mul (seedUpper_sliceR hu)).add (seedUpper_sliceR hA)).add
    (seedUpper_sliceR hB)).deriv
  have h2' : radialSliceDeriv (fun q => -(q.2^2) * angularSliceDeriv ψ q + A q + B q) a =
      -(2*a.2) * angularSliceDeriv ψ a - a.2^2 * radialSliceDeriv (angularSliceDeriv ψ) a +
        radialSliceDeriv A a + radialSliceDeriv B a := by
    change radialSliceDeriv (fun q => -(q.2^2) * angularSliceDeriv ψ q + A q + B q) a = _ at h2
    rw [h2]
    simp [Pi.neg_apply, Pi.pow_apply]
    ring
  have hMul : angularSliceDeriv (fun q => q.2 * ψ q) =ᶠ[𝓝 a]
      fun q => q.2 * angularSliceDeriv ψ q := by
    filter_upwards [hψ.eventually (by simp)] with q hq
    exact ((seedUpper_sliceU (hq.differentiableAt two_ne_zero)).const_mul q.2).deriv
  have hMulR : radialSliceDeriv (angularSliceDeriv (fun q => q.2 * ψ q)) a =
      angularSliceDeriv ψ a + a.2 * radialSliceDeriv (angularSliceDeriv ψ) a := by
    have hLine : Tendsto (fun s : ℝ => (a.1,s)) (𝓝 a.2) (𝓝 a) :=
      (continuous_const.prodMk continuous_id).continuousAt
    change deriv ((angularSliceDeriv fun q => q.2 * ψ q) ∘ fun s => (a.1,s)) a.2 = _
    rw [(hMul.comp_tendsto hLine).deriv_eq]
    change deriv (fun s => s * angularSliceDeriv ψ (a.1,s)) a.2 = _
    simpa only [one_mul] using ((hasDerivAt_id' a.2).fun_mul (seedUpper_sliceR hu)).deriv
  rw [h1,h2',hMulR,← radial_angular_comm hψ]
  ring

end QG.Scalar.Laboratory
