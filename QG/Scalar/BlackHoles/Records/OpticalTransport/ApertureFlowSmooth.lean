import QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureFlowJacobian
import QG.Scalar.Geometry.Flow.ParameterIntegral
import Mathlib.Analysis.Calculus.FDeriv.Partial

/-! Smoothness of the actual joint time and space slit flow. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology Interval

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
variable {d : Mesh} {R : ℝ}

open private slitVelocity from QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureFlowGeometry

private theorem slitVelocity_contDiff (a : Aperture d R) (hR : 0 < R) (n : ℕ) :
    ContDiff ℝ n (slitVelocity a) := by
  let L := Lw d R
  have hL : 0 < L := Real.rpow_pos_of_pos hR _
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const : ContDiffAt ℝ n (fun _ : ℝ => (0 : ℝ)) 0).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds (mul_pos (by norm_num : 0 < (0.6 : ℝ)) hL)] with x hx
    have hz : a.cut (x / L) = 0 := by
      by_contra h
      exact ((div_lt_iff₀ hL).mpr hx).not_ge (a.plateau.2.2.2 (subset_tsupport _ h)).1
    simp [slitVelocity, show a.cut (x / Lw d R) = 0 from hz]
  · have hp : ContDiffAt ℝ n (fun x : ℝ => x / L) x := by fun_prop
    have hlog : ContDiffAt ℝ n Real.log (x / L) := Real.contDiffAt_log.2 (div_ne_zero hx hL.ne')
    have hlog' := hlog.comp (f := fun y : ℝ => y / L) x hp
    exact (contDiffAt_const.mul ((a.plateau.1 n).contDiffAt.comp x hp)).mul hlog'

private theorem contDiff_unitIntegral {n : ℕ} {f : (ℝ × ℝ) × ℝ → ℝ}
    (hf : ContDiff ℝ n f) : ContDiff ℝ n (fun p => ∫ x in (0 : ℝ)..1, f (p, x)) :=
  contDiffOn_univ.mp (Geometry.Dirichlet.contDiffOn_unitIntegral
    (O := univ) (U := univ) isOpen_univ isOpen_univ (subset_univ _) hf.contDiffOn)

private def apertureJacobian (a : Aperture d R) (p : ℝ × ℝ) : ℝ :=
  Real.exp (p.1 * ∫ s in (0 : ℝ)..1, deriv (slitVelocity a) (a.G (p.1 * s) p.2))

private theorem apertureJacobian_eq (a : Aperture d R) (hR : 0 < R) (p : ℝ × ℝ) :
    apertureJacobian a p = deriv (a.G p.1) p.2 := by
  rw [(aperture_flow_hasDerivAt_space a hR p.1 p.2).deriv]
  unfold apertureJacobian
  congr 1
  simpa only [smul_eq_mul, mul_zero, mul_one] using
    intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun s => deriv (slitVelocity a) (a.G s p.2)) p.1

private theorem apertureJacobian_contDiff (a : Aperture d R) (hR : 0 < R) (n : ℕ)
    (hG : ContDiff ℝ n (fun p : ℝ × ℝ => a.G p.1 p.2)) :
    ContDiff ℝ n (apertureJacobian a) := by
  have hv : ContDiff ℝ n (deriv (slitVelocity a)) :=
    ContDiff.deriv' (by simpa only [Nat.cast_succ] using slitVelocity_contDiff a hR (n + 1))
  have hc : ContDiff ℝ n (fun p : (ℝ × ℝ) × ℝ => (p.1.1 * p.2, p.1.2)) := by fun_prop
  exact (contDiff_fst.mul (contDiff_unitIntegral (hv.comp (hG.comp hc)))).exp

private theorem apertureFlow_hasFDerivAt (a : Aperture d R) (hR : 0 < R)
    (hJ : Continuous (apertureJacobian a)) (p : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => a.G p.1 p.2)
      ((slitVelocity a (a.G p.1 p.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        apertureJacobian a p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  let V := fun b x => ContinuousLinearMap.toSpanSingleton ℝ (slitVelocity a (a.G b x))
  let J := fun b x => ContinuousLinearMap.toSpanSingleton ℝ (apertureJacobian a (b, x))
  have hV : Continuous V.uncurry :=
    ((ContinuousLinearMap.lsmul ℝ ℝ).flip.continuous).comp
      ((slitVelocity_contDiff a hR 0).continuous.comp (aperture_flow_continuous_joint a hR))
  have hJ' : Continuous J.uncurry := ((ContinuousLinearMap.lsmul ℝ ℝ).flip.continuous).comp hJ
  have hb (p : ℝ × ℝ) : HasFDerivAt (fun b => a.G b p.2) (V p.1 p.2) p.1 := by
    have ht : HasDerivAt (fun b => a.G b p.2) (slitVelocity a (a.G p.1 p.2)) p.1 := (a.flow p.2).2 p.1
    exact ht.hasFDerivAt
  have hx (p : ℝ × ℝ) : HasFDerivAt (a.G p.1) (J p.1 p.2) p.2 := by
    change HasFDerivAt (a.G p.1)
      (ContinuousLinearMap.toSpanSingleton ℝ (apertureJacobian a p)) p.2
    rw [apertureJacobian_eq a hR]
    exact (aperture_flow_hasDerivAt_space a hR p.1 p.2).differentiableAt.hasDerivAt.hasFDerivAt
  apply (hasStrictFDerivAt_uncurry_coprod (f := a.G) (f₁ := V) (f₂ := J)
    (Eventually.of_forall hb) (Eventually.of_forall hx) hV.continuousAt hJ'.continuousAt).hasFDerivAt.congr_fderiv
  apply ContinuousLinearMap.ext
  intro z
  change z.1 * slitVelocity a (a.G p.1 p.2) + z.2 * apertureJacobian a p =
    slitVelocity a (a.G p.1 p.2) * z.1 + apertureJacobian a p * z.2
  ring

/-- The actual slit characteristic is jointly smooth in signed time and
position, including on the boundary of the cutoff and at fixed points. -/
theorem aperture_flow_contDiff (a : Aperture d R) (hR : 0 < R) (n : ℕ) :
    ContDiff ℝ n (fun p : ℝ × ℝ => a.G p.1 p.2) := by
  induction n with
  | zero => exact contDiff_zero.mpr (aperture_flow_continuous_joint a hR)
  | succ n hn =>
    have hJ := apertureJacobian_contDiff a hR n hn
    have hF := apertureFlow_hasFDerivAt a hR hJ.continuous
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun p => (hF p).differentiableAt, ?_, ?_⟩
    · simp
    · have hV := (slitVelocity_contDiff a hR n).comp hn
      rw [show fderiv ℝ (fun p : ℝ × ℝ => a.G p.1 p.2) = fun p =>
        slitVelocity a (a.G p.1 p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          apertureJacobian a p • ContinuousLinearMap.snd ℝ ℝ ℝ from
          funext (fun p => (hF p).fderiv)]
      exact (hV.smul contDiff_const).add (hJ.smul contDiff_const)

end QG.Scalar.Records
