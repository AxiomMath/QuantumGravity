import QG.Scalar.Measurements.Stations.Optics.StationLaunchInverse
import Mathlib.MeasureTheory.Function.Jacobian

/-! Push a compact optical test to quotient coordinates, with its Jacobian. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel.Null

set_option autoImplicit false
set_option maxHeartbeats 1100000

local instance launchPushHaar : (volume : Measure QuotientPoint).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

/-- The weight is smooth near the points used in the test. The resulting
identity holds for an arbitrary scalar reading in the quotient chart. -/
theorem stationLaunchPush {U : Set QuotientPoint} {Q : QuotientPoint → QuotientPoint}
    (hU : IsOpen U) (hi : InjOn Q U) (hq : ∀ p ∈ U, ContDiffAt ℝ ∞ Q p)
    (hd : ∀ p ∈ U, Function.Bijective (fderiv ℝ Q p))
    {m : QuotientPoint → ℝ} (hm : ∀ p ∈ U, ContDiffAt ℝ ∞ m (Q p))
    {f : QuotientPoint → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ U) :
    ∃ g : QuotientPoint → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      tsupport g ⊆ Q '' tsupport f ∧ ∀ h : QuotientPoint → ℝ,
      (∫ a, g a * h a) = ∫ p, f p * (m (Q p) * h (Q p)) := by
  classical
  let R := Function.invFunOn Q U
  let Y (a : QuotientPoint) := f (R a) * m a / |(fderiv ℝ Q (R a)).det|
  let g := (Q '' U).indicator Y
  have hC : IsCompact (Q '' tsupport f) :=
    hc.image_of_continuousOn fun p hp => (hq p (hs hp)).continuousAt.continuousWithinAt
  have hR (p : QuotientPoint) (hp : p ∈ U) : R (Q p) = p := hi.leftInvOn_invFunOn hp
  have hSupp : tsupport g ⊆ Q '' tsupport f := by
    refine closure_minimal (fun a ha => ?_) hC.isClosed
    have hua : a ∈ Q '' U := by
      by_contra h
      exact ha (indicator_of_notMem h Y)
    obtain ⟨p,hp,rfl⟩ := hua
    refine ⟨p,?_,rfl⟩
    by_contra hn
    apply ha
    rw [show g (Q p) = Y (Q p) from indicator_of_mem (mem_image_of_mem _ hp) Y]
    simp only [Y,hR p hp,image_eq_zero_of_notMem_tsupport hn,zero_mul,zero_div]
  refine ⟨g,contDiff_iff_contDiffAt.mpr ?_,hC.of_isClosed_subset (isClosed_tsupport g) hSupp,
    hSupp,?_⟩
  · intro a
    by_cases ha : a ∈ tsupport g
    · obtain ⟨p,hp,rfl⟩ := hSupp ha
      obtain ⟨ho,hr,hj,hpos⟩ :=
        stationLaunchInverse (hU.mem_nhds (hs hp)) hi (hq p (hs hp)) (hd p (hs hp))
      have he : g =ᶠ[𝓝 (Q p)] Y :=
        Filter.Eventually.mono ho fun z ha => indicator_of_mem (show z ∈ Q '' U from ha) Y
      have hJac : ContDiffAt ℝ ∞ (fun z => |(fderiv ℝ Q z).det|) (R (Q p)) := by
        rw [hR p (hs hp)]
        exact hj
      refine ContDiffAt.congr_of_eventuallyEq (f := Y) ?_ he
      exact ((hf.contDiffAt.comp _ hr).mul (hm p (hs hp))).div (hJac.comp _ hr)
        (by change |(fderiv ℝ Q (R (Q p))).det| ≠ 0; rw [hR p (hs hp)]; exact hpos.ne')
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp ha)
  · intro h
    calc
      (∫ a, g a * h a) = ∫ a in Q '' tsupport f, g a * h a := by
        symm
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha =>
          mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport (fun h => ha (hSupp h))) _
      _ = ∫ p in tsupport f, f p * (m (Q p) * h (Q p)) := by
        rw [integral_image_eq_integral_abs_det_fderiv_smul volume (isClosed_tsupport f).measurableSet
          (fun p hp => ((hq p (hs hp)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
          (hi.mono hs)]
        refine setIntegral_congr_fun (isClosed_tsupport f).measurableSet fun p hp => ?_
        have hd' := (stationLaunchInverse (hU.mem_nhds (hs hp)) hi (hq p (hs hp))
          (hd p (hs hp))).2.2.2
        simp only [smul_eq_mul,g,indicator_of_mem (mem_image_of_mem _ (hs hp)),Y,hR p (hs hp)]
        field_simp
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hp =>
        mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hp) _

end QG.Scalar.Measurements.Stations
