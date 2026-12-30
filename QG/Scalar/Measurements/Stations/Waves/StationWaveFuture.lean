import QG.Scalar.Geometry.Flow.ParameterIntegral
import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
import Mathlib.MeasureTheory.Integral.Prod

/-! Regularity and integral identities for the future primitive of the forcing cost. -/

open MeasureTheory Set

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

private theorem advanced_signedFuture {R : ℝ} (hR : 0 < R) {Q : ℝ × ℝ → ℝ}
    (hQ : ContDiff ℝ 1 Q) :
    let P (p : ℝ × ℝ) := ∫ t in p.1..R, Q (t,p.2)
    ContDiff ℝ 1 P ∧ (∀ p, angularSliceDeriv P p = -Q p) ∧
      (∫ x in (0:ℝ)..R, P (0,x)) = ∫ t in (0:ℝ)..R, ∫ x in (0:ℝ)..R, Q (t,x) := by
  intro P
  refine ⟨?_, ?_, ?_⟩
  · let A (q : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
      (q.1.1 + (R - q.1.1) * q.2, q.1.2)
    have hA : ContDiff ℝ 1 A := by unfold A; fun_prop
    have hI : ContDiff ℝ 1 (fun p : ℝ × ℝ => ∫ u in (0:ℝ)..1, Q (A (p,u))) := by
      rw [← contDiffOn_univ]
      exact Geometry.Dirichlet.contDiffOn_unitIntegral (n := 1) isOpen_univ isOpen_univ
        (subset_univ _) (hQ.comp hA).contDiffOn
    have hsub : P = fun p => (R - p.1) * ∫ u in (0:ℝ)..1, Q (A (p,u)) := by
      funext p
      simpa only [P, A, mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul] using
        (intervalIntegral.smul_integral_comp_add_mul (a := (0:ℝ)) (b := 1)
          (fun t : ℝ => Q (t,p.2)) (R - p.1) p.1).symm
    rw [hsub]
    exact (contDiff_const.sub contDiff_fst).mul hI
  · intro p
    have hc : Continuous (fun t : ℝ => Q (t,p.2)) :=
      hQ.continuous.comp (continuous_id.prodMk continuous_const)
    exact intervalIntegral.deriv_integral_left (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  · change (∫ x in (0:ℝ)..R, ∫ t in (0:ℝ)..R, Q (t,x)) =
      ∫ t in (0:ℝ)..R, ∫ x in (0:ℝ)..R, Q (t,x)
    symm
    apply intervalIntegral_intervalIntegral_swap (F := fun t x => Q (t,x))
    simp only [uIoc_of_le hR.le]
    exact (hQ.continuous.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/-- The future primitive of the squared source is jointly (C^1), decreases
with its lower endpoint, and gives the time-first cost by Fubini's theorem. -/
theorem stationWaveFuture {R : ℝ} (hR : 0 < R) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    let P := fun p : ℝ × ℝ => ∫ s in p.1..R, (f (s,p.2))^2
    ContDiff ℝ 1 P ∧ (∀ p, p.1 ≤ R → 0 ≤ P p) ∧
      (∀ p, angularSliceDeriv P p = -(f p)^2) ∧
      (∫ x in (0:ℝ)..R, P (0,x)) = ∫ s in (0:ℝ)..R, ∫ x in (0:ℝ)..R, (f (s,x))^2 := by
  intro P
  obtain ⟨hP,hPt,hI⟩ := advanced_signedFuture hR (show ContDiff ℝ 1 (fun p => (f p)^2) from hf.pow 2)
  exact ⟨hP,fun p hp => intervalIntegral.integral_nonneg_of_forall hp fun _ => sq_nonneg _,hPt,hI⟩

end QG.Scalar.Measurements.Stations
