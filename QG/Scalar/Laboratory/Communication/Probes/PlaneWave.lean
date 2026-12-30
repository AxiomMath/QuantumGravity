import QG.Scalar.Laboratory.Communication.Probes.ProbePlane
import QG.Scalar.Laboratory.Communication.Probes.FlatPolynomial
import QG.Scalar.Laboratory.Communication.Probes.QuarterAxis

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory.ProbeTerm

open ScalarModel Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

theorem planes_congr (L : Spins 3 → MomentumPair → ℂ) {F F' G G' : Amp}
    (hF : F =ᵐ[volume] F') (hG : G =ᵐ[volume] G') : planes L F G = planes L F' G' := by
  unfold planes
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hF,
    Measure.quasiMeasurePreserving_snd.ae hG] with p hp hq
  rw [hp, hq]

theorem Represents.mean {P : WickForm} {L : Spins 3 → MomentumPair → ℂ}
    (h : Represents P L) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    wickMean P f g = planes L (polarShift f g) (polarShift f g) := by
  rw [wickMean, h.amount]
  exact planes_congr L (polarShift_eq hf hg) (polarShift_eq hf hg)

theorem mixed_zero (P : WickForm) (c : Constants) (u : Test) (f g : Amp) :
    mixedContraction P (amplitude c.hbar (labSplitAxes c 1 u 0)) f g = 0 := by
  simp [mixedContraction, single, quarterAxis_time c u]

theorem Represents.mixed {P : WickForm} {L : Spins 3 → MomentumPair → ℂ}
    (h : Represents P L) (c : Constants) (u : Test) (j : Axis)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    let d := amplitude c.hbar (labSplitAxes c 1 u j.succ)
    mixedContraction P d f g = (2 * Complex.I) * planes L (polarShift f g) d := by
  intro d
  rw [mixedContraction, h.cross,
    planes_congr L (polarShift_eq hf hg) (quarterAxis_spatial c u j)]
  unfold planes
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end QG.Scalar.Measurements.Laboratory.ProbeTerm
