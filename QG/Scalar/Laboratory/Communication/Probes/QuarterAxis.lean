import QG.Scalar.Laboratory.Communication.Probes.PolarShift
import QG.Scalar.Fields.SplitStress.LabSplitFourier

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory.ProbeTerm

open ScalarModel Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open private transform_conj_neg from QG.Boson.Labels.Fourier
open private labSplitYNumerator from QG.Scalar.Fields.SplitStress.LabSplitFourier

theorem quarterAxis_time (c : Constants) (u : Test) :
    shift (Complex.I • amplitude c.hbar (labSplitAxes c 1 u 0)) = 0 := by
  apply Subtype.ext
  apply frameRep_ext
  refine (quarterShift_eq (amplitude_valid c.quantum _)).trans
    (EventuallyEq.trans (ae_of_all _ fun k => ?_) realFrame_rep_zero.symm)
  funext i
  cases i with
  | inl ij => simp [labSplitAxes_amplitude, labSplitY]
  | inr a =>
    cases a
    simp [labSplitAxes_amplitude, labSplitY, labSplitYNumerator, legPhase, sc, map_mul,
      norm_neg, transform_conj_neg]

theorem quarterAxis_spatial (c : Constants) (u : Test) (j : Axis) :
    let d := amplitude c.hbar (labSplitAxes c 1 u j.succ)
    frameRep (shift (Complex.I • d)) =ᵐ[volume] (2 * Complex.I) • d := by
  intro d
  refine (quarterShift_eq (amplitude_valid c.quantum _)).trans (ae_of_all _ fun k => ?_)
  funext i
  cases i with
  | inl ij => simp [d, labSplitAxes_amplitude, labSplitY]
  | inr a =>
    cases a
    simp [d, labSplitAxes_amplitude, labSplitY, labSplitYNumerator, legPhase, sc, map_mul,
      PiLp.neg_apply, norm_neg, mul_neg, Finset.sum_neg_distrib, neg_div, transform_conj_neg]
    ring

end QG.Scalar.Measurements.Laboratory.ProbeTerm
