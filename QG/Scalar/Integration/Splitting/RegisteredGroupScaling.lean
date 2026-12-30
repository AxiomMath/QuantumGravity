import QG.Scalar.Integration.Splitting.RegisteredGroups
import QG.Scalar.Integration.Calibration.CalibrationOccupationScaling
import QG.Scalar.Scattering.UpperClock.Operators.FieldTrialStage
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFockDilation

/-! Transport the occupied raising row and its whole adjoint from
shell units to physical units. Dilation preserves the group number
and changes time on the two ends by the same positive scalar. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Scattering
open QG.Scalar.Binding.PressureFillingDilation (momentumDilation)
open private momentumDilation_eq_scaling_inv from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDilation
open private fieldFamilies_momentumDilation from QG.Scalar.Scattering.UpperClock.Operators.FieldTrialStage

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

variable {c : Constants} {x : Realized c}

private theorem groupFamilies_dilate {s : ℝ} (hs : 0 < s)
    {u : ℝ → x.H.E} (hu : u ∈ groupFamilies x) :
    (fun t => momentumDilation x s (u (s*t))) ∈ groupFamilies x := by
  obtain ⟨f, hf, v, rfl⟩ := groupFamilies_mem.mp hu
  refine groupFamilies_mem.mpr ⟨_, fieldFamilies_momentumDilation hs hf,
    momentumDilation x s v, ?_⟩
  funext t
  simp only [map_add]
  congr 1
  change (x.F.scaling s).symm (x.F.free (s*t) v) =
    x.F.free t ((x.F.scaling s).symm v)
  apply (x.F.scaling s).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← trialFockScaling_free x hs,
    LinearIsometryEquiv.apply_symm_apply]

private theorem groupClose_dilate (out : Bool) {s : ℝ} (hs : 0 < s)
    {u : ℝ → x.H.E} (hu : u ∈ fieldClose out (groupFamilies x)) :
    (fun t => momentumDilation x s (u (s*t))) ∈ fieldClose out (groupFamilies x) := by
  have hTime : Tendsto (fun t : ℝ => s * t) (times out) (times out) := by
    cases out
    · exact tendsto_id.const_mul_atBot hs
    · exact tendsto_id.const_mul_atTop hs
  intro ε hε
  obtain ⟨v, hv, he⟩ := hu ε hε
  refine ⟨_, groupFamilies_dilate hs hv, ?_⟩
  filter_upwards [hTime.eventually he] with t ht
  simpa only [← map_sub, LinearIsometryEquiv.norm_map] using ht

/-- Conjugate by the same physical scaling on each side of a sharp
count window. This also applies with T the whole adjoint. -/
theorem groupScaling {out : Bool} {s : ℝ} (hs : 0 < s) {I : Set ℝ} (hI : MeasurableSet I)
    (T : Op x.H)
    (h : FieldAction out (groupFamilies x) (groupFamilies x)
      (x.F.number.P I * T * x.F.number.P I)) :
    let U := unitaryOp (x.F.scaling s)
    FieldAction out (groupFamilies x) (groupFamilies x)
      (x.F.number.P I * (U.adjoint * T * U) * x.F.number.P I) := by
  intro U
  let P := x.F.number.P I
  have hU : U.adjoint = unitaryOp (x.F.scaling s).symm := (x.F.scaling s).adjoint_eq_symm
  have hComm : P * U = U * P :=
    ContinuousLinearMap.ext fun v => fock_number_scaling x.F hs hI v
  have hAdj : P * U.adjoint = U.adjoint * P := by
    have hP : P.adjoint = P := x.F.number.symm _ hI
    simpa only [← ContinuousLinearMap.star_eq_adjoint, star_mul,
      show star P = P from hP] using congrArg star hComm.symm
  have he : P * (U.adjoint * T * U) * P = U.adjoint * (P * T * P) * U := by
    rw [← mul_assoc, ← mul_assoc, hAdj]
    simp only [mul_assoc, hComm]
  rw [he, hU]
  intro u hu
  have hin := groupFamilies_dilate (inv_pos.mpr hs) hu
  have hclose := groupClose_dilate out hs (h _ hin)
  have hOut (v : x.H.E) : momentumDilation x s⁻¹ v = x.F.scaling s v := by
    simpa only [inv_inv] using momentumDilation_eq_scaling_inv x (inv_pos.mpr hs) v
  have ht (t : ℝ) : s⁻¹ * (s*t) = t := by rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  simp only [hOut, ht] at hclose
  exact hclose

end QG.Scalar.Integration.RegisteredSplitting
