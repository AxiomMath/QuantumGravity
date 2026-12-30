import QG.Scalar.Fields.Flight.Screen.FlightFrameFactor

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

set_option maxHeartbeats 1200000 in
open private frame_average_bound from QG.Scalar.Fields.Flight.Corrections.FlightFrameCorrection in
theorem flight_frame_part_slope {t M : ℝ} (p : ℝ → Factor)
    (hA : DifferentiableAt ℝ (fun s => (p s).1) t)
    (hB : DifferentiableAt ℝ (fun s => (p s).2) t)
    (ha : ‖deriv (fun s => (p s).1) t‖ ≤ M)
    (hb : ‖deriv (fun s => (p s).2) t‖ ≤ M) :
    DifferentiableAt ℝ (fun s => flightFramePart (p s)) t ∧
    ‖deriv (fun s => flightFramePart (p s)) t‖ ≤ M := by
  let A := deriv (fun s => (p s).1) t
  let B := deriv (fun s => (p s).2) t
  let J : FrameOp := ContinuousLinearMap.lsmul ℝ ℂ (E := amplitudeSpace) Complex.I
  let S (s : ℝ) : FrameOp := (p s).1 + (p s).2
  have hDA := DifferentiableAt.hasDerivAt (𝕜 := ℝ) (F := FrameOp)
    (f := fun s => (p s).1) (x := t) hA
  have hDB := DifferentiableAt.hasDerivAt (𝕜 := ℝ) (F := FrameOp)
    (f := fun s => (p s).2) (x := t) hB
  have hS : HasDerivAt S (A + B) t := hDA.fun_add hDB
  have hJ : HasDerivAt (fun _ : ℝ => J) 0 t := hasDerivAt_const t J
  have hRight : HasDerivAt (fun s => (S s).comp J) ((A + B).comp J) t := by
    simpa only [ContinuousLinearMap.comp_zero,add_zero] using hS.clm_comp hJ
  have hBoth : HasDerivAt (fun s => J.comp ((S s).comp J)) (J.comp ((A + B).comp J)) t := by
    simpa only [ContinuousLinearMap.zero_comp,zero_add] using hJ.clm_comp hRight
  have hSum := HasDerivAt.fun_add (𝕜 := ℝ) (F := FrameOp)
    (f := S) (g := fun s => J.comp ((S s).comp J))
    (f' := A + B) (g' := J.comp ((A + B).comp J)) (x := t) hS hBoth
  have hScaled := hSum.fun_const_smul (1/4 : ℝ)
  have hPart : HasDerivAt (fun s => flightFramePart (p s)) (flightFramePart (A,B)) t :=
    hScaled
  have hDiff := HasDerivAt.differentiableAt (𝕜 := ℝ) (F := FrameOp)
    (f := fun s => flightFramePart (p s)) (f' := flightFramePart (A,B)) (x := t) hPart
  have hDeriv := HasDerivAt.deriv (𝕜 := ℝ) (F := FrameOp)
    (f := fun s => flightFramePart (p s)) (f' := flightFramePart (A,B)) (x := t) hPart
  refine ⟨hDiff,?_⟩
  rw [hDeriv]
  apply (flightFramePart (A,B)).opNorm_le_bound ((norm_nonneg A).trans ha)
  intro u
  have hAu (v : amplitudeSpace) : ‖A v‖ ≤ M * ‖v‖ :=
    (A.le_opNorm v).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg v))
  have hBu (v : amplitudeSpace) : ‖B v‖ ≤ M * ‖v‖ :=
    (B.le_opNorm v).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg v))
  have hAI : ‖A (Complex.I • u)‖ ≤ M * ‖u‖ := by
    simpa only [norm_smul,Complex.norm_I,one_mul] using hAu (Complex.I • u)
  have hBI : ‖B (Complex.I • u)‖ ≤ M * ‖u‖ := by
    simpa only [norm_smul,Complex.norm_I,one_mul] using hBu (Complex.I • u)
  exact frame_average_bound (E := amplitudeSpace) (1/4 : ℝ) (by norm_num [Real.norm_eq_abs])
    (hAu u) (hBu u) hAI hBI

end QG.Scalar.Fields
