import QG.Scalar.Fields.Flight.Corrections.FlightFrameTangentExp
import QG.Scalar.Fields.Flight.Screen.FlightFrameInverse
import QG.Scalar.Fields.Flight.Corrections.FlightFramePartSlope

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp

open Boson Boson.TensorTests

local notation "Slots" => Component → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Mate" => FourierLp →L[ℝ] FourierLp
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)


attribute [local instance] flightFrameTopology

local instance frameTangentTopology :
    IsTopologicalRing ((amplitudeSpace × amplitudeSpace) →L[ℝ] (amplitudeSpace × amplitudeSpace)) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing _
    ContinuousLinearMap.toSeminormedRing.toNonUnitalSeminormedRing

theorem flight_frame_tangent_inverse {t : ℝ} {Y : ℝ → FrameOp}
    (hY : DifferentiableAt ℝ Y t) (a : List (ℝ → Factor))
    (ha : ∀ q ∈ a, DifferentiableAt ℝ (fun s => (q s).1) t ∧ DifferentiableAt ℝ (fun s => (q s).2) t)
    (u v : amplitudeSpace) :
    let P := fun s => flightFrameInverse (Y s) (a.map fun q => q s)
    let d := fun q : ℝ → Factor => (deriv (fun s => (q s).1) t,deriv (fun s => (q s).2) t)
    let T := fun q : ℝ → Factor => flightFrameTangentOp (-flightFramePart (q t)) (-flightFramePart (d q))
    DifferentiableAt ℝ P t ∧
    (P t u,deriv P t u + P t v) =
      NormedSpace.exp (flightFrameTangentOp (-Y t) (-deriv Y t))
        (a.foldl (fun z q => NormedSpace.exp (T q) z) (u,v)) := by
  have hExp {Z : ℝ → FrameOp} (hZ : DifferentiableAt ℝ Z t) :
      DifferentiableAt ℝ (fun s => NormedSpace.exp (Z s)) t :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) (Z t)).differentiableAt.comp t hZ
  have hPart (q : ℝ → Factor) (h₁ : DifferentiableAt ℝ (fun s => (q s).1) t)
      (h₂ : DifferentiableAt ℝ (fun s => (q s).2) t) :
      HasDerivAt (fun s => flightFramePart (q s))
        (flightFramePart (deriv (fun s => (q s).1) t, deriv (fun s => (q s).2) t)) t := by
    let J : FrameOp := ContinuousLinearMap.lsmul ℝ ℂ (E := amplitudeSpace) Complex.I
    let S (s : ℝ) : FrameOp := (q s).1 + (q s).2
    let D : FrameOp := deriv (fun s => (q s).1) t + deriv (fun s => (q s).2) t
    have hD₁ := DifferentiableAt.hasDerivAt (𝕜 := ℝ) (F := FrameOp)
      (f := fun s => (q s).1) (x := t) h₁
    have hD₂ := DifferentiableAt.hasDerivAt (𝕜 := ℝ) (F := FrameOp)
      (f := fun s => (q s).2) (x := t) h₂
    have hS : HasDerivAt S D t := hD₁.fun_add hD₂
    have hJ : HasDerivAt (fun _ : ℝ => J) 0 t := hasDerivAt_const t J
    have hRight : HasDerivAt (fun s => (S s).comp J) (D.comp J) t := by
      simpa only [ContinuousLinearMap.comp_zero, add_zero] using hS.clm_comp hJ
    have hBoth : HasDerivAt (fun s => J.comp ((S s).comp J)) (J.comp (D.comp J)) t := by
      simpa only [ContinuousLinearMap.zero_comp, zero_add] using hJ.clm_comp hRight
    have hSum := HasDerivAt.fun_add (𝕜 := ℝ) (F := FrameOp)
      (f := S) (g := fun s => J.comp ((S s).comp J))
      (f' := D) (g' := J.comp (D.comp J)) (x := t) hS hBoth
    exact hSum.fun_const_smul (1/4 : ℝ)
  induction a generalizing u v with
  | nil =>
    dsimp only [List.map_nil, List.foldl_nil, flightFrameInverse]
    have hY' := DifferentiableAt.hasDerivAt (𝕜 := ℝ) (F := FrameOp) (f := Y) (x := t) hY
    have hNeg := hY'.fun_neg
    exact ⟨hExp hNeg.differentiableAt, (flight_frame_tangent_exp hNeg u v).symm⟩
  | cons q r ih =>
    intro P d T
    let R (s : ℝ) := flightFrameInverse (Y s) (r.map fun f => f s)
    let Z (s : ℝ) := NormedSpace.exp (-flightFramePart (q s))
    obtain ⟨hq₁, hq₂⟩ := ha q (List.mem_cons_self)
    have hr := fun f hf => ha f (List.mem_cons_of_mem q hf)
    have hq : HasDerivAt (fun s => -flightFramePart (q s)) (-flightFramePart (d q)) t :=
      HasDerivAt.fun_neg (𝕜 := ℝ) (F := FrameOp)
        (f := fun s => flightFramePart (q s)) (f' := flightFramePart (d q)) (x := t)
        (hPart q hq₁ hq₂)
    have hPartDiff := HasDerivAt.differentiableAt (𝕜 := ℝ) (F := FrameOp)
      (f := fun s => -flightFramePart (q s)) (f' := -flightFramePart (d q)) (x := t) hq
    have hZ : DifferentiableAt ℝ Z t := hExp hPartDiff
    have hR : DifferentiableAt ℝ R t := (ih hr u v).1
    have hDR := DifferentiableAt.hasDerivAt (𝕜 := ℝ) (F := FrameOp) (f := R) (x := t) hR
    have hDZ := DifferentiableAt.hasDerivAt (𝕜 := ℝ) (F := FrameOp) (f := Z) (x := t) hZ
    have hDeriv : HasDerivAt P ((deriv R t).comp (Z t) + (R t).comp (deriv Z t)) t :=
      hDR.clm_comp hDZ
    have hDiff := HasDerivAt.differentiableAt (𝕜 := ℝ) (F := FrameOp) (f := P)
      (f' := (deriv R t).comp (Z t) + (R t).comp (deriv Z t)) (x := t) hDeriv
    have hDP := HasDerivAt.deriv (𝕜 := ℝ) (F := FrameOp) (f := P)
      (f' := (deriv R t).comp (Z t) + (R t).comp (deriv Z t)) (x := t) hDeriv
    refine ⟨hDiff, ?_⟩
    have hHead : NormedSpace.exp (T q) (u, v) = (Z t u, deriv Z t u + Z t v) :=
      flight_frame_tangent_exp hq u v
    rw [List.foldl_cons, hHead]
    calc
      _ = (R t (Z t u), deriv R t (Z t u) + R t (deriv Z t u + Z t v)) := by
        have he : P t = (R t).comp (Z t) := rfl
        rw [hDP, he]
        simp only [ContinuousLinearMap.comp_apply, add_apply, map_add, add_assoc]
      _ = _ := (ih hr (Z t u) (deriv Z t u + Z t v)).2

end QG.Scalar.Fields
