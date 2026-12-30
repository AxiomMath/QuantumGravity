import QG.Scalar.Fields.Flight.Corrections.FlightFrameRowTransport

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => FrameOp × FrameOp
local notation "Pair" => amplitudeSpace × amplitudeSpace
local notation "PairOp" => Pair →L[ℝ] Pair

attribute [local instance] flightFrameTopology frameTangentTopology

open private frame_exp_intertwines from QG.Scalar.Fields.Flight.Corrections.FlightFrameTangentExp

theorem flight_frame_rotate_tangent (P : FrameOp) {A B : FrameOp}
    (hA : ∀ u, A (P u) = P (A u)) (hB : ∀ u, B (P u) = P (B u)) (u : Pair) :
    let T := NormedSpace.exp (flightFrameTangentOp (-A) (-B))
    T (P u.1,P u.2) = (P (T u).1,P (T u).2) := by
  let L : PairOp := (P.comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (P.comp (ContinuousLinearMap.snd ℝ _ _))
  let S : PairOp := flightFrameTangentOp (-A) (-B)
  have hS (w : Pair) : L (S w) = S (L w) := by
    change (P ((-A) w.1), P ((-B) w.1 + (-A) w.2)) =
      ((-A) (P w.1), (-B) (P w.1) + (-A) (P w.2))
    simp only [neg_apply, map_add, map_neg, hA, hB]
  exact (frame_exp_intertwines L S S hS u).symm

theorem flight_frame_rotate_adjust (P : FrameOp) (g : ℝ → Factor) {t : ℝ}
    (h₁ : DifferentiableAt ℝ (fun s => (g s).1) t)
    (h₂ : DifferentiableAt ℝ (fun s => (g s).2) t)
    (h : ∀ᶠ s in 𝓝 t, ∀ u, flightFramePart (g s) (P u) = P (flightFramePart (g s) u))
    (u : Pair) :
    let T := flightFrameAdjustTangent g t
    T (P u.1,P u.2) = (P (T u).1,P (T u).2) := by
  let F (s : ℝ) := flightFramePart (g s)
  let d := (deriv (fun s => (g s).1) t, deriv (fun s => (g s).2) t)
  let J : FrameOp := ContinuousLinearMap.lsmul ℝ ℂ (E := amplitudeSpace) Complex.I
  let S (s : ℝ) : FrameOp := (g s).1 + (g s).2
  let D : FrameOp := d.1 + d.2
  have hD₁ := DifferentiableAt.hasDerivAt (𝕜 := ℝ) (F := FrameOp)
    (f := fun s => (g s).1) (x := t) h₁
  have hD₂ := DifferentiableAt.hasDerivAt (𝕜 := ℝ) (F := FrameOp)
    (f := fun s => (g s).2) (x := t) h₂
  have hS : HasDerivAt S D t := hD₁.fun_add hD₂
  have hJ : HasDerivAt (fun _ : ℝ => J) 0 t := hasDerivAt_const t J
  have hRight : HasDerivAt (fun s => (S s).comp J) (D.comp J) t := by
    simpa only [ContinuousLinearMap.comp_zero, add_zero] using hS.clm_comp hJ
  have hBoth : HasDerivAt (fun s => J.comp ((S s).comp J)) (J.comp (D.comp J)) t := by
    simpa only [ContinuousLinearMap.zero_comp, zero_add] using hJ.clm_comp hRight
  have hSum := HasDerivAt.fun_add (𝕜 := ℝ) (F := FrameOp)
    (f := S) (g := fun s => J.comp ((S s).comp J))
    (f' := D) (g' := J.comp (D.comp J)) (x := t) hS hBoth
  have hF : HasDerivAt F (flightFramePart d) t :=
    hSum.fun_const_smul (1 / 4 : ℝ)
  have hd (w : amplitudeSpace) : flightFramePart d (P w) = P (flightFramePart d w) := by
    have hEval (v : amplitudeSpace) : HasDerivAt (fun s => F s v) (flightFramePart d v) t := by
      simpa only [ContinuousLinearMap.map_zero, add_zero] using hF.clm_apply (hasDerivAt_const t v)
    have hRotate : HasDerivAt (fun s => P (F s w)) (P (flightFramePart d w)) t :=
      P.hasFDerivAt.comp_hasDerivAt t (hEval w)
    exact (hEval (P w)).unique (hRotate.congr_of_eventuallyEq (h.mono fun s hs => hs w))
  exact flight_frame_rotate_tangent P h.self_of_nhds hd u

end QG.Scalar.Fields
