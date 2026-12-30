import QG.Scalar.Fields.Flight.Columns.FlightFrameWindowOp
import QG.Scalar.Fields.Flight.Columns.FlightFramePositionDeriv
import QG.Scalar.Fields.Flight.Corrections.FlightFrameSeparableJet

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
open scoped InnerProductSpace

local notation "Symbol" => Space3 → Space3 → ℂ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I K : Set E} {F G : E → Symbol} {a b : Space3 → ℂ}

open scoped Topology

open private fderiv_real_mul_sum from QG.Scalar.Fields.Flight.Corrections.FlightFrameSeparableJet in
theorem FlightFrameSeparable.window_deriv (h : FlightFrameSeparable I F a)
    (hI : IsOpen I) {t : E} (ht : t ∈ I) (v : E) (l : ℝ) :
    let A := fun s => flightFrameWindowOp (F s) l
    ContDiffAt ℝ ∞ A t ∧
    fderiv ℝ A t v =
      flightFrameWindowOp (fun x k => fderiv ℝ (fun z => F z x k) t v) l := by
  intro A
  obtain ⟨ι, hι, p, c, a, hp, ha, he, _⟩ := h
  let P (i : ι) (s : E) : Op := flightFramePositionOp (fun x => (p i s x : ℂ))
  let M (i : ι) : Op :=
    flightFrameMomentumOp (fun k => (flightFrameWindow * a i) ((l^2)⁻¹ • k))
  let L (i : ι) : Op →L[ℝ] Op :=
    ((ContinuousLinearMap.compL ℂ FourierLp FourierLp FourierLp).flip (M i)).restrictScalars ℝ
  let R (s : E) : Op := ∑ i, L i (P i s)
  have hNear : A =ᶠ[𝓝 t] R :=
    mem_of_superset (hI.mem_nhds ht) fun s hs =>
      FlightFrameLeftAction.window (H := F s) (l := l)
        (flight_frame_window_entry hI hp ha hs (H := F s) (he s hs) l)
  have hPos (i : ι) : ContDiffAt ℝ ∞ (P i) t ∧
      fderiv ℝ (P i) t v =
        flightFramePositionOp (fun x => (fderiv ℝ (fun z => p i z x) t v : ℂ)) :=
    (hp i).position_deriv hI ht v
  have hSmooth : ContDiffAt ℝ ∞ R t :=
    ContDiffAt.sum (s := Finset.univ) fun i _ =>
      (L i).contDiff.contDiffAt.comp t (hPos i).1
  have hDeriv : HasFDerivAt R (∑ i, (L i).comp (fderiv ℝ (P i) t)) t :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (L i).hasFDerivAt.comp t ((hPos i).1.differentiableAt (by simp)).hasFDerivAt
  refine ⟨hSmooth.congr_of_eventuallyEq hNear, ?_⟩
  let d (i : ι) (s : E) (x : Space3) := fderiv ℝ (fun z => p i z x) s v
  have hCoeff (i : ι) : FlightFrameAtInfinity I (d i) 0 :=
    FlightFrameAtInfinity.vanishing ((hp i).parameter hI v)
  have hSymbol (x k : Space3) (hk : k ≠ 0) :
      fderiv ℝ (fun z => F z x k) t v = ∑ i, (d i t x : ℂ) * a i k := by
    have hNearSymbol : (fun z => F z x k) =ᶠ[𝓝 t]
        (fun z => ∑ i, (p i z x : ℂ) * a i k) :=
      mem_of_superset (hI.mem_nhds ht) fun s hs => he s hs x k hk
    have hP (i : ι) : ContDiffOn ℝ ∞ (fun s => p i s x) I :=
      (hp i).smooth.comp (contDiffOn_id.prodMk contDiffOn_const)
        (fun s hs => ⟨hs, mem_univ x⟩)
    rw [hNearSymbol.fderiv_eq]
    exact fderiv_real_mul_sum (fun i => a i k)
      (fun i => ((hP i).contDiffAt (hI.mem_nhds ht)).differentiableAt (by simp)) v
  let D : Symbol := fun x k => fderiv ℝ (fun z => F z x k) t v
  have hWindow : flightFrameWindowOp D l =
      ∑ i, L i (flightFramePositionOp (fun x => (d i t x : ℂ))) :=
    FlightFrameLeftAction.window (H := D) (l := l)
      (flight_frame_window_entry hI hCoeff ha ht (H := D) hSymbol l)
  calc
    fderiv ℝ A t v = (∑ i, (L i).comp (fderiv ℝ (P i) t)) v :=
      DFunLike.congr_fun (hDeriv.congr_of_eventuallyEq hNear).fderiv v
    _ = ∑ i, L i (flightFramePositionOp (fun x => (d i t x : ℂ))) := by
      rw [sum_apply]
      exact Finset.sum_congr rfl fun i _ => congrArg (L i) (hPos i).2
    _ = flightFrameWindowOp D l := hWindow.symm

end QG.Scalar.Fields
