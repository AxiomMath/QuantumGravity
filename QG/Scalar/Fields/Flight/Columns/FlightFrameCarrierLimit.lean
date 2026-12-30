import QG.Scalar.Fields.Flight.Columns.FlightFrameCarrierTest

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

open scoped Topology

theorem flight_frame_carrier_limit (T : Space3 → FourierLp →ₗᵢ[ℂ] FourierLp)
    (hT : ∀ q u, ⇑(T q u) =ᵐ[volume] fun k => u (k-q))
    (hP : ∀ {f : Space3 → ℂ}, Measurable f → ∀ {M : ℝ}, (∀ x, ‖f x‖ ≤ M) →
      ∀ q u, T q (flightFramePositionOp f u) = flightFramePositionOp f (T q u))
    {ι : Type} [Fintype ι] {f a : ι → Space3 → ℂ} (hf : ∀ i, Measurable (f i))
    (hB : ∀ i, ∃ M : ℝ, ∀ x, ‖f i x‖ ≤ M)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hc : ∀ i, HasCompactSupport (a i))
    (p : Space3) (u : FourierLp) :
    let A := fun l : ℝ => ∑ i, flightFramePositionOp (f i) ∘L
      flightFrameMomentumOp (fun k => a i ((l^2)⁻¹ • k))
    Tendsto (fun l : ℝ => ‖A l (T (l^2 • p) u) -
      T (l^2 • p) (∑ i, a i p • flightFramePositionOp (f i) u)‖) atTop (𝓝 0) := by
  intro A
  let V (l : ℝ) := T (l^2 • p) u
  let P (i : ι) := flightFramePositionOp (f i)
  let E (i : ι) (l : ℝ) :=
    flightFrameMomentumOp (fun k => a i ((l^2)⁻¹ • k)) (V l) - a i p • V l
  have hTerm (i : ι) : Tendsto (fun l : ℝ => P i (E i l)) atTop (𝓝 0) := by
    have hE : Tendsto (E i) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (flight_frame_carrier_test T hT (ha i) (hc i) p u)
    simpa only [Function.comp_def, map_zero] using ((P i).continuous.tendsto 0).comp hE
  have hSum : Tendsto (fun l : ℝ => ∑ i, P i (E i l)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hTerm i)
  have hComm (i : ι) (q : Space3) (v : FourierLp) :
      T q (flightFramePositionOp (f i) v) = flightFramePositionOp (f i) (T q v) := by
    obtain ⟨M, hM⟩ := hB i
    exact hP (hf i) hM q v
  apply (tendsto_zero_iff_norm_tendsto_zero.mp hSum).congr
  intro l
  congr 1
  simp only [A, E, P, V, sum_apply, ContinuousLinearMap.comp_apply, map_sub,
    map_sum, map_smul, hComm, Finset.sum_sub_distrib]

end QG.Scalar.Fields
