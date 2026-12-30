import QG.Scalar.Fields.Flight.Columns.FlightFrameWindowOp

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

theorem flight_frame_window_congr {H L : Symbol}
    (h : ∀ x k, k ≠ 0 → H x k = L x k) (l : ℝ) :
    flightFrameWindowOp H l = flightFrameWindowOp L l := by
  have he : (fun x k => flightFrameWindow ((l^2)⁻¹ • k) * H x ((l^2)⁻¹ • k)) =
      fun x k => flightFrameWindow ((l^2)⁻¹ • k) * L x ((l^2)⁻¹ • k) := by
    funext x k
    by_cases hk : (l^2)⁻¹ • k = 0
    · have h₀ : flightFrameWindow 0 = 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp flight_frame_window.2.2.1).self_of_nhds
      rw [hk,h₀,zero_mul,zero_mul]
    rw [h x _ hk]
  unfold flightFrameWindowOp
  dsimp only
  rw [he]

theorem flight_frame_window_zero (l : ℝ) :
    flightFrameWindowOp 0 l = 0 := by
  apply FlightFrameLeftAction.window
  simp only [Pi.zero_apply,mul_zero]
  exact FlightFrameLeftAction.zero

theorem FlightFrameSeparable.window_add (h : FlightFrameSeparable I F a)
    (g : FlightFrameSeparable I G b) (hI : IsOpen I) {t : E} (ht : t ∈ I) (l : ℝ) :
    flightFrameWindowOp (fun x k => F t x k + G t x k) l =
      flightFrameWindowOp (F t) l + flightFrameWindowOp (G t) l := by
  apply FlightFrameLeftAction.window
  simp only [mul_add]
  exact (h.action hI ht l).add (g.action hI ht l)

theorem FlightFrameSeparable.window_scale (h : FlightFrameSeparable I F a)
    (hI : IsOpen I) {t : E} (ht : t ∈ I) (z : ℂ) (l : ℝ) :
    flightFrameWindowOp (fun x k => z * F t x k) l = z • flightFrameWindowOp (F t) l := by
  apply FlightFrameLeftAction.window
  simp only [mul_left_comm _ z]
  exact (h.action hI ht l).scale z

theorem flight_frame_window_sum {ι : Type*} (s : Finset ι)
    {H : ι → E → Symbol} {A : ι → Space3 → ℂ}
    (h : ∀ i ∈ s, FlightFrameSeparable I (H i) (A i)) (hI : IsOpen I) {t : E}
    (ht : t ∈ I) (l : ℝ) :
    flightFrameWindowOp (fun x k => ∑ i ∈ s, H i t x k) l =
      ∑ i ∈ s, flightFrameWindowOp (H i t) l := by
  apply FlightFrameLeftAction.window
  have hsum := FlightFrameLeftAction.sum s fun i hi => (h i hi).action hI ht l
  have he : (fun x k => flightFrameWindow ((l^2)⁻¹ • k) * ∑ i ∈ s, H i t x ((l^2)⁻¹ • k)) =
      ∑ i ∈ s, fun x k => flightFrameWindow ((l^2)⁻¹ • k) * H i t x ((l^2)⁻¹ • k) := by
    funext x k
    simp only [Finset.mul_sum,Finset.sum_apply]
  rw [he]
  exact hsum

theorem flight_frame_window_single {p : E → Function3} {c : ℝ}
    (hI : IsOpen I) (hp : FlightFrameAtInfinity I p c)
    (ha : ContDiffOn ℝ ∞ a {0}ᶜ) {t : E} (ht : t ∈ I) (l : ℝ) :
    flightFrameWindowOp (fun x k => (p t x : ℂ) * a k) l =
      flightFramePositionOp (fun x => (p t x : ℂ)) ∘L
        flightFrameMomentumOp (fun k => (flightFrameWindow*a) ((l^2)⁻¹ • k)) := by
  apply FlightFrameLeftAction.window
  obtain ⟨_,_,hP⟩ := hp.multiplier hI isCompact_singleton (singleton_subset_iff.mpr ht)
  obtain ⟨_,hm,hB,_⟩ := hP t (mem_singleton _)
  obtain ⟨hw,hc⟩ := flight_frame_window_smooth ha
  obtain ⟨_,_,hM⟩ := flight_frame_scaled_multiplier hw hc
  obtain ⟨hn,hC,_⟩ := hM (l^2)⁻¹
  simp only [mul_left_comm _ (p t _:ℂ)]
  exact FlightFrameLeftAction.single hm hB hn hC

theorem flight_frame_window_momentum (ha : ContDiffOn ℝ ∞ a {0}ᶜ) (l : ℝ) :
    flightFrameWindowOp (fun _ => a) l =
      flightFrameMomentumOp (fun k => (flightFrameWindow*a) ((l^2)⁻¹ • k)) := by
  apply FlightFrameLeftAction.window
  obtain ⟨hw,hc⟩ := flight_frame_window_smooth ha
  obtain ⟨_,_,hM⟩ := flight_frame_scaled_multiplier hw hc
  obtain ⟨hn,hC,_⟩ := hM (l^2)⁻¹
  have h := FlightFrameLeftAction.single
    (measurable_const : Measurable (fun _ : Space3 => (1:ℂ))) (fun _ => le_rfl) hn hC
  rw [flight_frame_position_const,one_smul,ContinuousLinearMap.id_comp] at h
  simpa only [one_mul,Pi.mul_apply] using h

end QG.Scalar.Fields
