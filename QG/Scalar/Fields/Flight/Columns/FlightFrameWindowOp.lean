import QG.Scalar.Fields.Flight.Columns.FlightFrameLeftAction
import QG.Scalar.Fields.Flight.Columns.FlightFrameLeftForm
import QG.Scalar.Fields.Flight.Corrections.FlightFrameSeparable
import QG.Scalar.Fields.Flight.Columns.FlightFrameMomentumWindow

/-! Window the momentum variable before quantization. The resulting
operator on the whole angular Fourier space depends only on the
symbol on the punctured space, including for the inverse matrix. -/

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

def flightFrameWindowOp (F : Symbol) (l : ℝ) : Op := by
  classical
  let H := fun x k => flightFrameWindow ((l^2)⁻¹ • k) * F x ((l^2)⁻¹ • k)
  exact if h : ∃ A, FlightFrameLeftAction H A then h.choose else 0

theorem FlightFrameLeftAction.window {H : Symbol} {l : ℝ} {A : Op}
    (h : FlightFrameLeftAction (fun x k =>
      flightFrameWindow ((l^2)⁻¹ • k) * H x ((l^2)⁻¹ • k)) A) :
    flightFrameWindowOp H l = A := by
  have he : ∃ B, FlightFrameLeftAction (fun x k =>
      flightFrameWindow ((l^2)⁻¹ • k) * H x ((l^2)⁻¹ • k)) B := ⟨A,h⟩
  rw [flightFrameWindowOp,dite_eq_left he]
  exact he.choose_spec.unique h

theorem flight_frame_window_smooth (ha : ContDiffOn ℝ ∞ a {0}ᶜ) :
    ContDiff ℝ ∞ (flightFrameWindow*a) ∧ HasCompactSupport (flightFrameWindow*a) := by
  obtain ⟨hw,hc,h0,_⟩ := flight_frame_window
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,hc.mul_right⟩
  intro k
  by_cases hk : k = 0
  · subst k
    refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h0] with k h
    exact (congrArg (· * a k) h).trans (zero_mul _)
  exact hw.contDiffAt.mul (ha.contDiffAt (isOpen_compl_singleton.mem_nhds hk))

theorem flight_frame_window_entry {ι : Type} [Fintype ι]
    {p : ι → E → Function3} {c : ι → ℝ} {A : ι → Space3 → ℂ}
    (hI : IsOpen I) (hp : ∀ i, FlightFrameAtInfinity I (p i) (c i))
    (ha : ∀ i, ContDiffOn ℝ ∞ (A i) {0}ᶜ) {t : E} (ht : t ∈ I)
    {H : Symbol} (hF : ∀ x k, k ≠ 0 → H x k = ∑ i, (p i t x : ℂ) * A i k) (l : ℝ) :
    FlightFrameLeftAction (fun x k => flightFrameWindow ((l^2)⁻¹ • k) * H x ((l^2)⁻¹ • k))
      (∑ i, flightFramePositionOp (fun x => (p i t x : ℂ)) ∘L
        flightFrameMomentumOp (fun k => (flightFrameWindow*A i) ((l^2)⁻¹ • k))) := by
  let s := (l^2)⁻¹
  let V (i : ι) := fun x k => (p i t x : ℂ) * (flightFrameWindow*A i) (s • k)
  have he : (fun x k => flightFrameWindow (s • k) * H x (s • k)) = ∑ i, V i := by
    funext x k
    by_cases h : s • k = 0
    · have h0 : flightFrameWindow 0 = 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp flight_frame_window.2.2.1).self_of_nhds
      simp only [V,Finset.sum_apply,h,Pi.mul_apply,h0,zero_mul,mul_zero,Finset.sum_const_zero]
    simp only [hF _ _ h,Finset.mul_sum,Finset.sum_apply,V,Pi.mul_apply]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [he]
  apply FlightFrameLeftAction.sum
  intro i _
  obtain ⟨_,_,h₁⟩ := (hp i).multiplier hI isCompact_singleton (singleton_subset_iff.mpr ht)
  obtain ⟨_,hf,hf',_⟩ := h₁ t (mem_singleton _)
  obtain ⟨hs,hc⟩ := flight_frame_window_smooth (ha i)
  obtain ⟨_,_,h₂⟩ := flight_frame_scaled_multiplier hs hc
  exact FlightFrameLeftAction.single hf hf' (h₂ s).1 (h₂ s).2.1

theorem FlightFrameSeparable.action (h : FlightFrameSeparable I F a)
    (hI : IsOpen I) {t : E} (ht : t ∈ I) (l : ℝ) :
    FlightFrameLeftAction (fun x k => flightFrameWindow ((l^2)⁻¹ • k) * F t x ((l^2)⁻¹ • k))
      (flightFrameWindowOp (F t) l) := by
  obtain ⟨ι,hι,p,c,A,hp,ha,hF,_⟩ := h
  have hE := flight_frame_window_entry hI hp ha ht (H := F t) (hF t ht) l
  rw [hE.window]
  exact hE

theorem FlightFrameSeparable.leftForm (h : FlightFrameSeparable I F a)
    (hI : IsOpen I) (hKI : K ⊆ I) :
    FlightFrameLeftForm I K (fun t => flightFrameWindowOp (F t)) := by
  obtain ⟨ι,hι,p,c,A,hp,ha,hF,_⟩ := h
  have hW (i) := flight_frame_window_smooth (ha i)
  refine ⟨ι,hι,p,c,fun i => flightFrameWindow*A i,fun _ _ => 1,hp,
    fun i => (hW i).1,fun i => (hW i).2,fun _ _ _ => norm_one.le,?_⟩
  intro t ht l _
  simp only [one_smul]
  exact (flight_frame_window_entry hI hp ha (hKI ht) (H := F t) (hF t (hKI ht)) l).window

end QG.Scalar.Fields
