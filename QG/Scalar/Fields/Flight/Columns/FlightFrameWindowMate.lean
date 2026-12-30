import QG.Scalar.Fields.Flight.Columns.FlightFrameWindowOp
import QG.Scalar.Fields.Flight.Columns.FlightFrameColumn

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

private theorem frame_window_mate_smooth {A : Space3 → ℂ}
    (hA : ContDiffOn ℝ ∞ A {0}ᶜ) : ContDiffOn ℝ ∞ (fun k => conj (A (-k))) {0}ᶜ := by
  refine Complex.conjCLE.contDiff.comp_contDiffOn (hA.comp contDiff_id.neg.contDiffOn ?_)
  intro k hk
  exact neg_ne_zero.mpr hk

theorem FlightFrameSeparable.mate (h : FlightFrameSeparable I F a) :
    FlightFrameSeparable I (fun t x k => conj (F t x (-k))) (fun k => conj (a (-k))) := by
  classical
  obtain ⟨ι, hι, p, c, A, hp, hA, hF, ha⟩ := h
  refine ⟨ι, hι, p, c, fun i k => conj (A i (-k)), hp,
    fun i => frame_window_mate_smooth (hA i), ?_, ?_⟩
  · intro t ht x k hk
    dsimp only
    rw [hF t ht x (-k) (neg_ne_zero.mpr hk)]
    simp only [map_sum, map_mul, Complex.conj_ofReal]
  · intro k hk
    dsimp only
    rw [ha (-k) (neg_ne_zero.mpr hk)]
    simp only [map_sum, map_mul, Complex.conj_ofReal]

theorem FlightFrameSeparable.window_mate (h : FlightFrameSeparable I F a)
    (hI : IsOpen I) {t : E} (ht : t ∈ I) (l : ℝ)
    {J : FourierLp →L[ℝ] FourierLp} (hJ : FlightFrameReflection J) (u : FourierLp) :
    J (flightFrameWindowOp (F t) l u) =
      flightFrameWindowOp (fun x k => conj (F t x (-k))) l (J u) := by
  classical
  obtain ⟨ι, hι, p, c, A, hp, hA, hF, _⟩ := h
  let B (i : ι) (k : Space3) := conj (A i (-k))
  have hB (i : ι) : ContDiffOn ℝ ∞ (B i) {0}ᶜ := frame_window_mate_smooth (hA i)
  have hMate (x k : Space3) (hk : k ≠ 0) :
      conj (F t x (-k)) = ∑ i, (p i t x : ℂ) * B i k := by
    rw [hF t ht x (-k) (neg_ne_zero.mpr hk)]
    simp only [B, map_sum, map_mul, Complex.conj_ofReal]
  have hReal (k : Space3) : conj (flightFrameWindow k) = flightFrameWindow k := by
    rw [flightFrameWindow, Complex.conj_ofReal]
  have hEven := flight_frame_window.2.2.2.1
  let P (i : ι) : Op := flightFramePositionOp (fun x => (p i t x : ℂ))
  let m (i : ι) (k : Space3) := (flightFrameWindow * A i) ((l^2)⁻¹ • k)
  let n (i : ι) (k : Space3) := (flightFrameWindow * B i) ((l^2)⁻¹ • k)
  let C (i : ι) : Op := (P i).comp (flightFrameMomentumOp (m i))
  let D (i : ι) : Op := (P i).comp (flightFrameMomentumOp (n i))
  have hOp : flightFrameWindowOp (F t) l = ∑ i, C i :=
    (flight_frame_window_entry hI hp hA ht (H := F t) (hF t ht) l).window
  let G : Symbol := fun x k => conj (F t x (-k))
  have hMateAction := flight_frame_window_entry (I := I) (p := p) (c := c) (A := B)
    hI hp hB (t := t) ht (H := G) hMate l
  have hMateOp := FlightFrameLeftAction.window (H := G) (l := l) hMateAction
  change flightFrameWindowOp G l = ∑ i, D i at hMateOp
  have hEntry (i : ι) : J (C i u) = D i (J u) := by
    obtain ⟨_, _, hPosition⟩ := (hp i).multiplier hI isCompact_singleton (singleton_subset_iff.mpr ht)
    obtain ⟨_, hMeas, hBound, _⟩ := hPosition t (mem_singleton t)
    obtain ⟨hSmooth, hSupport⟩ := flight_frame_window_smooth (hA i)
    obtain ⟨_, _, hMomentum⟩ := flight_frame_scaled_multiplier hSmooth hSupport
    obtain ⟨hMomMeas, hMomBound, _, _⟩ := hMomentum (l^2)⁻¹
    have hSymbol : (fun k : Space3 => conj (m i (-k))) = n i := by
      funext k
      simp only [m, n, smul_neg, Pi.mul_apply, map_mul, hReal, hEven, B]
    have hReflected : J (flightFrameMomentumOp (m i) u) = flightFrameMomentumOp (n i) (J u) := by
      have hMomentumMate := flight_frame_momentum_mate (f := m i) hMomMeas hMomBound hJ.1 u
      rw [hSymbol] at hMomentumMate
      exact hMomentumMate
    change J (P i (flightFrameMomentumOp (m i) u)) = P i (flightFrameMomentumOp (n i) (J u))
    calc
      _ = P i (J (flightFrameMomentumOp (m i) u)) := by
        simpa only [P, Complex.conj_ofReal] using
          flight_frame_position_mate (f := fun x => (p i t x : ℂ)) hMeas hBound hJ.2.1
            (flightFrameMomentumOp (m i) u)
      _ = _ := congrArg (P i) hReflected
  calc
    _ = J ((∑ i, C i) u) := congrArg (fun M : Op => J (M u)) hOp
    _ = ∑ i, J (C i u) := by rw [sum_apply, map_sum]
    _ = ∑ i, D i (J u) := Finset.sum_congr rfl fun i _ => hEntry i
    _ = _ := by rw [hMateOp, sum_apply]

end QG.Scalar.Fields
