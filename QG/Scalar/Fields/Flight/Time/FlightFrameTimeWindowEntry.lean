import QG.Scalar.Fields.Flight.Columns.FlightFrameWindowOp
import QG.Scalar.Fields.Flight.Columns.FlightFrameApproximationProduct
import QG.Scalar.Fields.Flight.Columns.FlightFrameMultiplierGerm

/-! On the moment tests, the fixed momentum window changes the left entry by a rapidly decaying error. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096

local notation "Op" => FourierLp →L[ℂ] FourierLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}

theorem flight_frame_time_window_entry
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    {p : E → Function3} {c : ℝ} (hp : FlightFrameAtInfinity I p c)
    {a : Space3 → ℂ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    let F := fun t x k => (p t x:ℂ) * a k
    FlightFrameSeparable I F (fun k => (c:ℂ) * a k) ∧
    ∀ n : ℕ, FlightFrameApproximation K n
      (fun t l => flightFramePositionOp (fun x => (p t x : ℂ)) ∘L
        flightFrameMomentumOp (fun k => a ((l^2)⁻¹ • k)))
      (fun t l => flightFrameWindowOp (F t) l) := by
  intro F
  refine ⟨⟨Unit, inferInstance, fun _ => p, fun _ => c, fun _ => a,
    fun _ => hp, fun _ => ha.contDiffOn, ?_, ?_⟩, ?_⟩
  · simp only [F, Fintype.sum_unique, implies_true]
  · simp only [Fintype.sum_unique, implies_true]
  intro n
  obtain ⟨hSmooth, hCompact⟩ := flight_frame_window_smooth ha.contDiffOn
  have hGerm (k : Space3) (hk : ‖k‖ ∈ Ioo (1/4:ℝ) 4) : a k = (flightFrameWindow * a) k := by
    rw [Pi.mul_apply, flight_frame_window.2.2.2.2.1 k ⟨hk.1.le, hk.2.le⟩, one_mul]
  have hMomentum := flight_frame_multiplier_germ K ha hc hSmooth hCompact hGerm n
  obtain ⟨C, hC, hBound⟩ := hp.multiplier hI hK hKI
  let P (t : E) (_ : ℝ) : Op := flightFramePositionOp (fun x => (p t x : ℂ))
  have hPost := hMomentum.post (D := P) hC (fun t ht _ _ => (hBound t ht).2.2.2)
  refine hPost.trans (.of_eq fun t ht l _ => ?_)
  have hEntry := flight_frame_window_entry (ι := Unit) (p := fun _ => p)
    (c := fun _ => c) (A := fun _ => a) hI (fun _ => hp) (fun _ => ha.contDiffOn)
    (hKI ht) (H := F t) (fun x k _ => by simp only [F, Fintype.sum_unique]) l
  simpa only [P, Fintype.sum_unique] using hEntry.window.symm

end QG.Scalar.Fields
