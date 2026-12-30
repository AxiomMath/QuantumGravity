import QG.Scalar.Fields.Flight.Corrections.FlightFrameRotateCarrier
import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogAction

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Boson.TensorTests QG.Scalar.Geometry
open QG.Scalar.Binding.PressureFillingGateCovariance

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Slots" => Component → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace

theorem flight_frame_rotate_log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set E} {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hI : IsOpen I) {p : E → Function3} (hp : FlightFrameCoefficient I p)
    {t : E} (ht : t ∈ I) (O : Rot) (hRad : ∀ x, p t (O x) = p t x)
    {Q : FrameOp} (hQ : ∀ u, frameRep (Q u).val =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp O (frameRep u.val))
    {A : FrameOp} (hA : FlightFrameLogKernel (p t) A) (u : amplitudeSpace) :
    A (Q u) = Q (A u) := by
  let rot := flightFrameRotateSlots O
  let J (v : Slots) : Slots := fun i => flightFrameJ (v i)
  let P (i : Component) (x : Space3) : ℂ := ((flightFrameScale i * p t x : ℝ) : ℂ)
  let D (v : Slots) : Slots := fun i => flightFramePositionOp (P i) (v i)
  have hScale (i j : Component) (hij : componentRotation O i j ≠ 0) :
      flightFrameScale i = flightFrameScale j := by
    rcases i with ⟨a,b⟩ | a <;> rcases j with ⟨c,d⟩ | c
    all_goals first | rfl | exact (hij rfl).elim
  have hDiagonal (v : Slots) : D (rot v) = rot (D v) := by
    funext i
    obtain ⟨M, _, hMultiplier⟩ :=
      (FlightFrameAtInfinity.vanishing (hp.scale (flightFrameScale i))).multiplier hI
        isCompact_singleton (singleton_subset_iff.mpr ht)
    obtain ⟨_, hMeas, hBound, _⟩ := hMultiplier t (mem_singleton t)
    have hPosition (z : FourierLp) :
        flightFramePositionOp (P i) (flightFrameRotateLp O z) =
          flightFrameRotateLp O (flightFramePositionOp (P i ∘ O) z) :=
      flight_frame_rotate_position O hMeas hBound z
    simp only [D, rot, flightFrameRotateSlots, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : componentRotation O i j = 0
    · simp only [hij, zero_smul]
    have hSymbol : P i ∘ O = P j := by
      funext x
      change ((flightFrameScale i * p t (O x) : ℝ) : ℂ) =
        ((flightFrameScale j * p t x : ℝ) : ℂ)
      rw [hRad, hScale i j hij]
    rw [hPosition, hSymbol]
  have hMate (v : Slots) : J (rot v) = rot (J v) := flight_frame_rotate_mate O v
  have hIn (v : Slots) : V (rot v) = Q (V v) :=
    Subtype.ext (frameRep_ext ((flight_frame_rotate_in hV O v).trans (hQ (V v)).symm))
  have hOut : U (Q u) = rot (U u) := flight_frame_rotate_out hU O (hQ u)
  have hAction (v : amplitudeSpace) : A v = V (D (J (U v))) :=
    flight_frame_log_action hU hV flight_frame_J.1.1 hI hp ht hA v
  rw [hAction (Q u), hAction u, hOut, hMate, hDiagonal, hIn]

end QG.Scalar.Fields
