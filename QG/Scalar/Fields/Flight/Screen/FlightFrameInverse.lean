import QG.Scalar.Fields.Flight.Screen.FlightFrameAxis

/-! The actual inverse on the Hilbert space of physical Fourier amplitudes.
The derivative of this bounded real operator is taken before restoring energy. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations
open private frame_point_smul from QG.Scalar.Fields.Flight.Corrections.FlightFrameCorrection

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

attribute [local instance] flightFrameTopology

/-- The corrections are undone in list order. -/
def flightFrameInverse (A : FrameOp) : List (Factor) → FrameOp
  | [] => NormedSpace.exp (-A)
  | q :: p => (flightFrameInverse A p).comp (NormedSpace.exp (-flightFramePart q))

private theorem frame_inverse_apply (A : FrameOp) (p : List (Factor)) (v : amplitudeSpace) :
    flightFrameInverse A p v =
      NormedSpace.exp (-A) (p.foldl (fun u q => NormedSpace.exp (-flightFramePart q) u) v) := by
  induction p generalizing v with
  | nil => rfl
  | cons q p ih =>
    rw [flightFrameInverse,ContinuousLinearMap.comp_apply,ih,List.foldl_cons]

theorem flight_frame_rep (v : amplitudeSpace) :
    ∃ h : Amplitude (frameRep v.val), amplitudePoint h = v := by
  have h : Amplitude (frameRep v.val) :=
    ⟨fun a => (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) a).comp_memLp v.val,v.2⟩
  exact ⟨h,Subtype.ext (frameRep_ext (frameRep_ampLp h))⟩

theorem FlightFrameAt.inverse {b R : ℝ} {A : FrameOp} {p : List (Factor)} {T : Tangent}
    (h : FlightFrameAt b R A p T) (hR : 0 ≤ R) :
    ‖flightFrameInverse A p‖ ≤ R ∧
    ∀ (a : ℂ) (v : amplitudeSpace),
      ∃ hf : Amplitude (T.inverse (a • frameRep v.val)),
        amplitudePoint hf = flightFrameInverse A p (a • v) := by
  have hApply {f : Amp} (hf : Amplitude f) :
      ∃ hg : Amplitude (T.inverse f),
        amplitudePoint hg = flightFrameInverse A p (amplitudePoint hf) := by
    rw [frame_inverse_apply]
    exact (h.2.2 hf).2
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ hR
    intro v
    obtain ⟨hf,he⟩ := flight_frame_rep v
    obtain ⟨hg,hg'⟩ := hApply hf
    rw [← he,← hg']
    change ‖ampLp (T.inverse (frameRep v.val))‖ ≤ R * ‖ampLp (frameRep v.val)‖
    rw [ampLp_norm hg,ampLp_norm hf]
    exact h.2.1.direct hf
  intro a v
  obtain ⟨hf,he⟩ := flight_frame_rep v
  obtain ⟨hg,hg'⟩ := hApply (amplitude_smul a hf)
  exact ⟨hg,by rwa [frame_point_smul,he] at hg'⟩

end QG.Scalar.Fields
