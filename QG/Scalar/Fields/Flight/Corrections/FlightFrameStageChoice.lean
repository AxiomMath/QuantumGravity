import QG.Scalar.Fields.Flight.Corrections.FlightFrameQuantizedStrip
import QG.Scalar.Fields.Flight.Corrections.FlightFrameAntiSymbol
import QG.Scalar.Fields.Flight.Corrections.FlightFrameCovariant

import QG.Scalar.Measurements.Survey.Launches.PilotGrazingRotatePart

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

open scoped Matrix
local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Slots" => Component → FourierLp
local notation "Block" => Matrix Component Component (Op)
local notation "Mat" => Matrix Component Component ℂ
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace

local notation "Split" => Bool → Block
local notation "Plane" => Bool → Mat

open Boson.TensorTests





open QG.Geometry.Hamiltonian Metric
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3

attribute [local instance] flightFrameTopology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I K : Set (E × ℝ)} {R : E × ℝ → ℝ → Split} {H : E × ℝ → Space3 → DensityValues}
  {G C : E × ℝ → Space3 → Space3 → Mat} {n : ℕ} {U : Out} {V : In}

local notation "Time" => E × ℝ

theorem flight_frame_stage_choice
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hs : FlightFrameAtInfinity I (fun t x => flightFrameInverseSpeed (H t x)) 1)
    (hc : ∀ i j, FlightFrameSeparable I (fun t x k => C t x k i j) 0) (n : ℕ) :
    ∃ g : E → ℝ → Factor, FlightFrameQuantizedMatrix I I (n+1)
      (fun t x k => flightFrameAntiSymbol (flightFrameInverseSpeed (H t x)) (C t x k)) g ∧
      ∀ θ t, (θ,t) ∈ K →
        DifferentiableAt ℝ (fun s => (g θ s).1) t ∧
        DifferentiableAt ℝ (fun s => (g θ s).2) t ∧
        ((∀ (O : Rot) x, flightFrameInverseSpeed (H (θ,t) (O x)) =
          flightFrameInverseSpeed (H (θ,t) x)) → FlightFrameRadial (C (θ,t)) →
        ∀ (O : Rot) (P : FrameOp), (∀ u, frameRep (P u).val =ᵐ[volume]
          QG.Scalar.Laboratory.facePastRotateAmp O (frameRep u.val)) →
        ∀ u, flightFramePart (g θ t) (P u) = P (flightFramePart (g θ t) u)) := by
  have hSep := flight_frame_anti_separable (C := C) hs hc
  obtain ⟨W,_,g,hDiff,hRot,hg⟩ := flight_frame_quantized_strip hI hK hKI
    (b := 0) le_rfl (Nat.succ_pos n) hSep
  refine ⟨g,hg,?_⟩
  intro θ t ht
  have hDiff' := hDiff θ t ht
  refine ⟨hDiff'.2.1,hDiff'.2.2.1,?_⟩
  intro hSpeed hRadial O T hT u
  let r := fun x => flightFrameInverseSpeed (H (θ,t) x)
  have hR (A : Rot) := flight_frame_anti_rotation (r := r) (C := C (θ,t)) A
    (hSpeed A) (hRadial A)
  have hPart := QG.Scalar.Measurements.Stations.pilotGrazingRotatePart (q := g θ t)
    (b := 0) (M := W) hDiff'.1.1 (fun A => hRot θ t (hKI ht) A (hR A))
  have hEq := (hPart O u (T u) (hT u)).trans (hT (flightFramePart (g θ t) u)).symm
  exact Subtype.ext (frameRep_ext hEq)

end QG.Scalar.Fields
