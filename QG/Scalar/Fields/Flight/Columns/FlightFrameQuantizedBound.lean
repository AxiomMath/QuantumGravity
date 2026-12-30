import QG.Scalar.Fields.Flight.Corrections.FlightFrameQuantizedMatrix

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

local notation "Slots" => Component → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Mate" => FourierLp →L[ℝ] FourierLp
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Time" => E × ℝ
local notation "Mat" => Matrix Component Component ℂ

attribute [local instance] flightFrameTopology

theorem FlightFrameQuantizedMatrix.bound {I K : Set (Time)}
    {m : ℕ} {F : Time → Space3 → Space3 → Mat} {g : E → ℝ → Factor}
    (hg : FlightFrameQuantizedMatrix I K m F g) (hK : IsCompact K) (hKI : K ⊆ I) :
    ∃ W ≥ (0:ℝ), ∀ t ∈ K, ‖flightFramePart (g t.1 t.2)‖ ≤ W := by
  classical
  obtain ⟨ι, hι, _, _, _, _, q, _, _, hq, hPart⟩ := hg
  let : ContinuousAdd FrameOp :=
    flightFrameTopology.toIsTopologicalSemiring.toContinuousAdd
  let S (t : Time) : FrameOp := (1/2:ℝ) • ∑ r, ((q r t).1 + (q r t).2)
  have hS : ContinuousOn S I :=
    (continuousOn_finsetSum Finset.univ fun r _ =>
      (hq r).continuousOn.fst.add (hq r).continuousOn.snd).const_smul (1/2:ℝ)
  obtain ⟨W, hW⟩ := hK.exists_bound_of_continuousOn (f := S) (hS.mono hKI)
  refine ⟨max 0 W, le_max_left _ _, fun t ht => ?_⟩
  have he : flightFramePart (g t.1 t.2) = S t := (hPart t.1 t.2 ht).2.2.1
  rw [he]
  exact (hW t ht).trans (le_max_right _ _)

end QG.Scalar.Fields
