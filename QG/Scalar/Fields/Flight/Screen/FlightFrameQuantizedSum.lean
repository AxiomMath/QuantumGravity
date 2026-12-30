import QG.Scalar.Fields.Flight.Columns.FlightFrameQuantize
import QG.Scalar.Fields.Flight.Columns.FlightFrameAngularHigh
import QG.Scalar.Fields.Flight.Corrections.FlightFrameSumSlope
import QG.Scalar.Fields.Flight.Screen.FlightFrameSeparatedAnti

/-! Quantize all the entries of one inverse-frequency term before
restricting to a signed path. The adjoint and the derivative use
the same angular factors and one graph bound. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000


open scoped ContDiff

set_option backward.isDefEq.respectTransparency false

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

local instance quantizedSumOpSpace : NormedSpace ℝ (FrameOp) := inferInstance
local instance quantizedSumPairSpace : NormedSpace ℝ (Factor) := inferInstance
local instance quantizedSumOpModule : Module ℝ (FrameOp) := inferInstance
local instance quantizedSumPairModule : Module ℝ (Factor) := inferInstance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Metric

set_option maxHeartbeats 9000000

theorem flight_frame_quantized_sum {ι : Type} [Fintype ι] {I : Set (E × ℝ)}
    (hI : IsOpen I) {K : Set (E × ℝ)} (hK : IsCompact K) (hKI : K ⊆ I)
    {b : ℝ} (hb : 0 ≤ b) (i j : ι → Component) {n : ℕ} (hn : 1 ≤ n)
    {p : ι → E × ℝ → Function3} {a : ι → Space3 → ℂ}
    (hp : ∀ r, FlightFrameCoefficient I (p r)) (ha : ∀ r, ContDiffOn ℝ ∞ (a r) {0}ᶜ) :
    ∃ W ≥ (1:ℝ), ∃ q : ι → E × ℝ → Factor,
      (∀ r, ContDiffOn ℝ ∞ (q r) I) ∧
      (∀ r, ∀ z ∈ I,
        FlightFrameQuantized (i r) (j r) (flightFrameAngularHigh (a r) n) (p r z) (q r z) ∧
        FlightFrameQuantized (i r) (j r) (flightFrameAngularHigh (a r) n)
          (fun x => fderiv ℝ (fun w => p r w x) z (0,1)) (fderiv ℝ (q r) z (0,1))) ∧
      ∀ θ t, (θ,t) ∈ K →
        let g := fun s => ∑ r, q r (θ,s)
        let u := fun s => (g s).1
        let v := fun s => (g s).2
        FlightFrameShift b W (g t) ∧
        DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ v t ∧
        ‖deriv u t‖ ≤ W ∧ ‖deriv v t‖ ≤ W ∧
        (deriv u t,deriv v t) = ∑ r, fderiv ℝ (q r) (θ,t) (0,1) := by
  have hsub : sphere (0:Space3) 1 ⊆ {0}ᶜ := by
    intro k hk hzero
    have : k = 0 := hzero
    simpa [this] using mem_sphere_zero_iff_norm.mp hk
  have hAng (r : ι) := flight_frame_angular_high ((ha r).continuousOn.mono hsub) hn hb
  choose M hM hMul using fun r => (hAng r).2.1
  choose W _ q hq hAction hShift using fun r =>
    (hp r).quantize hI hK hKI (0,1) (i r) (j r) hb (hM r) (hAng r).1 (hMul r)
  refine ⟨max 1 (∑ r, W r),le_max_left ..,q,hq,hAction,?_⟩
  intro θ t ht g u v
  have hle : ∑ r, W r ≤ max 1 (∑ r, W r) := le_max_right ..
  obtain ⟨hA,hu,hv,hdu,hdv,he⟩ := flight_frame_sum_slope hI (hKI ht) (W := W) hq
    (fun r => hShift r _ ht)
  exact ⟨hA.mono hle,hu,hv,hdu.trans hle,hdv.trans hle,he⟩

end QG.Scalar.Fields
