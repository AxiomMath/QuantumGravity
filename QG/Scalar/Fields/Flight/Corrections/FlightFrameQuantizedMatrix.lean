import QG.Scalar.Fields.Flight.Corrections.FlightFrameQuantizedAction
import QG.Scalar.Fields.Flight.Corrections.FlightFrameEntrySlope

/-! Quantization of a whole inverse-frequency adjustment, from
its decaying symbol to the differentiable pair and the projected
transpose used by the exponential. All choices precede the path. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 12000000


open scoped ContDiff

set_option backward.isDefEq.respectTransparency false

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

local instance matrixTermOpSpace : NormedSpace ℝ (FrameOp) := inferInstance
local instance matrixTermPairSpace : NormedSpace ℝ (Factor) := inferInstance
local instance matrixTermOpModule : Module ℝ (FrameOp) := inferInstance
local instance matrixTermPairModule : Module ℝ (Factor) := inferInstance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


open Metric QG.Scalar.Binding.PressureFillingGateCovariance

local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3
local notation "Mat" => Matrix Component Component ℂ
local notation "Time" => E × ℝ

/-- One separation of the amplitude operator and its slope on a
compact strip. Both rows are screened in their original order. -/
def FlightFrameQuantizedMatrix (I K : Set (Time)) (n : ℕ) (F : Time → Space3 → Space3 → Mat)
    (g : E → ℝ → Factor) : Prop :=
    ∃ (ι : Type) (_ : Fintype ι) (i j : ι → Component) (p : ι → Time → Function3)
        (a : ι → Space3 → ℂ) (q : ι → Time → Factor),
      (∀ r, FlightFrameCoefficient I (p r)) ∧ (∀ r, ContDiffOn ℝ ∞ (a r) {0}ᶜ) ∧
      (∀ r, ContDiffOn ℝ ∞ (q r) I) ∧
      ∀ θ t, (θ,t) ∈ K →
      let z := (θ,t)
      let A := fun r => flightFrameAngularHigh (a r) n
      let v : Time := (0,1)
      let dp := fun r x => fderiv ℝ (fun w => p r w x) z v
      let dq := fun r => fderiv ℝ (q r) z v
      g θ t = ∑ r, q r z ∧
      (deriv (fun s => (g θ s).1) t,deriv (fun s => (g θ s).2) t) = ∑ r, dq r ∧
      flightFramePart (g θ t) = (1/2:ℝ) • (∑ r, ((q r z).1 + (q r z).2)) ∧
      (∀ r, FlightFrameQuantized (i r) (j r) (A r) (p r z) (q r z) ∧
        FlightFrameQuantized (i r) (j r) (A r) (dp r) (dq r)) ∧
      ∀ x k w,
        (flightFrameHighMatrix n (F z x) k).mulVec w =
          flightFrameEntrySum i j A (fun r => p r z x) k w ∧
        fderiv ℝ (fun y => (flightFrameHighMatrix n (F y x) k).mulVec w) z v =
          flightFrameEntrySum i j A (fun r => dp r x) k w

theorem flight_frame_quantized_matrix {I : Set (Time)} (hI : IsOpen I)
    {K : Set (Time)} (hK : IsCompact K) (hKI : K ⊆ I)
    {b : ℝ} (hb : 0 ≤ b) {n : ℕ} (hn : 1 ≤ n) {F : Time → Space3 → Space3 → Mat}
    (hF : ∀ i j, FlightFrameSeparable I (fun t x k => F t x k i j) 0) :
    ∃ W ≥ (1:ℝ), ∃ g : E → ℝ → Factor,
    (∀ θ t, (θ,t) ∈ K →
      FlightFrameShift b W (g θ t) ∧
      DifferentiableAt ℝ (fun s => (g θ s).1) t ∧ DifferentiableAt ℝ (fun s => (g θ s).2) t ∧
      ‖deriv (fun s => (g θ s).1) t‖ ≤ W ∧ ‖deriv (fun s => (g θ s).2) t‖ ≤ W) ∧
    (∀ θ t, (θ,t) ∈ I → ∀ U : Rot, (∀ x, ∀ k ∈ sphere (0:Space3) 1, ∀ w : Fibre,
      (F (θ,t) (U x) (U k)).mulVec ((componentRotation U).mulVec w) =
        (componentRotation U).mulVec ((F (θ,t) x k).mulVec w)) →
      ∀ u v : amplitudeSpace, frameRep v.val =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (frameRep u.val) →
        frameRep ((g θ t).1 v).val =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (frameRep ((g θ t).1 u).val)) ∧
    FlightFrameQuantizedMatrix I K n F g := by
  obtain ⟨ι,hι,i,j,p,a,hp,ha,he⟩ := flight_frame_separable_vector hF
  obtain ⟨W,hW,q,hq,hAction,hShift⟩ := flight_frame_quantized_sum hI hK hKI hb i j hn hp ha
  let g (θ : E) (t : ℝ) := ∑ r, q r (θ,t)
  have hTest (z : Time) (hz : z ∈ I) := flight_frame_quantized_action (F := F z) hI hz hp ha hn
    (i := i) (j := j) (q := fun r => q r z) (fun r => (hAction r z hz).1) (he z hz)
  refine ⟨W,hW,g,?_,fun θ t h => (hTest (θ,t) h).2,ι,hι,i,j,p,a,q,hp,ha,hq,?_⟩
  · intro θ t ht
    obtain ⟨h,hu,hv,hdu,hdv,_⟩ := hShift θ t ht
    exact ⟨h,hu,hv,hdu,hdv⟩
  intro θ t ht z A v dp dq
  have hz := hKI ht
  obtain ⟨_,_,_,_,_,hd⟩ := hShift θ t ht
  refine ⟨rfl,hd,(hTest z hz).1,fun r => hAction r z hz,?_⟩
  let H := fun s x => flightFrameHighMatrix n (F s x)
  have hH (s : Time) (hs : s ∈ I) (x k w) :
      (H s x k).mulVec w = flightFrameEntrySum i j A (fun r => p r s x) k w :=
    flight_frame_high_matrix (i := i) (j := j) (p := fun r => p r s x) (a := a)
      (F := F s x) (he s hs x) n k w
  exact fun x k w => ⟨hH z hz x k w,flight_frame_entry_slope hI hp hH z hz v x k w⟩

end QG.Scalar.Fields
