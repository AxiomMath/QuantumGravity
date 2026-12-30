import QG.Scalar.Fields.Flight.Screen.FlightFrameSeparatedEntry
import QG.Scalar.Fields.Flight.Screen.FlightFrameShiftSum
import QG.Scalar.Fields.Flight.Columns.FlightFrameCoefficientParameter
import QG.Scalar.Fields.Flight.Columns.FlightFrameCoefficientSpectrum

/-! Quantization on the signed slab. The exact transpose and
the differentiated pair have the same graph gain and one
common price on compact parameter sets. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

open scoped ContDiff BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}
  {f g : E → Function3}

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

private theorem frame_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : E → Space3 →ᵇ ℝ) (L : (Space3 →ᵇ ℝ) →L[ℝ] F)
    (hu : ContDiffOn ℝ ∞ u I) (hI : IsOpen I) :
    ContDiffOn ℝ ∞ (L ∘ u) I ∧ ∀ t ∈ I, ∀ v,
      fderiv ℝ (L ∘ u) t v = L (fderiv ℝ u t v) := by
  refine ⟨L.contDiff.comp_contDiffOn hu,?_⟩
  intro t ht v
  have hd := (hu.contDiffAt (hI.mem_nhds ht)).differentiableAt (by simp)
  exact congrArg (fun A : E →L[ℝ] F => A v)
    (L.hasFDerivAt.comp t hd.hasFDerivAt).fderiv

local instance quantizeOpSpace : NormedSpace ℝ (FrameOp) := inferInstance
local instance quantizePairSpace : NormedSpace ℝ (Factor) := inferInstance
local instance quantizeOpModule : Module ℝ (FrameOp) := inferInstance
local instance quantizePairModule : Module ℝ (Factor) := inferInstance

/-- The same pair acts by the separated formula for every
integrable inverse-transform representative of f. -/
def FlightFrameQuantized (i j : Component) (a : Space3 → ℂ) (p : Function3)
    (q : Factor) : Prop :=
  ∀ d : Space3 → ℂ, Measurable d → Integrable d →
    (∀ x, radialAngularInverse d x = (p x : ℂ)) → FlightFrameSeparatedEntry i j a d q

theorem FlightFrameCoefficient.quantize (hf : FlightFrameCoefficient I f) (hI : IsOpen I)
    {K : Set E} (hK : IsCompact K) (hKI : K ⊆ I) (v : E)
    (i j : Component) {b M : ℝ} (hb : 0 ≤ b) (hM : 0 ≤ M)
    {a : Space3 → ℂ} (ha : Measurable a) (h : ∀ k, (1+b*‖k‖) * ‖a k‖ ≤ M) :
    ∃ W ≥ (1:ℝ), ∃ q : E → Factor, ContDiffOn ℝ ∞ q I ∧
      (∀ t ∈ I, FlightFrameQuantized i j a (f t) (q t) ∧
        FlightFrameQuantized i j a (fun x => fderiv ℝ (fun s => f s x) t v)
          (fderiv ℝ q t v)) ∧
      ∀ t ∈ K, FlightFrameShift b W (q t) ∧ FlightFrameShift b W (fderiv ℝ q t v) := by
  obtain ⟨L,hL⟩ := flight_frame_separated_entry i j hb hM ha h
  obtain ⟨u,hu,he⟩ := hf.uniform hI
  let q : E → Factor := L ∘ u
  obtain ⟨hq,hq'⟩ := frame_comp (F := Factor) u L hu hI
  have hTest (p : Space3 →ᵇ ℝ) (z : Function3) (hz : ∀ x, p x = z x) :
      FlightFrameQuantized i j a z (L p) := by
    intro d hd hi he
    exact (hL p hd hi (fun x _ => by rw [he,hz])).1
  have hBound {g : E → Function3} (hg : FlightFrameCoefficient I g) :
      ∃ W : ℝ, ∀ t ∈ K, ∀ p : Space3 →ᵇ ℝ, (∀ x, p x = g t x) → FlightFrameShift b W (L p) := by
    obtain ⟨D,hD,hSpec⟩ := hg.spectrum hI hK hKI hb
    refine ⟨‖radialAngularFactor‖ * D * M,?_⟩
    intro t ht p hp
    obtain ⟨d,hd,hi,he,hW⟩ := hSpec t ht
    exact (hL p hd hi (fun x _ => by rw [he,hp])).2 D hD hW
  obtain ⟨A,hA⟩ := hBound hf
  obtain ⟨B,hB⟩ := hBound (hf.parameter hI v)
  refine ⟨max 1 (max A B),le_max_left _ _,q,hq,?_,?_⟩
  · intro t ht
    rw [show fderiv ℝ q t v = _ from hq' t ht v]
    exact ⟨hTest _ _ (he t ht).1,hTest _ _ ((he t ht).2 v)⟩
  intro t ht
  rw [show fderiv ℝ q t v = _ from hq' t (hKI ht) v]
  exact ⟨(hA t ht _ (he t (hKI ht)).1).mono ((le_max_left A B).trans (le_max_right _ _)),
    (hB t ht _ ((he t (hKI ht)).2 v)).mono ((le_max_right A B).trans (le_max_right _ _))⟩

end QG.Scalar.Fields
