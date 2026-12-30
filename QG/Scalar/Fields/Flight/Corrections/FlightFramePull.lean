import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpansion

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

variable {d e : ℝ}

local notation "W" => flightFrameWindowOp
local notation "Coefficients" => ℕ → E → Symbol
local notation "Operator" => E → ℝ → Op

variable {A B : E → ℝ → Op} {U V : ℕ → E → Symbol}

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {J : Set D} {g : D → E}

theorem FlightFrameCoefficient.pull {p : E → Function3} (h : FlightFrameCoefficient I p)
    (hg : ContDiffOn ℝ ∞ g J) (hJI : MapsTo g J I) :
    FlightFrameCoefficient J (fun s => p (g s)) := by
  obtain ⟨u, hu, he⟩ := h
  refine ⟨u ∘ Prod.map g id, hu.comp (hg.prodMap contDiffOn_id) ?_, ?_⟩
  · intro q hq
    exact ⟨hJI hq.1, hq.2⟩
  · intro s hs x r
    exact he (g s) (hJI hs) x r

theorem FlightFrameDegree.pull (h : FlightFrameDegree I d F a)
    (hg : ContDiffOn ℝ ∞ g J) (hJI : MapsTo g J I) :
    FlightFrameDegree J d (fun s => F (g s)) a := by
  refine ⟨?_, fun s hs => h.hom (g s) (hJI hs), h.flat⟩
  obtain ⟨ι, hι, p, c, b, hp, hb, he, hf⟩ := h.sep
  exact ⟨ι, hι, fun i s => p i (g s), c, b,
    fun i => FlightFrameCoefficient.pull (hp i) hg hJI, hb,
    fun s hs => he (g s) (hJI hs), hf⟩

theorem FlightFrameExpansion.pull (h : FlightFrameExpansion I d A U a)
    (hg : ContDiffOn ℝ ∞ g J) (hJI : MapsTo g J I) :
    FlightFrameExpansion J d (fun s => A (g s)) (fun j s => U j (g s)) a := by
  have hImage (L : Set D) (hL : IsCompact L) (hLJ : L ⊆ J) :
      IsCompact (g '' L) ∧ g '' L ⊆ I :=
    ⟨hL.image_of_continuousOn (hg.continuousOn.mono hLJ), (hJI.mono_left hLJ).image_subset⟩
  refine ⟨fun j => (h.degree j).pull hg hJI, ?_, ?_⟩
  · intro L hL hLJ
    obtain ⟨hCompact, hSubset⟩ := hImage L hL hLJ
    obtain ⟨m, C, hC, hBound⟩ := h.moderate (g '' L) hCompact hSubset
    exact ⟨m, C, hC, fun s hs => hBound (g s) (mem_image_of_mem g hs)⟩
  · intro L hL hLJ n
    obtain ⟨hCompact, hSubset⟩ := hImage L hL hLJ
    obtain ⟨N, C, hC, hBound⟩ := h.price (g '' L) hCompact hSubset n
    exact ⟨N, C, hC, fun s hs => hBound (g s) (mem_image_of_mem g hs)⟩

end QG.Scalar.Fields
