import QG.Scalar.Fields.Flight.Corrections.FlightFrameQuantizedMatrix
import QG.Scalar.Fields.Flight.Screen.FlightFrameQuantizedSum
import QG.Scalar.Fields.Flight.Screen.FlightFrameInverse

/-! Uniform shift and time-derivative bounds for the supplied quantized factors. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric MeasureTheory ScalarModel ScalarModel.Null Boson Fields QG.Scalar.Laboratory Canonical Canonical.Stations
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open scoped Topology

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Time" => Param × ℝ
local notation "Mat" => Matrix Component Component ℂ

theorem pilotGrazingQuantizedShift {I K : Set (Time)} (hI : IsOpen I)
    (hK : IsCompact K) (hKI : K ⊆ I) {b : ℝ} (hb : 0 ≤ b)
    {n : ℕ} (hn : 1 ≤ n) {F : Time → Space3 → Space3 → Mat}
    {g : Param → ℝ → Factor} (hg : FlightFrameQuantizedMatrix I I n F g) :
    ∃ W ≥ (1:ℝ), ∀ θ t, (θ,t) ∈ K →
      FlightFrameShift b W (g θ t) ∧
      DifferentiableAt ℝ (fun s => (g θ s).1) t ∧ DifferentiableAt ℝ (fun s => (g θ s).2) t ∧
      ‖deriv (fun s => (g θ s).1) t‖ ≤ W ∧ ‖deriv (fun s => (g θ s).2) t‖ ≤ W := by
  obtain ⟨ι, hι, i, j, p, a, q, hp, ha, _, hGiven⟩ := hg
  obtain ⟨W, hW, Q, _, hQuantized, hShift⟩ := flight_frame_quantized_sum hI hK hKI hb i j hn hp ha
  have hEq (θ : Param) (t : ℝ) (ht : (θ,t) ∈ I) : g θ t = ∑ r, Q r (θ,t) := by
    obtain ⟨hSum, _, _, hEntries, _⟩ := hGiven θ t ht
    rw [hSum]
    apply Finset.sum_congr rfl
    intro r _
    obtain ⟨_, _, hMoments⟩ := (hp r).moments hI isCompact_singleton (singleton_subset_iff.mpr ht) 0
    obtain ⟨d, hd, hi, he, _⟩ := hMoments (θ,t) (mem_singleton _)
    have hEntry := (hEntries r).1 d hd hi he
    have hEntry' := (hQuantized r (θ,t) ht).1 d hd hi he
    apply Prod.ext
    · apply ContinuousLinearMap.ext
      intro u
      exact Subtype.ext (frameRep_ext (EventuallyEq.trans (hEntry.1 u) (EventuallyEq.symm (hEntry'.1 u))))
    · apply ContinuousLinearMap.ext
      intro u
      exact Subtype.ext (frameRep_ext (EventuallyEq.trans (hEntry.2 u) (EventuallyEq.symm (hEntry'.2 u))))
  refine ⟨W, hW, fun θ t ht => ?_⟩
  obtain ⟨hS, hu, hv, hdu, hdv, _⟩ := hShift θ t ht
  have hTime : Continuous (fun s : ℝ => (θ,s)) := continuous_const.prodMk continuous_id
  have hLocal : ∀ᶠ s in 𝓝 t, (θ,s) ∈ I :=
    (hTime.tendsto t).eventually (hI.mem_nhds (hKI ht))
  have hEvent : g θ =ᶠ[𝓝 t] (fun s => ∑ r, Q r (θ,s)) :=
    hLocal.mono fun s hs => hEq θ s hs
  have hLeft : (fun s => (g θ s).1) =ᶠ[𝓝 t] (fun s => (∑ r, Q r (θ,s)).1) :=
    hEvent.mono fun _ h => congrArg Prod.fst h
  have hRight : (fun s => (g θ s).2) =ᶠ[𝓝 t] (fun s => (∑ r, Q r (θ,s)).2) :=
    hEvent.mono fun _ h => congrArg Prod.snd h
  refine ⟨?_, hu.congr_of_eventuallyEq hLeft, hv.congr_of_eventuallyEq hRight, ?_, ?_⟩
  · simpa only [hEq θ t (hKI ht)] using hS
  · rw [hLeft.deriv_eq]
    exact hdu
  · rw [hRight.deriv_eq]
    exact hdv

end QG.Scalar.Measurements.Stations
