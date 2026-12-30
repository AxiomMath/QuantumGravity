import QG.Scalar.Integration.LocalTests.RegisteredBandPosition
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitFactor

/-! The high selected occupation test preserves an arbitrary exterior
spectator in the original physical join. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson QG.Scalar.Microscopic.BandFockProduct
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries

set_option autoImplicit false

/-- The high selected occupation of a joined state comes from the inside
factor, with the original exterior vector carried through. -/
theorem newton_hit_occupation_tail_join {c : Constants} {V : Set Space3} (hV : MeasurableSet V)
    {d : ℕ} (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (hs : ∀ i, ∀ᵐ k ∂volume, k ∉ V → e i k = 0) (m : ℕ)
    {u w : completedHilbert.E} (hu : InRegion (base c) Vᶜ u) (hw : InRegion (base c) V w) :
    let R := 1 - newton_hit_occupation_cut completedSectors e he ho m
    ∃ hz : InRegion (base c) V (R w), R (join hV hu hw) = join hV hu hz := by
  intro R
  obtain ⟨K,hR⟩ := newton_hit_occupation_tail_bandLift e he ho c hV hs m
  change R = bandLift c hV K at hR
  rw [hR]
  exact bandLift_join hV K hu hw

end QG.Scalar.Laboratory
