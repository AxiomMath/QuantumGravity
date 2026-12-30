import QG.Scalar.Fields.Newton.Profiles.NewtonHiddenMiddle
import QG.Scalar.Integration.LocalTests.RegisteredNearbyBand

/-! The coherent band factorization determines the bounded operator on the full field. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Scalar.Microscopic.BandFockProduct
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open private split left right from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.BandFockProduct
open private split_exp from QG.Scalar.Integration.LocalTests.RegisteredBandLift
open private bandInclusion from QG.Scalar.Integration.LocalTests.RegisteredNearbyBand

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- The coherent factorization identifies a bounded operator with the lift of its
compression to the band, tensored with the identity on the complement. -/
theorem newton_hidden_coherent_bandLift (c : Constants) {V : Set Space3}
    (hV : MeasurableSet V) (T : Op completedHilbert)
    (hT : ∀ {f g : Amp}, Amplitude f → Amplitude g →
      ⟪completedSectors.expVec f, T (completedSectors.expVec g)⟫_ℂ =
        ⟪completedSectors.expVec (Vᶜ.indicator f), completedSectors.expVec (Vᶜ.indicator g)⟫_ℂ *
          ⟪completedSectors.expVec (V.indicator f),
            T (completedSectors.expVec (V.indicator g))⟫_ℂ) :
    ∃ K : Op (bandSpace c V), T = bandLift c hV K := by
  let U := bandInclusion c V
  let K : Op (bandSpace c V) := U.adjoint.comp (T.comp U)
  refine ⟨K, onTotal completedSectors.total ?_⟩
  rintro ⟨g, hg⟩
  apply eqByTotal completedSectors.total
  rintro ⟨f, hf⟩
  obtain ⟨hfo, hfi, hsplitF⟩ := split_exp c hV hf
  obtain ⟨hgo, hgi, hsplitG⟩ := split_exp c hV hg
  let z := K (right hV hgi)
  have hz : InRegion (base c) V (U z) :=
    InRegion.mono (base c) (inRegion_of_offBand (c := c) hV.compl z.property) (by simp)
  have hLift : bandLift c hV K (join hV hgo hgi) = join hV hgo hz :=
    (split (x := base c) hV).second K (left hV hgo) (right hV hgi)
  have hInner : ⟪(base c).F.expVec (V.indicator f), U z⟫_ℂ =
      ⟪(base c).F.expVec (V.indicator f), T ((base c).F.expVec (V.indicator g))⟫_ℂ := by
    change ⟪right hV hfi, U.adjoint (T (U (right hV hgi)))⟫_ℂ = _
    exact U.adjoint_inner_right (right hV hfi) (T (U (right hV hgi)))
  change ⟪completedSectors.expVec f, T (completedSectors.expVec g)⟫_ℂ =
    ⟪completedSectors.expVec f, bandLift c hV K (completedSectors.expVec g)⟫_ℂ
  rw [hT hf hg]
  change _ = ⟪(base c).F.expVec f, bandLift c hV K ((base c).F.expVec g)⟫_ℂ
  rw [hsplitF, hsplitG, hLift]
  exact ((join_inner hV hfo hfi hgo hz).trans (congrArg₂ (· * ·) rfl hInner)).symm

/-- A finite-mode count middle supported on the band is a literal band lift
on the full completed field. -/
theorem newton_hidden_middle_bandLift (c : Constants) {d : ℕ}
    (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    {V : Set Space3} (hV : MeasurableSet V)
    (hs : ∀ i, ∀ᵐ k ∂volume, k ∉ V → e i k = 0)
    (cap : ℕ) (j : Fin d) (F : ℕ → ℝ) :
    ∃ K : Op (bandSpace c V),
      relativeEntry_countMiddle (relativeEntry_wickOccupationColumns completedSectors e he ho)
        cap j F = bandLift c hV K :=
  newton_hidden_coherent_bandLift c hV _ fun hf hg =>
    newton_hidden_middle_coherent e he ho hV hs cap j F hf hg

end QG.Scalar.Fields
