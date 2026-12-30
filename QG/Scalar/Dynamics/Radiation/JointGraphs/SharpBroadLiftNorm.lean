import QG.Scalar.Laboratory.Newton.Probes.NewtonHitSplit
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitFrame
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitJoin
import QG.Scalar.Integration.LocalTests.RegisteredBandPosition

/-! Band count compression can be tested on the total count cut with a vacuum spectator. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields QG.Scalar.Microscopic.BandFockProduct
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open private bandInclusion from QG.Scalar.Integration.LocalTests.RegisteredNearbyBand
open private housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private split left right from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.BandFockProduct
open private vac_region vacuum_left from QG.Scalar.Integration.LocalTests.RegisteredBandLift

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private theorem broad_band_inclusion_region {c : Constants} {V : Set Space3} (hV : MeasurableSet V)
    (w : (bandSpace c V).E) : InRegion (base c) V (bandInclusion c V w) :=
  InRegion.mono (base c) (inRegion_of_offBand (c := c) hV.compl w.property) (by simp)

private theorem broad_band_lift_of_join (c : Constants) {V : Set Space3} (hV : MeasurableSet V)
    (T : Op completedHilbert)
    (hT : ∀ {u w : completedHilbert.E} (hu : InRegion (base c) Vᶜ u) (hw : InRegion (base c) V w),
      ∃ hz : InRegion (base c) V (T w), T (join hV hu hw) = join hV hu hz) :
    ∃ K : Op (bandSpace c V), T = bandLift c hV K ∧
      ∀ w : (bandSpace c V).E, ‖K w‖ = ‖T (bandInclusion c V w)‖ := by
  let S := sharpOffBand (housingSectors (base c)) Vᶜ
  let U := bandInclusion c V
  let K : Op (bandSpace c V) := (T.comp U).codRestrict S fun w =>
    (right hV ((hT (vac_region c Vᶜ) (broad_band_inclusion_region hV w)).choose)).property
  refine ⟨K, ?_, fun _ => rfl⟩
  apply ContinuousLinearMap.ext_on (join_dense (x := base c) hV)
  rintro _ ⟨u, w, hu, hw, rfl⟩
  obtain ⟨hz, hJoined⟩ := hT hu hw
  let J := split (x := base c) hV
  have hMapped : K (right hV hw) = right hV hz := Subtype.ext rfl
  exact hJoined.trans (((J.second K (left hV hu) (right hV hw)).trans
    (congrArg (J.pair (left hV hu)) hMapped)).symm)

private theorem broad_band_count_inside (c : Constants) {V : Set Space3} (hV : MeasurableSet V)
    (n : ℕ) {w : completedHilbert.E} (hw : InRegion (base c) V w) :
    ((relativeEntry_countBandNumber V hV).spectral completedSectors).P (Iic (n:ℝ)) w =
      newtonHitQ n w := by
  let B := ((relativeEntry_countBandNumber V hV).spectral completedSectors).P (Iic (n:ℝ))
  let hn := measurableSet_Iic (a := (n:ℝ))
  let hQ := inRegion_project hw ShellObservable.number hn
  have hIn : B w = B (join hV (vac_region c Vᶜ) hw) :=
    congrArg (fun u : completedHilbert.E => B u) (vacuum_left hV hw).symm
  have hJoin : B (join hV (vac_region c Vᶜ) hw) = (join hV (vac_region c Vᶜ) hQ : completedHilbert.E) :=
    newton_hit_count_join hV (vac_region c Vᶜ) hw hn
  have hOut : (join hV (vac_region c Vᶜ) hQ : completedHilbert.E) = newtonHitQ n w :=
    vacuum_left hV hQ
  exact hIn.trans (hJoin.trans hOut)

private theorem broad_band_count_join (c : Constants) {V : Set Space3} (hV : MeasurableSet V)
    (n : ℕ) {u w : completedHilbert.E} (hu : InRegion (base c) Vᶜ u) (hw : InRegion (base c) V w) :
    let B := ((relativeEntry_countBandNumber V hV).spectral completedSectors).P (Iic (n:ℝ))
    ∃ hz : InRegion (base c) V (B w), B (join hV hu hw) = join hV hu hz := by
  intro B
  have h := broad_band_count_inside c hV n hw
  have hQ : InRegion (base c) V (newtonHitQ n w) :=
    inRegion_project hw ShellObservable.number measurableSet_Iic
  have hB : InRegion (base c) V (B w) := h.symm ▸ hQ
  refine ⟨hB, ?_⟩
  have hJoin := newton_hit_count_join hV hu hw (measurableSet_Iic (a := (n:ℝ)))
  change B (join hV hu hw) = _ at hJoin
  rw [hJoin]
  congr 1
  exact h.symm

/-- The band count cut is the lift of the total count cut restricted to that band. -/
theorem broad_band_count_lift (c : Constants) {V : Set Space3} (hV : MeasurableSet V) (n : ℕ) :
    ∃ K : Op (bandSpace c V),
      ((relativeEntry_countBandNumber V hV).spectral completedSectors).P (Iic (n:ℝ)) =
        bandLift c hV K := by
  obtain ⟨K, he, _⟩ := broad_band_lift_of_join c hV _
    (fun hu hw => broad_band_count_join c hV n hu hw)
  exact ⟨K, he⟩

/-- The norm of the two band count cuts is bounded by the total-count compression of the lifted map. -/
theorem broad_band_lift_norm (c : Constants) {V : Set Space3} (hV : MeasurableSet V)
    {A : Op completedHilbert} (hA : ∃ K : Op (bandSpace c V), A = bandLift c hV K) (n : ℕ) :
    let B := ((relativeEntry_countBandNumber V hV).spectral completedSectors).P (Iic (n:ℝ))
    ‖B*A*B‖ ≤ ‖newtonHitQ n*A*newtonHitQ n‖ := by
  intro B
  obtain ⟨K, rfl⟩ := hA
  let A := bandLift c hV K
  have hJoin {u w : completedHilbert.E} (hu : InRegion (base c) Vᶜ u) (hw : InRegion (base c) V w) :
      ∃ hz : InRegion (base c) V ((B*A*B) w), (B*A*B) (join hV hu hw) = join hV hu hz := by
    obtain ⟨hBw, hB⟩ := broad_band_count_join c hV n hu hw
    obtain ⟨hABw, hAB⟩ := bandLift_join hV K hu hBw
    obtain ⟨hz, hBAB⟩ := broad_band_count_join c hV n hu hABw
    refine ⟨hz, ?_⟩
    change B (A (B (join hV hu hw))) = _
    rw [hB, hAB, hBAB]
    rfl
  obtain ⟨T, hLift, hRead⟩ := broad_band_lift_of_join c hV (B*A*B) hJoin
  rw [hLift]
  refine (bandLift_norm_le hV T).trans (ContinuousLinearMap.opNorm_le_bound T (norm_nonneg _) ?_)
  intro v
  rw [hRead]
  let w : completedHilbert.E := bandInclusion c V v
  have hw := broad_band_inclusion_region hV v
  have hBw : InRegion (base c) V (B w) := (broad_band_count_join c hV n (vac_region c Vᶜ) hw).choose
  have hABw := bandLift_mem hV K hBw
  change ‖B (A (B w))‖ ≤ ‖newtonHitQ n*A*newtonHitQ n‖ * ‖v‖
  rw [broad_band_count_inside c hV n hABw, broad_band_count_inside c hV n hw]
  exact (newtonHitQ n*A*newtonHitQ n).le_opNorm w

end QG.Scalar.Dynamics.Radiation

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields QG.Scalar.Microscopic.BandFockProduct
open Scattering.RadialRegistration (base)
open QG.Scalar.Dynamics.Radiation
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- Selected occupation projections commute with the count cut on their band. -/
theorem NewtonHitSelected.band_count {V : Set Space3}
    (hV : MeasurableSet V) {k : ℕ} {R : Op completedHilbert} (hR : NewtonHitSelected V k R) (n : ℕ) :
    Commute R (((relativeEntry_countBandNumber V hV).spectral completedSectors).P (Iic (n:ℝ))) := by
  let c := ScalarModel.BH.units
  let B := ((relativeEntry_countBandNumber V hV).spectral completedSectors).P (Iic (n:ℝ))
  have hRJoin {u w : completedHilbert.E} (hu : InRegion (base c) Vᶜ u) (hw : InRegion (base c) V w) :
      ∃ hz : InRegion (base c) V (R w), R (join hV hu hw) = join hV hu hz := by
    obtain ⟨_, e, he, ho, hs, rfl⟩ := hR
    exact newton_hit_occupation_tail_join hV e he ho hs k hu hw
  change R*B = B*R
  apply ContinuousLinearMap.ext_on (join_dense (x := base c) hV)
  rintro _ ⟨u, w, hu, hw, rfl⟩
  obtain ⟨hBw, hB⟩ := broad_band_count_join c hV n hu hw
  obtain ⟨hRw, hR'⟩ := hRJoin hu hw
  obtain ⟨_, hRB⟩ := hRJoin hu hBw
  obtain ⟨_, hBR⟩ := broad_band_count_join c hV n hu hRw
  change R (B (join hV hu hw)) = B (R (join hV hu hw))
  rw [hB, hR', hRB, hBR]
  congr 1
  change R (B w) = B (R w)
  rw [broad_band_count_inside c hV n hw, broad_band_count_inside c hV n hRw]
  exact DFunLike.congr_fun (hR.count n).eq w

end QG.Scalar.Laboratory
