import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureFlightBands
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureTiming

/-! The frequency and Fourier-domain fields of the released flight on
the explicit travelling optics. -/

noncomputable section
open Set QG.ScalarModel.BH
open QG.Canonical.Aperture
open QG.Canonical.ReleasedColumn (opticalPhaseGap opticalSquare)

namespace QG.Scalar.Barriers

variable {F : Barrier} {E : Family F} {s : Schedule} {b : Travel E s} {l : Tag}

/-- The analytic flight bounds use the fixed release interval, canonical
chart interval and one gap for release, travel and phase separation. -/
structure ApertureFlightBounds (y : Optics b l) : Prop where
  bands : apertureFlightBand l ⊆ {k | chartBand l k} ∧
    {k | chartBand l k} ⊆ Ioi 0
  measurableBands : MeasurableSet (apertureFlightBand l) ∧ MeasurableSet {k | chartBand l k}
  fourierDomain : ∀ u, opticalSquare y u
  gapPositive : 0 < apertureFlightGap l
  releaseMargin : ∀ i, ∀ k ∈ tsupport (amplitudeOpen (E.design (total l)) i) ∩ Ioi 0,
    ∀ k' ∉ apertureFlightBand l, apertureFlightGap l ≤ |k-k'|
  opticalMargin : ∀ k ∈ apertureFlightBand l ∪ promptBand l,
    ∀ k' ∉ {k | chartBand l k}, apertureFlightGap l ≤ |k-k'|
  phaseMargin : ∀ u, opticalPhaseGap y (apertureFlightBand l) {k | chartBand l k}
    (apertureFlightGap l) u
  inputBand : ∀ i, Function.support (amplitudeOpen (E.design (total l)) i) ∩ Ioi 0 ⊆
    apertureFlightBand l

/-- A uniform dyadic floor suffices for the same positive coordinate
slope, analytic flight fields and lossless timing, including freeze. -/
theorem aperture_travel_flight_bounds (E : Family F) :
    ∃ n : ℕ, ∀ s : Schedule, n ≤ s.floor → E.Margins s → ∃ b : Travel E s,
      (∀ j ≥ s.floor, ∀ c ∈ massRange j, ∀ t ∈ Icc (0:ℝ) 200,
        b.density c t ∈ Ioo (0.97:ℝ) 1.01) ∧
      ∀ l, QG.Canonical.BH.valid s l → ∃ y : Optics b l,
        y.shut = apertureShut l ∧ y.stage = apertureStage l ∧ y.η = apertureStep 1 2 ∧
        (∀ U v, deriv (y.coordinate U) v ∈ Icc (1/2:ℝ) 2) ∧
        lossless y ∧ ApertureFlightBounds y := by
  obtain ⟨n, hn⟩ := aperture_travel_explicit_timing E
  obtain ⟨m, hm⟩ := aperture_coordinate_distortion (E := E) (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨j, hj⟩ := aperture_flight_chart_margin
  refine ⟨max n (max m j), fun s hs hE => ?_⟩
  have hn' := (le_max_left n (max m j)).trans hs
  have hm' := ((le_max_left m j).trans (le_max_right n (max m j))).trans hs
  have hj' := ((le_max_right m j).trans (le_max_right n (max m j))).trans hs
  obtain ⟨b, hb, hopt⟩ := hn s hn'
  refine ⟨b, hb, fun l hl => ?_⟩
  obtain ⟨y, hshut, hstage, hswitch, _, hloss, hDomain⟩ := hopt l hl
  obtain ⟨hnn, hint, hmass, _⟩ := travel_light b hl (hb l.1 hl.1 _ hl.2.1)
  obtain ⟨ht, _, hM, _⟩ := label_factors hl
  have hgap := apertureFlightGap_pos ht.le
  have hslope (U v : ℝ) : deriv (y.coordinate U) v ∈ Icc (1/2:ℝ) 2 := by
    have h := abs_lt.mp (hm s hm' b l hl hnn hint hmass y hshut U v)
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hmargin := hj s l hj' hl
  have hband (k : ℝ) (hk : k ∈ apertureFlightBand l ∪ promptBand l) :
      k ∈ apertureFlightBand l :=
    hk.elim id (fun h => aperture_prompt_mem_flightBand ht.le h)
  have hone : (1:ℝ) ∈ Icc (1/2:ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have htravel : apertureFlightBand l ⊆ {k | chartBand l k} := by
    intro k hk
    by_contra hc
    have h := hmargin k hk 1 hone k hc
    rw [mul_one, sub_self, abs_zero] at h
    exact hgap.not_ge h
  have hrelease (i : Multiplet) (k : ℝ)
      (hk : k ∈ tsupport (amplitudeOpen (E.design (total l)) i) ∩ Ioi 0) :
      k ∈ apertureFlightBand l := by
    by_contra hc
    have h := aperture_release_margin hE hl hk hc
    rw [sub_self, abs_zero] at h
    exact hgap.not_ge h
  refine ⟨y, hshut, hstage, hswitch, hslope, hloss, ⟨?_, ?_, hDomain, hgap, ?_, ?_, ?_, ?_⟩⟩
  · exact ⟨htravel, aperture_flightChart_positive hM⟩
  · exact ⟨measurableSet_Icc, aperture_flightChart_measurable l⟩
  · exact fun _ _ hk _ hk' => aperture_release_margin hE hl hk hk'
  · intro k hk k' hk'
    simpa only [mul_one] using hmargin k (hband k hk) 1 hone k' hk'
  · exact fun u k hk k' hk' v =>
      hmargin k (hband k hk) _ (hslope (u/M l) v) k' hk'
  · intro i k hk
    exact hrelease i k ⟨subset_tsupport _ hk.1, hk.2⟩

end QG.Scalar.Barriers
