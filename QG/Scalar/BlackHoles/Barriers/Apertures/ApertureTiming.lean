import QG.Scalar.BlackHoles.Barriers.Apertures.OpticsMargins
import QG.Scalar.BlackHoles.Barriers.Apertures.TravelLight
import QG.Scalar.BlackHoles.Barriers.Apertures.AperturePersistence
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCovered
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureOpticalSquare

/-! The last two fields of the canonical collapse system. The floor is
chosen independently of the trigger, the analysis and the two pulses.
The same density also satisfies the uniform cubic mass law. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel.BH
open QG.Canonical.Aperture (Family Travel massRange Optics lossless Covered)
open QG.Canonical.ReleasedColumn (opticalSquare)

namespace QG.Scalar.Barriers

variable {F : Barrier}

/-- The travelling law uses the same explicit shutter, stage and switch on
all valid labels. Positivity extends to every normalized date and the two
ports have the Fourier L² domain at each physical date. -/
theorem aperture_travel_explicit_timing (E : Family F) :
    ∃ n : ℕ, ∀ s : Schedule, n ≤ s.floor → ∃ b : Travel E s,
      (∀ j ≥ s.floor, ∀ c ∈ massRange j, ∀ y ∈ Icc (0:ℝ) 200,
        b.density c y ∈ Ioo (0.97:ℝ) 1.01) ∧
      ∀ l, QG.Canonical.BH.valid s l → ∃ y : Optics b l,
        y.shut = apertureShut l ∧ y.stage = apertureStage l ∧ y.η = apertureStep 1 2 ∧
        (∀ U v, 0 < deriv (y.coordinate U) v) ∧
        lossless y ∧ ∀ u, opticalSquare y u := by
  obtain ⟨n, hn⟩ := bounded_travel_exists E
  obtain ⟨m, hm⟩ := aperture_shut_margin (E := E)
  refine ⟨max n m, fun s hs => ?_⟩
  obtain ⟨b, hb⟩ := hn s ((le_max_left _ _).trans hs)
  refine ⟨b, hb, fun l hl => ?_⟩
  obtain ⟨he, _, hM, hK⟩ := label_factors hl
  obtain ⟨hnn, hint, hmass, _⟩ := travel_light b hl (hb l.1 hl.1 _ hl.2.1)
  have hshut := hm s ((le_max_right _ _).trans hs) b l hl hnn hint hmass
  have hslope (U v : ℝ) (hp : 0 < U-v) := aperture_path_slope (b := b) he hM hint hnn
    (hmass.trans (by linarith)) hp
  let y : Optics b l := apertureOptics hK hM fun U v hp =>
    (hslope (U := U) (v := v) ((by positivity : 0 < K l/4).trans hp.1)).2
  have hpos (U v : ℝ) : 0 < deriv (y.coordinate U) v := by
    apply aperture_coordinate_positive y (apertureOpticsWindow_bounds _ _ _ _ _).1
    intro hv
    have hp := y.window.1 hv
    have hp₀ : 0 < U-v := (by positivity : 0 < K l/8).trans_le hp.1
    have h := hslope (U := U) (v := v) hp₀
    exact ⟨h.1, (one_div_pos.mpr hp₀).le.trans h.2, hshut U v hp⟩
  exact ⟨y, rfl, rfl, rfl, hpos, aperture_lossless_of_positive y fun U _ => hpos U,
    fun u => aperture_opticalSquare y (hpos (u/M l))⟩

/-- Every aperture family admits the travelling law with lossless optics
on all valid labels simultaneously, including the lowest dyadic block. -/
theorem aperture_travel_timing (E : Family F) :
    ∃ n : ℕ, ∀ s : Schedule, n ≤ s.floor → ∃ b : Travel E s,
      (∀ j ≥ s.floor, ∀ c ∈ massRange j, ∀ y ∈ Icc (0:ℝ) 200,
        b.density c y ∈ Ioo (0.97:ℝ) 1.01) ∧
      ∀ l, QG.Canonical.BH.valid s l → ∃ y : Optics b l, lossless y := by
  obtain ⟨n, hn⟩ := aperture_travel_explicit_timing E
  refine ⟨n, fun s hs => ?_⟩
  obtain ⟨b, hb, hOptics⟩ := hn s hs
  exact ⟨b, hb, fun l hl => (hOptics l hl).imp fun _ hy => hy.2.2.2.2.1⟩

/-- A joint floor for the explicit design, with the count cover chosen
before any resolution or error parameter. -/
theorem aperture_propagation (S : ∀ c, Static (apertureDesign F c))
    (hm : ∀ c > (0:ℝ), aperturePressureSteps.matches (S c)) (hα : alpha F < 0.0001) :
    let E := apertureFamily S hm hα
    ∃ n : ℕ, ∀ s : Schedule, n ≤ s.floor → E.Margins s ∧
      (∀ᶠ R in atTop, ∀ hR : 0 < R, ∀ l, QG.Canonical.BH.valid s l → active R l.1 →
        Covered E R (countingCover R hR) l) ∧
      ∃ b : Travel E s,
        (∀ l, QG.Canonical.BH.valid s l → ∃ y : Optics b l, lossless y) ∧
        (∀ j ≥ s.floor, ∀ c ∈ massRange j, ∀ y ∈ Icc (0:ℝ) 200,
          b.density c y ∈ Ioo (0.97:ℝ) 1.01) ∧
        ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ c ∈ massRange j, ∀ y ∈ Icc (0:ℝ) 200,
          |b.density c y ^ 3 - (1 - 3*alpha F*y)| ≤ ε := by
  intro E
  obtain ⟨n, hn⟩ := apertureFamily_margins S hm hα
  obtain ⟨m, ht⟩ := aperture_travel_timing E
  refine ⟨max n m, fun s hs => ?_⟩
  have hmar := hn s ((le_max_left _ _).trans hs)
  obtain ⟨b, hb, hy⟩ := ht s ((le_max_right _ _).trans hs)
  refine ⟨hmar, ?_, b, hy, hb, fun _ hε => travel_cube_limit b hε⟩
  exact (aperture_eventually_covered E s hmar).mono fun R h hR => h (countingCover R hR)

end QG.Scalar.Barriers
