import QG.Scalar.BlackHoles.Records.Release.ReleasedOpticalTravelPath
import QG.Scalar.BlackHoles.Records.Release.ReleasedOpticalTravelBounds
import QG.Scalar.BlackHoles.Records.Release.ReleasedTrainOpticalInputs

/-! Pull the explicit optical law through the original release redating.
The installed optical equations remain premises on the common witness. -/

noncomputable section

open MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.ScalarModel.Null
open QG.Boson QG.Oscillator QG.Witness QG.Recognition
open QG.Canonical.ReleasedColumn QG.Canonical.BH.Driven QG.Canonical.OldPrompt
open QG.Canonical.Aperture (massRange)
open QG.Scalar.Barriers

namespace QG.Scalar.Records

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System field f J F}
variable {R : ℝ}

private def redatedValidTag (z : releaseWorkingChart B R) : ApertureValidTag B.clock.s :=
  ⟨(redatedReleaseLabel R z.1).1, z.2.1⟩

private theorem redatedValidTag_measurable : Measurable (redatedValidTag (B := B) (R := R)) := by
  have h : Measurable (fun z : ReleaseIndex => (redatedReleaseLabel R z).1) := by
    change Measurable (fun z : ReleaseIndex => atAge z.1 (loadTime R) z.2.1 z.2.2)
    unfold atAge BH.total
    fun_prop
  exact (h.comp measurable_subtype_coe).subtype_mk

private def redatedOpticalChart (p : releaseWorkingChart B R × ℝ) :
    (ApertureValidTag B.clock.s × ℝ) × ℝ :=
  ((redatedValidTag p.1, p.1.1.2.1 / M (redatedValidTag p.1).1), p.2)

private theorem redatedOpticalChart_measurable :
    Measurable (redatedOpticalChart (B := B) (R := R)) := by
  have hAge : Measurable (fun z : releaseWorkingChart B R => z.1.2.1) :=
    measurable_snd.fst.comp measurable_subtype_coe
  have hTag := redatedValidTag_measurable (B := B) (R := R)
  have hMass := (apertureValidTag_mass_measurable B.clock.s).comp hTag
  exact ((hTag.prodMk (hAge.div hMass)).comp measurable_fst).prodMk measurable_snd

/-- The explicit windows on the actual installed optical family give
both Borel coefficient premises on the redated working chart. -/
theorem releaseOpticalCoefficients_measurable_of_installed_explicit
    (I : QG.Canonical.BH.Inputs B)
    (hReady : ∀ j ≥ B.clock.s.floor, ∀ e ∈ massRange j,
      statRate (B.designs.design e) ∈ Ioo (0 : ℝ) 0.0001 ∧
      discrepancy (B.designs.design e) (0.0001 * statRate (B.designs.design e)))
    (hWindows : ∀ (l : Tag) (hl : QG.Canonical.BH.valid B.clock.s l), (I.released.optical l hl).shut = apertureShut l ∧
      (I.released.optical l hl).stage = apertureStage l ∧
      (I.released.optical l hl).η = apertureStep 1 2) :
    Measurable (Function.uncurry (releaseOpticalCoordinate (R := R) I)) ∧
    Measurable (Function.uncurry (releaseOpticalAttenuation (R := R) I)) := by
  let y (l : ApertureValidTag B.clock.s) : QG.Canonical.Aperture.Optics B.travel l.1 :=
    I.released.optical l.1 l.2
  have hBound (j : ℕ) (hj : B.clock.s.floor ≤ j) (e : ℝ) (he : e ∈ massRange j) :
      ∀ t ∈ Icc (0 : ℝ) 200, B.travel.density e t ∈ Ioo (0.97 : ℝ) 1.01 :=
    apertureTravel_density_mem_of_rate_ready B.travel hj he (hReady j hj e he).1 (hReady j hj e he).2
  have hRate := apertureTravel_weightedRate_measurable B.travel hReady
    (fun j hj e he t ht => Ioo_subset_Icc_self (hBound j hj e he t ht))
  have hChart := redatedOpticalChart_measurable (B := B) (R := R)
  have hCoord := apertureCoordinate_measurable_of_explicit (b := B.travel) y hRate
    (fun l => (hWindows l.1 l.2).1) (fun l => (hWindows l.1 l.2).2.2)
  have hAtten := apertureAttenuation_measurable_of_explicit (b := B.travel) y hRate hBound
    (fun l => (hWindows l.1 l.2).2.1) (fun l => (hWindows l.1 l.2).2.2)
  constructor
  · convert (hCoord.comp hChart) using 1
    funext p
    rfl
  · convert (hAtten.comp hChart) using 1
    funext p
    rfl

/-- The literal redated travelling amplitude is Borel in momentum
Lebesgue L² when the common witness installs the explicit optical laws. -/
theorem releaseWorkingAmplitude_measurable_of_installed_explicit
    (I : QG.Canonical.BH.Inputs B) (hR : 0 < R)
    (hReady : ∀ j ≥ B.clock.s.floor, ∀ e ∈ massRange j,
      statRate (B.designs.design e) ∈ Ioo (0 : ℝ) 0.0001 ∧
      discrepancy (B.designs.design e) (0.0001 * statRate (B.designs.design e)))
    (hWindows : ∀ (l : Tag) (hl : QG.Canonical.BH.valid B.clock.s l),
      (I.released.optical l hl).shut = apertureShut l ∧
      (I.released.optical l hl).stage = apertureStage l ∧
      (I.released.optical l hl).η = apertureStep 1 2) :
    @Measurable ReleaseIndex RealFrameAmbient _ (borel _) (fun z => ampLp (releaseWorkingAmplitude I hR z)) := by
  obtain ⟨hCoord, hAtten⟩ := releaseOpticalCoefficients_measurable_of_installed_explicit (R := R)
    I hReady hWindows
  exact releaseWorkingAmplitude_measurable_of_optical_coordinates I hR hCoord hAtten

end QG.Scalar.Records
