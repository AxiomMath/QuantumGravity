import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureDesign
import QG.Scalar.BlackHoles.Barriers.RadialWaves.CalibratedProfile

/-! The dyadic reference and the measured stages use the very same
static inputs. The remaining supplier is the absolute stress calculation
for each of the constructed tapers, with the prescribed pressure switches. -/

noncomputable section
open Filter Set QG.ScalarModel.Null QG.ScalarModel.BH
open QG.Canonical.Aperture (Family)
open QG.Canonical.MaterialDomain (Controls)
open QG.Canonical.BH.Late (exhausts)
open scoped Topology

namespace QG.Scalar.Barriers

variable {F : Barrier}

/-- The numerical input here is only the coarse upper threshold
for the stationary rate. -/
theorem apertureDesign_rate (hα : alpha F < 0.0001) :
    ∃ u > (0:ℝ), ∀ᶠ c in atTop,
      statRate (apertureDesign F c) ∈ Ioo u 0.0001 ∧
        discrepancy (apertureDesign F c) (0.0001 * statRate (apertureDesign F c)) :=
  aperture_rate_margin F hα (apertureDesign_accuracy F).1 (apertureDesign_accuracy F).2

variable (S : ∀ c, Static (apertureDesign F c))

def apertureExhaustion (hα : alpha F < 0.0001) : Exhaustion F where
  design j := apertureDesign F (r j)
  static j := S (r j)
  exhaustion := apertureDesign_dyadic F
  rate := by
    have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    obtain ⟨u, hu, he⟩ := apertureDesign_rate hα
    exact ⟨u, hu, hr.eventually he⟩
  accuracy := by
    have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    obtain ⟨hs, hd⟩ := apertureDesign_accuracy F
    exact ⟨hs.comp hr, fun ε hε => hr.eventually (hd ε hε)⟩

def apertureFamily (hm : ∀ c > (0:ℝ), aperturePressureSteps.matches (S c))
    (hα : alpha F < 0.0001) : Family F where
  design := apertureDesign F
  static := S
  pressureSteps := aperturePressureSteps
  pressureStepsMatch := hm
  profile := apertureProfile
  cutoff := apertureProfile_cutoff
  fixedProfile c _ x hx := apertureFade_fixedProfile
    (lt_trans (by norm_num : (0:ℝ) < 12) (apertureRadius_gt (apertureReady F) c)) hx
  reference := apertureExhaustion S hα
  referenceMatch _ := ⟨rfl,rfl⟩
  edge := apertureEdge
  flatEdge := aperture_flatEdge
  frequency := by
    intro c hc k
    rw [(apertureDesign_frequency F hc).1, (apertureDesign_frequency F hc).2]
    exact aperture_frequency c k
  smooth := apertureDesign_smooth F
  exhaustion := ⟨apertureDesign_recedes F, apertureTurn_exhaustion⟩
  taper := apertureRadius_mono _
  stages := apertureStages F
  removeTaper := apertureDesign_remove F
  rate := apertureDesign_rate hα
  accuracy := apertureDesign_accuracy F

/-- The lower dyadic floor may be fixed before choosing the schedule.
The static pressure input supplies both the dyadic and continuous family. -/
theorem apertureFamily_margins (hm : ∀ c > (0:ℝ), aperturePressureSteps.matches (S c))
    (hα : alpha F < 0.0001) :
    ∃ n : ℕ, ∀ s : Schedule, n ≤ s.floor → (apertureFamily S hm hα).Margins s := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 (apertureDesign_margins F)
  exact ⟨n, fun _ h j hj => hn j (h.trans hj)⟩

theorem apertureFamily_profiles (hm : ∀ c > (0:ℝ), aperturePressureSteps.matches (S c))
    (hF : powerBound F) (material : ℝ → Controls) :
    let E := apertureFamily S hm (by linarith only [hF.2.2])
    let p := calibratedProfile E lateStage material
    exhausts E p ∧
      (∀ R, (p R).material = material R ∧ (p R).β = aperturePressureSteps.inner) ∧
      Tendsto (fun R => maskedPower F (p R).mask) atTop (𝓝 (alpha F)) ∧
      Tendsto (fun R => maskedEntropy F (p R).mask) atTop (𝓝 (sigmaRate F)) := by
  intro E p
  have h := (calibratedProfile_fixed E lateStage_tendsto material).1
  exact ⟨h, fun _ => ⟨rfl,rfl⟩, tendsto_late_profile_rates h⟩

end QG.Scalar.Barriers
