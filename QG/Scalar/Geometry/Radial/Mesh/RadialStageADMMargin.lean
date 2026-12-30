import QG.Scalar.Geometry.Radial.Mesh.RadialStageRoot
import QG.Scalar.Geometry.Radial.Evolution.RadialADMPhysicalFloor

/-! Stage validity from the selected stationary chart, the actual placed
input error, and the probe margins. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical.BH.FractionSymbol

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The selected regular radial solve, ADM floor and transverse outer
sphere follow on the same native stage tube. The hypotheses concern its
placed inputs and the native probe weight. -/
theorem installStageRadialSymbol_eventually_valid_of_probe_margins {s : Schedule}
    (S : ∀ j, Stage s j) (A : QG.Canonical.BH.Continuation g J)
    (date : Amp → ℝ) {K : Set ℝ} (hK : IsCompact K)
    (hAmp : ∀ᶠ j in atTop, ∀ z ∈ (S j).tube, Amplitude z)
    (hCover : ∀ d > 0, ∀ᶠ j in atTop, ∀ z ∈ (S j).tube,
      let q := (S j).radialData z
      let u := toEnergy units q
      date q ∈ K ∧ xNorm 6 (u - A.y (date q)) < d ∧
      ∀ x x' : Space3, ‖x‖ = ‖x'‖ → (A.solve (date q) u).1.1 x = (A.solve (date q) u).1.1 x')
    (hProbe : ∀ᶠ j in atTop, ∃ lower > (0:ℝ), ∃ H > (0:ℝ), ∀ z ∈ (S j).tube,
      let T := S j
      (Function.support (weight T.probe T.cutoff z) ⊆ Metric.closedBall (0 : Space3) H) ∧
      Integrable (weight T.probe T.cutoff z) ∧
      Integrable (fun y => weight T.probe T.cutoff z y • y) ∧
      lower ≤ normalization T.probe T.cutoff z) :
    ∀ᶠ j in atTop, (installStageRadialSymbol (S j) A date).valid := by
  have hSolve := installStageRadialSolve_eventually_amplitude_tubes A hK S date hAmp hCover
  obtain ⟨d, hd, m, hm, hAdm⟩ := continuation_radial_adm_margin A hK
  apply installStageRadialSymbol_eventually_valid_of_adm_margin S A date hSolve
  filter_upwards [hProbe, hCover d hd, hSolve] with j hp hc hs
  obtain ⟨lower, hl, H, hH, h⟩ := hp
  refine ⟨min lower m, lt_min hl hm, H, hH, fun z hz => ?_⟩
  obtain ⟨hSupport, hInt, hMoment, hNorm⟩ := h z hz
  let T := installStageRadialSolve (S j) A date
  let q := T.radialData z
  have hDate : date q ∈ K := (hc z hz).1
  have hNear : xNorm 6 (toEnergy units q - A.y (date q)) < d := (hc z hz).2.1
  have hMass := hAdm (date q) hDate q (T.conformal q) hNear (hs z hz)
  exact ⟨hSupport, hInt, hMoment, (min_le_left _ _).trans hNorm, (min_le_right _ _).trans hMass⟩


end QG.Scalar.Geometry
