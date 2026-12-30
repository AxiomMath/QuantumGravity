import QG.Scalar.Geometry.Radial.Evolution.RadialOuterSphere
import QG.Scalar.Geometry.Radial.Mesh.RadialStageInstall

/-! The regular radial solve supplies the outer-root conditions in stage
validity as soon as its ADM mass has a uniform positive lower bound. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical.BH.FractionSymbol

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The stage uses its native recentered, tapered datum and the selected
continuation solve. The same lower margin controls the ADM mass, probe
normalization and radial transversality after taking its minimum with one half. -/
theorem installStageRadialSymbol_eventually_valid_of_adm_margin {s : Schedule}
    (S : ∀ j, Stage s j) (A : QG.Canonical.BH.Continuation g J) (date : Amp → ℝ)
    (hSolve : ∀ᶠ j in atTop, ∀ z ∈ (S j).tube,
      let T := installStageRadialSolve (S j) A date
      let q := T.radialData z
      regularSolve q (T.solve q) (T.conformal q))
    (hMargins : ∀ᶠ j in atTop, ∃ lower > (0:ℝ), ∃ H > (0:ℝ), ∀ z ∈ (S j).tube,
      let T := installStageRadialSolve (S j) A date
      let ψ := T.conformal (T.radialData z)
      (Function.support (weight T.probe T.cutoff z) ⊆ Metric.closedBall (0 : Space3) H) ∧
      Integrable (weight T.probe T.cutoff z) ∧
      Integrable (fun y => weight T.probe T.cutoff z y • y) ∧
      lower ≤ normalization T.probe T.cutoff z ∧ lower ≤ QG.Canonical.BH.FractionSymbol.mass ψ) :
    ∀ᶠ j in atTop, (installStageRadialSymbol (S j) A date).valid := by
  apply installStageRadialSymbol_eventually_valid S A date hSolve
  filter_upwards [hSolve, hMargins] with j hs hm
  obtain ⟨lower, hl, H, hH, hp⟩ := hm
  refine ⟨min lower (1/2), lt_min hl (by norm_num), H, hH, fun z hz => ?_⟩
  obtain ⟨hSupport, hInt, hMoment, hNorm, hMass⟩ := hp z hz
  obtain ⟨hRoot, hDeriv⟩ := regularSolve_outerSixSphere (hs z hz) (hl.trans_le hMass)
  exact ⟨hSupport, hInt, hMoment, (min_le_left _ _).trans hNorm,
    (min_le_left _ _).trans hMass, hRoot, (min_le_right _ _).trans hDeriv⟩


end QG.Scalar.Geometry
