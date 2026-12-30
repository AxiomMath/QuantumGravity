import QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalActiveFrame
import QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedPolynomialProjection

/-! The physical annular frame for an exact fitted polynomial source projection. -/

noncomputable section

namespace QG.Scalar.Scattering.AnnularFrame

open ScalarModel Canonical Canonical.CellFrame Canonical.LogMass Canonical.RadialDelay

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}
  {d : Design c M} {V : CellReserve.Data x M ϑ} (F : UpperClock.Fit d V)
  {massFloor high : ℝ} (hm : M.B < massFloor) (hh : M.B < high)
  (profile : AnnularProfile) (starts : (2 : ℝ) ^ (profile.firstLayer + 1) ≤ high)
  (D : ℕ → ℕ)

/-- The fitted polynomial source and the independent physical reference
supply all fields needed before constructing the annular image. -/
def fittedFrameSourceData : FrameSourceData x M F.X := by
  let tests := fittedPolynomialTests (x := x) D
  have hfixed := fittedSourceProjection_fixed F massFloor high tests
  refine
    { massFloor := massFloor
      high := high
      massAboveThreshold := hm
      highAboveThreshold := hh
      profile := profile
      starts := starts
      Qa := fittedPolynomialProjection F massFloor high D
      sourceProjection := fittedSourceProjection_isProjection F massFloor high tests
      subprojection := ⟨hfixed.1, hfixed.2.1⟩
      sourceMass := hfixed.2.2.1
      sourceHigh := hfixed.2.2.2
      sourceCount := fittedSourceProjection_count F massFloor high tests
      sourceEquivariant := fittedPolynomialProjection_equivariant F massFloor high D
      sourceFrame := fittedSourceFrame F massFloor high tests
      sourceFibres := fittedSourceFrame_projects F massFloor high tests
      sourceCells := ?_
      sourceDecay := fittedSourceProjection_decays F massFloor high hh.le tests
      pair := physicalReferenceData x M hm hh }
  intro j
  exact (fittedSourceProjection_cell F massFloor high tests j).2.trans
    (fittedSourceProjection_cell F massFloor high tests j).1.symm

/-- Assemble the physical annular image, swap and active Cartesian columns
on the fitted polynomial source. -/
def fittedPhysicalFrame : Data x M F.X :=
  physicalFrameFromSource (fittedFrameSourceData F hm hh profile starts D) ϑ

theorem fittedPhysicalFrame_Qa :
    (fittedPhysicalFrame F hm hh profile starts D).Qa =
      fittedPolynomialProjection F massFloor high D := rfl

theorem fittedPhysicalFrame_sourceMatch :
    let G := fittedPhysicalFrame F hm hh profile starts D
    G.Jw * G.Qa = (physicalSourceInjection G ϑ).map * G.Qa :=
  physicalFrame_sourceMatch _ _ _ _

end QG.Scalar.Scattering.AnnularFrame
