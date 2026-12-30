import QG.Scalar.Scattering.AnnularFrames.CellAnnularSourceMatching
import QG.Scalar.Scattering.UpperClock.Operators.CellReferenceData

/-! Source and reference data available before the annular image and
exchange are constructed. -/

noncomputable section
open Set Filter MeasureTheory

namespace QG.Scalar.Scattering.AnnularFrame

open ScalarModel Canonical Canonical.CellFrame Canonical.LogMass Canonical.RadialDelay

/-- The input to a physical annular frame consists of the existing source
projection and columns, the annular profile, and the independent reference. -/
structure FrameSourceData {c : Constants} (x : Realized c) (M : UpperMesh) (X : Op x.H) where
  massFloor : ℝ
  high : ℝ
  massAboveThreshold : M.B < massFloor
  highAboveThreshold : M.B < high
  profile : AnnularProfile
  starts : (2 : ℝ)^(profile.firstLayer + 1) ≤ high
  Qa : Op x.H
  sourceProjection : IsProjection Qa
  subprojection : X * Qa = Qa ∧ Qa * X = Qa
  sourceMass : massCut x massFloor * Qa = Qa
  sourceHigh : upperCut x high * Qa = Qa
  sourceCount : ∀ j, countCut x M j * (cellProjection x M j * Qa) = cellProjection x M j * Qa
  sourceEquivariant : spatiallyEquivariant x Qa
  sourceFrame : FibreFrame c M
  sourceFibres : sourceFrame.projects x Qa
  sourceCells : ∀ j, Commute Qa (cellProjection x M j)
  sourceDecay : decaysOnFree x Qa
  pair : PhysicalReferenceData x M massFloor high

namespace FrameSourceData

variable {c : Constants} {x : Realized c} {M : UpperMesh} {X : Op x.H}

/-- Recover the source input of an already assembled frame. -/
def ofFrame (F : Data x M X) : FrameSourceData x M X where
  massFloor := F.massFloor
  high := F.high
  massAboveThreshold := F.massAboveThreshold
  highAboveThreshold := F.highAboveThreshold
  profile := F.injection.profile
  starts := F.injection.starts
  Qa := F.Qa
  sourceProjection := F.sourceProjection
  subprojection := F.subprojection
  sourceMass := F.sourceMass
  sourceHigh := F.sourceHigh
  sourceCount := F.sourceCount
  sourceEquivariant := F.sourceEquivariant
  sourceFrame := F.sourceFrame
  sourceFibres := F.sourceFibres
  sourceCells := fun j => (F.cells j).1
  sourceDecay := F.sourceDecay
  pair :=
    { reference := F.reference
      Pb := F.Pb
      pairProjection := F.pairProjection
      pairCount := F.pairCount
      pairAboveThreshold := F.pairAboveThreshold
      pairEquivariant := F.pairEquivariant
      pairContains := F.pairContains
      pairFibres := F.pairFibres
      cells := fun j => (F.cells j).2.2.1
      pairDecay := F.pairDecay }

/-- A supplied frame can still be used wherever the construction needs
just the input columns and the independent reference. -/
instance suppliedFrameSource : Coe (Data x M X) (FrameSourceData x M X) :=
  ⟨ofFrame⟩

variable (F : FrameSourceData x M X)

theorem mass_pos : 0 < F.massFloor :=
  M.low.trans F.massAboveThreshold

/-- The physical injection determined by the prescribed source profile. -/
def physicalSourceInjection (ϑ : Cutoff) : Injection x F.massFloor F.high :=
  physicalAnnularInjection x ϑ F.mass_pos F.high F.profile 1
    (annularProfile_abs_le_one F.profile) F.starts

theorem ofFrame_physicalSourceInjection (A : Data x M X) (ϑ : Cutoff) :
    (ofFrame A).physicalSourceInjection ϑ = AnnularFrame.physicalSourceInjection A ϑ := rfl

/-- The free upper cells resolve the source because it lies above the high
threshold and reduces every free cell. -/
theorem source_hasSum_cells (v : x.H.E) :
    HasSum (fun j => F.Qa (cellProjection x M j v)) (F.Qa v) := by
  let E := Ici (c.mass * M.B)
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hsub : highEvent (c := c) F.high ⊆ E := by
    intro e he
    change c.mass * M.B ≤ e
    have h : M.B * c.mass ≤ e := (le_div_iff₀ hm).mp (F.highAboveThreshold.le.trans he)
    simpa only [mul_comm c.mass] using h
  have hOp : x.F.energy.P E * upperCut x F.high = upperCut x F.high := by
    change x.F.energy.P E * x.F.energy.P (highEvent (c := c) F.high) = _
    rw [← x.F.energy.inter _ _ measurableSet_Ici (highEvent_measurable (c := c) F.high),
      inter_eq_right.mpr hsub]
    rfl
  have hhigh : upperCut x F.high (F.Qa v) = F.Qa v := DFunLike.congr_fun F.sourceHigh v
  have hfixed : x.F.energy.P E (F.Qa v) = F.Qa v :=
    (congrArg (x.F.energy.P E) hhigh.symm).trans ((DFunLike.congr_fun hOp (F.Qa v)).trans hhigh)
  have hsum := x.F.energy.add (UpperClock.cellEvent c M) (UpperClock.cellEvent_measurable c M)
    (UpperClock.cellEvent_pairwiseDisjoint c M) (F.Qa v)
  rw [UpperClock.iUnion_cellEvent c M, hfixed] at hsum
  exact hsum.congr_fun fun j => DFunLike.congr_fun (F.sourceCells j).eq v

end FrameSourceData
end QG.Scalar.Scattering.AnnularFrame
