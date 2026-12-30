import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureFade
import QG.Scalar.Geometry.Radial.Mesh.RadialNativePlacedTube
import QG.Scalar.Geometry.Radial.Mesh.RadialNativeStageAssembly
import QG.Scalar.Geometry.Radial.Mesh.RadialStageInstall

/-! The common native stage template for the registered fraction selection. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Boson
open QG.Canonical.BH.FractionSymbol
open QG.Scalar.Barriers QG.Scalar.Geometry

namespace QG.Scalar.Integration

private def registeredNativeStageWithMargin {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (s : Schedule) (j : ℕ) :
    { S : Stage s j // ∀ L ∈ Icc (1 / 4 : ℝ) 4,
      4 * S.edge ≤ probePower S.probe
        (L • dilate L (toAmp units ((a.ref false).evolution.y ((a.ref false).evolution.launch 8)))) } := by
  let A := (a.ref false).evolution
  let date := A.launch 8
  have selection := continuation_select_native_probes A date
  let n := Classical.choose selection
  have probes := Classical.choose_spec selection
  let p : Fin n → Amp := Classical.choose probes
  have edge := Classical.choose_spec probes
  let e : ℝ := Classical.choose edge
  have he := Classical.choose_spec edge
  have hBand : 0 < s.band j := (s.slow s.band (by simp)).2.2 j
  have hTaperStep : s.band j / 2 < s.band j := by linarith
  let cut := apertureStep e (2 * e)
  let taper (h : ℝ) := 1 - apertureStep (s.band j / 2) (s.band j) h
  let C := nativeRadialMeshSpeciesCoordinates s j
  let solve (q : Amp) := A.solve date (toEnergy units q)
  let conformal (q : Amp) := radialFourthRoot (solve q)
  refine ⟨{
    count := n
    probe := p
    probes := fun i => ⟨(he.2.1 i).1, (he.2.1 i).2.1⟩
    radial := fun i => (he.2.1 i).2.2
    centredPower := fun _ hz y => radial_probes_centredPower p (fun i => (he.2.1 i).2.2) hz y
    edge := e
    edgePositive := he.1
    cutoff := cut
    cutoffStep := apertureStep_spec (by linarith [he.1])
    taper := taper
    taperStep := by simpa only [taper, sub_sub_cancel] using apertureStep_spec hTaperStep
    modes := C.modes
    mesh := radialMeshGram C.coordinate
    symmetric := radialMeshGram_hermitian C.coordinate
    modesBand := nativeRadialMeshSpeciesCoordinates_band s j
    normControl := fun _ hz => nativeRadialMeshCoordinate_normControl C hz
    projectScalar := nativeRadialMeshSpeciesCoordinates_projectScalar s j
    reality := fun z hz => .of_forall fun k => by
      change scalar (nativeRadialPhysicalProject s j (realMate z)) k =
        realMate (scalar (nativeRadialPhysicalProject s j z)) k
      rw [nativeRadialPhysicalProject_mate s j hz]
      funext i
      rcases i with i | ⟨⟩ <;> simp [scalar, realMate]
    rotations := fun U _ hz => .of_forall fun k =>
      congrFun (nativeRadialPhysicalProject_pullScalar s j U hz) k
    tube := nativePlacedScalarTube A date 1 (s.band j)⁻¹
    solve := solve
    conformal := conformal
    localSymbol := fun z =>
      let power := probePower p z
      let q := spherical (weightedAmp (DS.translate (-centre p cut z) z) fun k => taper ‖k‖)
      let ψ := conformal q
      cut power / power ^ 2 *
        ((1 - areaMass q (solve q) ψ (sSup (sixSphere ψ)) / mass ψ) / normalization p cut z)
  }, he.2.2⟩

/-- Use the false branch at launch eight to choose the common probe edge,
with the physical mesh and frequency taper of the stage in the given schedule. -/
def registeredNativeStage {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (s : Schedule) (j : ℕ) : Stage s j :=
  (registeredNativeStageWithMargin a s j).1

theorem registeredNativeStage_probeMargin {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (s : Schedule) (j : ℕ) :
    let A := (a.ref false).evolution
    let S := registeredNativeStage a s j
    ∀ L ∈ Icc (1 / 4 : ℝ) 4,
      4 * S.edge ≤ probePower S.probe (L • dilate L (toAmp units (A.y (A.launch 8)))) :=
  (registeredNativeStageWithMargin a s j).2

theorem registeredNativeStage_project {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (s : Schedule) (j : ℕ) :
    (registeredNativeStage a s j).project = nativeRadialPhysicalProject s j := rfl

theorem registeredNativeStage_taper {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (s : Schedule) (j : ℕ) :
    (registeredNativeStage a s j).taper =
      fun h => 1 - apertureStep (s.band j / 2) (s.band j) h := rfl

theorem registeredNativeStage_localSymbol {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (s : Schedule) (j : ℕ) (z : Amp) :
    let S := registeredNativeStage a s j
    let p := probePower S.probe z
    S.localSymbol z = S.cutoff p / p ^ 2 * (S.six z / normalization S.probe S.cutoff z) := rfl

end QG.Scalar.Integration
