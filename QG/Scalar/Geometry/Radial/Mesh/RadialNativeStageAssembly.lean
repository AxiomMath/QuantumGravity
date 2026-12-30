import QG.Scalar.Geometry.Radial.Mesh.RadialNativeMeshReality
import QG.Scalar.Geometry.Radial.Mesh.RadialNativeMeshRotation
import QG.Scalar.Geometry.Radial.Mesh.RadialCommonStageCalibration

/-! Independent installation of the exact Cartesian matrix and transfer of
the original fraction on the translated germs used by its integral. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry
open ScalarModel ScalarModel.BH Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol

open private scalarTube scalarLocalSymbol scalarLocalSymbol_congr scalarLocalSymbol_eq
  from QG.Scalar.Geometry.Radial.Mesh.RadialMeshScalarCalibration

/-- Install the full native scalar and Cartesian TT matrix. The original
probes, cutoff, tube, solve, conformal profile and local symbol are used. -/
def nativeRadialPhysicalStage {s : Schedule} {j : ℕ} (S : Stage s j) : Stage s j :=
  let C := nativeRadialMeshSpeciesCoordinates s j
  { S with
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
      funext a
      rcases a with a | ⟨⟩ <;> simp [scalar, realMate]
    rotations := fun U _ hz => .of_forall fun k =>
      congrFun (nativeRadialPhysicalProject_pullScalar s j U hz) k }

/-- All translated inputs use the exact native projection. -/
theorem nativeRadialPhysicalStage_project {s : Schedule} {j : ℕ} (S : Stage s j) :
    (nativeRadialPhysicalStage S).project = nativeRadialPhysicalProject s j := rfl

/-- Stage validity depends on the radial construction and the local symbol. -/
theorem nativeRadialPhysicalStage_valid {s : Schedule} {j : ℕ} (S : Stage s j) :
    (nativeRadialPhysicalStage S).valid = S.valid := rfl

/-- Use the scalar extension of the original tube and local symbol with the
independently installed native matrix. -/
def nativeRadialScalarStage {s : Schedule} {j : ℕ} (S : Stage s j) : Stage s j :=
  { nativeRadialPhysicalStage S with
    tube := scalarTube S
    localSymbol := scalarLocalSymbol S }

theorem nativeRadialScalarStage_project {s : Schedule} {j : ℕ} (S : Stage s j) :
    (nativeRadialScalarStage S).project = nativeRadialPhysicalProject s j := rfl

theorem nativeRadialScalarStage_valid {s : Schedule} {j : ℕ} (S : Stage s j)
    (hS : S.valid) : (nativeRadialScalarStage S).valid :=
  installNativeRadialScalarMesh_valid (nativeRadialPhysicalStage S) (fun _ _ => rfl) hS

/-- Exact scalar agreement on the translates of one germ suffices to
transfer that germ's fitted reading and tube condition to the native stage. -/
theorem nativeRadialScalarStage_onTube_fitted {s : Schedule} {j : ℕ} (S : Stage s j)
    (hS : S.valid) {z : Amp} (hTube : S.onTube z)
    (hSame : ∀ y, scalar (nativeRadialPhysicalProject s j (DS.translate y z)) =
      scalar (S.project (DS.translate y z))) :
    (nativeRadialScalarStage S).onTube z ∧ (nativeRadialScalarStage S).fitted z = S.fitted z := by
  let T := nativeRadialScalarStage S
  have hProj (y : Space3) : scalar (T.project (DS.translate y z)) =
      scalar (S.project (DS.translate y z)) := hSame y
  have hPow (y : Space3) : probePower S.probe (T.project (DS.translate y z)) =
      probePower S.probe (S.project (DS.translate y z)) := by simp only [probePower, hProj]
  have hLocal (y : Space3) : T.localSymbol (T.project (DS.translate y z)) =
      S.localSymbol (S.project (DS.translate y z)) := by
    change scalarLocalSymbol S (T.project (DS.translate y z)) = _
    rw [scalarLocalSymbol_congr S (hProj y)]
    by_cases hy : S.edge < probePower S.probe (S.project (DS.translate y z))
    · exact scalarLocalSymbol_eq S hS (hTube.2.1 y hy)
    · rw [scalarLocalSymbol, ite_eq_left (le_of_not_gt hy), hS.1 _ (le_of_not_gt hy)]
  have hIntegrand : (fun y => probePower T.probe (DS.translate y z) ^ 2 *
      T.localSymbol (T.project (DS.translate y z))) =
      fun y => probePower S.probe (DS.translate y z) ^ 2 * S.localSymbol (S.project (DS.translate y z)) := by
    funext y
    change probePower S.probe (DS.translate y z) ^ 2 * T.localSymbol (T.project (DS.translate y z)) = _
    rw [hLocal]
  change T.onTube z ∧ T.fitted z = S.fitted z
  refine ⟨⟨⟨z, hTube.1, rfl⟩, fun y hy => ?_, ?_⟩, ?_⟩
  · change S.edge < probePower S.probe (T.project (DS.translate y z)) at hy
    rw [hPow] at hy
    exact ⟨S.project (DS.translate y z), hTube.2.1 y hy, (hProj y).symm⟩
  · rw [hIntegrand]
    exact hTube.2.2
  · unfold Stage.fitted
    rw [hIntegrand]

/-- Assemble the native stage on the original schedule, with the exact
existing fraction and count guard on the original tested annular germs.
The exact comparison is required on the translates entering those germs'
integrals. Strong convergence follows from the native matrix. -/
theorem nativeRadialScalarStage_fractionCalibrationWitness
    {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ} (d : Canonical.BH.HighClock x f J)
    (b : Fits) (centres : ℝ → Set Amp) (S : ∀ j, Stage d.s j)
    (hS : FractionCalibrationWitness d b centres S)
    (hSame : ∀ n (v : Fin n → Amp), (∀ i, Annular (v i)) →
      ∀ᶠ R in atTop, ∀ y ∈ centres R, ∀ j ≥ d.s.floor, active R j →
        ∀ᶠ p : Fin n → ℝ in 𝓝 0,
          let z := native R j (y + ∑ i, p i • toEnergy units (v i))
          ∀ a, scalar (nativeRadialPhysicalProject d.s j (DS.translate a z)) =
            scalar ((S j).project (DS.translate a z))) :
    FractionCalibrationWitness d b centres (fun j => nativeRadialScalarStage (S j)) := by
  refine commonNativeStage_fractionCalibrationWitness d b centres _
    (fun j hj => nativeRadialScalarStage_valid _ (hS.1 j hj)) (j₀ := 0)
    (fun _ _ _ _ => rfl) (fun n v hv => ?_)
  filter_upwards [hS.2.2 n v hv, hSame n v hv] with R hGerms hCompare
  intro y hy j hj hA
  obtain ⟨η, hη, hp⟩ := hGerms y hy j hj hA
  refine ⟨η, hη, ?_⟩
  filter_upwards [hp, hCompare y hy j hj hA] with p h hP
  dsimp only at h hP ⊢
  have hF := nativeRadialScalarStage_onTube_fitted (S j) (hS.1 j hj) h.1 hP
  exact ⟨hF.1, h.2.1.trans hF.2.symm, h.2.2⟩

end QG.Scalar.Geometry
