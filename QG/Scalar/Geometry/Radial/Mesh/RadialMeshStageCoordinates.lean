import QG.Scalar.Geometry.Radial.Mesh.RadialMeshSpecies
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshInstalledMoment

/-! A species-separated representative of the coordinate matrix and the retained Stage rows
under a pure coordinate change. -/

noncomputable section
open MeasureTheory
open scoped Classical ComplexConjugate Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical.BH.FractionSymbol

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 2048

/-- Scalar and TT modes are put into separate orthonormal coordinate blocks. The operator
uses the original columns. -/
def nativeRadialMeshSpeciesCoordinates (s : Schedule) (j : ℕ) :=
  radialMeshSpeciesCoordinates (nativeRadialMeshScalarCoordinates s j)
    (radialMeshCoordinatesOfContinuous (nativeRadialMeshTTMode (s := s) (j := j))
      nativeRadialMeshTTMode_amplitude nativeRadialMeshTTMode_continuous)
    (fun q k i => by simp [RadialMeshWindows.mode, radialMeshWindowMode, sc])
    nativeRadialMeshTTMode_scalar

theorem nativeRadialMeshSpeciesCoordinates_projectScalar (s : Schedule) (j : ℕ) (z : Amp) :
    let C := nativeRadialMeshSpeciesCoordinates s j
    scalar (meshProject C.modes (radialMeshGram C.coordinate) z) =
      scalar (meshProject C.modes (radialMeshGram C.coordinate) (scalar z)) :=
  radialMeshSpecies_projectScalar _ _ _ _ z

theorem nativeRadialMeshSpeciesCoordinates_band (s : Schedule) (j : ℕ)
    (i : Fin (nativeRadialMeshSpeciesCoordinates s j).modes.d) :
    tsupport ((nativeRadialMeshSpeciesCoordinates s j).modes.b i) ⊆
      {k : Space3 | ‖k‖ ≤ 2 * s.band j} := by
  apply (nativeRadialMeshSpeciesCoordinates s j).band
  rintro (q | q) k hk
  · exact nativeRadialMeshWindowMode_zero q hk
  · exact nativeRadialMeshTTMode_zero q hk

private theorem pairAmp_neg_left_all (u z : Amp) :
    pairAmp (-u) z = -pairAmp u z := by
  simp only [pairAmp, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib, integral_neg]

private theorem pairAmp_neg_right_all (u z : Amp) :
    pairAmp u (-z) = -pairAmp u z := by
  simp only [pairAmp, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, integral_neg]

private def negateMeshModes (E : DS.Modes) : DS.Modes where
  d := E.d
  b i := -E.b i
  valid i := amplitude_neg (E.valid i)
  ortho i j := by rw [pairAmp_neg_left_all, pairAmp_neg_right_all, neg_neg, E.ortho]

private theorem meshProject_negateMeshModes (E : DS.Modes)
    (M : Matrix (Fin E.d) (Fin E.d) ℂ) (z : Amp) :
    meshProject (negateMeshModes E) M z = meshProject E M z := by
  simp [meshProject, negateMeshModes, pairAmp_neg_left_all, Matrix.mulVec, dotProduct,
    mul_neg, Finset.sum_neg_distrib]
  rfl

/-- A harmless overall phase of the orthonormal coordinates preserves
the literal mesh operator on every raw amplitude. -/
def stageNegateMeshModes {s : Schedule} {j : ℕ} (S : Stage s j) : Stage s j :=
  { S with
    modes := negateMeshModes S.modes
    mesh := S.mesh
    symmetric := S.symmetric
    modesBand := fun i => by
      change closure (Function.support (-S.modes.b i)) ⊆ _
      have he : Function.support (-S.modes.b i) = Function.support (S.modes.b i) := by
        ext k
        simp
      rw [he]
      exact S.modesBand i
    normControl := fun z hz => by rw [meshProject_negateMeshModes]; exact S.normControl z hz
    projectScalar := fun z => by
      rw [meshProject_negateMeshModes, meshProject_negateMeshModes]
      exact S.projectScalar z
    reality := fun z hz => by simp only [meshProject_negateMeshModes]; exact S.reality z hz
    rotations := fun U z hz => by simp only [meshProject_negateMeshModes]; exact S.rotations U z hz }

theorem stageNegateMeshModes_project {s : Schedule} {j : ℕ} (S : Stage s j) (z : Amp) :
    (stageNegateMeshModes S).project z = S.project z :=
  meshProject_negateMeshModes S.modes S.mesh z

theorem stageNegateMeshModes_valid {s : Schedule} {j : ℕ} (S : Stage s j) :
    (stageNegateMeshModes S).valid = S.valid := rfl

theorem stageNegateMeshModes_onTube {s : Schedule} {j : ℕ} (S : Stage s j) (z : Amp) :
    (stageNegateMeshModes S).onTube z = S.onTube z := by
  unfold Stage.onTube
  simp only [stageNegateMeshModes_project]
  rfl

theorem stageNegateMeshModes_fitted {s : Schedule} {j : ℕ} (S : Stage s j) (z : Amp) :
    (stageNegateMeshModes S).fitted z = S.fitted z := by
  unfold Stage.fitted
  simp only [stageNegateMeshModes_project]
  rfl

/-- Every physical row of Calibrates is unchanged by the phase. The
witness alone therefore cannot prescribe these literal coordinates. -/
theorem stageNegateMeshModes_calibrates {c : Constants} {x : Realized c}
    {f : Factors x} {J : ℝ} (d : Canonical.BH.HighClock x f J) (b : QG.Canonical.BH.Fits) (centres : ℝ → Set Amp)
    (S : ∀ j, Stage d.s j)
    (h₁ : ∀ j ≥ d.s.floor, (S j).valid)
    (h₂ : ∀ z, Amplitude z → Filter.Tendsto (fun j =>
      normAmp (scalar ((S j).project z) - scalar z)) Filter.atTop (𝓝 0))
    (h₃ : ∀ n (v : Fin n → Amp), (∀ i, Annular (v i)) →
      ∀ᶠ R in Filter.atTop, ∀ y ∈ centres R, ∀ j ≥ d.s.floor, active R j →
        ∃ η > (0 : ℝ), ∀ᶠ p : Fin n → ℝ in 𝓝 0,
          let z := QG.Canonical.BH.native R j (y + ∑ i, p i • toEnergy units (v i))
          let u := nativeVector (x := x) j z
          (S j).onTube z ∧ b.fraction j z = (S j).fitted z ∧
          u ∈ x.F.number.root.domain ∧ rawMean x.F.number u ≤
            (r j)^2 * (d.data.windows.counts.edge j - η)) :
    Calibrates d b centres := by
  refine ⟨fun j => stageNegateMeshModes (S j), h₁, ?_, ?_⟩
  · simpa only [stageNegateMeshModes_project] using h₂
  · simpa only [stageNegateMeshModes_onTube, stageNegateMeshModes_fitted] using h₃

theorem stageNegateMeshModes_ne {s : Schedule} {j : ℕ} (S : Stage s j)
    (hd : 0 < S.modes.d) : (stageNegateMeshModes S).modes ≠ S.modes := by
  intro he
  let i : Fin S.modes.d := ⟨0, hd⟩
  have hB : -S.modes.b i = S.modes.b i := by
    have h := congrArg (fun E : DS.Modes => if h : 0 < E.d then E.b ⟨0, h⟩ else 0) he
    simpa [stageNegateMeshModes, negateMeshModes, i, hd] using h
  have hP : pairAmp (S.modes.b i) (S.modes.b i) = -pairAmp (S.modes.b i) (S.modes.b i) :=
    (congrArg (fun p => pairAmp p (S.modes.b i)) hB).symm.trans (pairAmp_neg_left_all _ _)
  norm_num [S.modes.ortho] at hP

end QG.Scalar.Geometry
