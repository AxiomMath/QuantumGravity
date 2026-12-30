import QG.Scalar.Geometry.Radial.Mesh.RadialMeshPhysicalNorm
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshStageCoordinates

/-! Install the operator on the same physical stage data. Application to a supplied
calibrated witness requires equality of the operators on the physical amplitude domain. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical.BH.FractionSymbol

open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

set_option maxHeartbeats 700000
set_option synthInstance.maxSize 2048

/-- The stage action of the species-separated Cartesian compression. -/
def nativeRadialPhysicalProject (s : Schedule) (j : ℕ) : Amp → Amp :=
  let C := nativeRadialMeshSpeciesCoordinates s j
  meshProject C.modes (radialMeshGram C.coordinate)

private theorem amplitude_pullScalar (U : Space3 ≃ₗᵢ[ℝ] Space3) {z : Amp}
    (hz : Amplitude z) : Amplitude (pullScalar U z) := by
  refine ⟨fun a => ?_, .of_forall fun k => ?_⟩
  · rcases a with ⟨i, j⟩ | ⟨⟩
    · exact MemLp.zero
    · exact (hz.1 sc).comp_measurePreserving U.measurePreserving
  · simp [pullScalar, scalar, Screen, tt]

/-- Install the exact native coordinates at the supplied stage
without changing its physical projection on admissible amplitudes. -/
def installNativeRadialPhysicalMesh {s : Schedule} {j : ℕ} (S : Stage s j)
    (hSame : ∀ z, Amplitude z → nativeRadialPhysicalProject s j z = S.project z) : Stage s j :=
  let C := nativeRadialMeshSpeciesCoordinates s j
  { S with
    modes := C.modes
    mesh := radialMeshGram C.coordinate
    symmetric := radialMeshGram_hermitian C.coordinate
    modesBand := nativeRadialMeshSpeciesCoordinates_band s j
    normControl := fun _ hz => nativeRadialMeshCoordinate_normControl C hz
    projectScalar := nativeRadialMeshSpeciesCoordinates_projectScalar s j
    reality := fun z hz => by
      change scalar (nativeRadialPhysicalProject s j (realMate z)) =ᵐ[volume]
        realMate (scalar (nativeRadialPhysicalProject s j z))
      rw [hSame _ (mate_valid hz), hSame _ hz]
      exact S.reality z hz
    rotations := fun U z hz => by
      change scalar (nativeRadialPhysicalProject s j (pullScalar U z)) =ᵐ[volume]
        pullScalar U (nativeRadialPhysicalProject s j z)
      rw [hSame _ (amplitude_pullScalar U hz), hSame _ hz]
      exact S.rotations U z hz }

theorem installNativeRadialPhysicalMesh_modes {s : Schedule} {j : ℕ} (S : Stage s j)
    (hSame : ∀ z, Amplitude z → nativeRadialPhysicalProject s j z = S.project z) :
    (nativeRadialMeshSpeciesCoordinates s j).modes = (installNativeRadialPhysicalMesh S hSame).modes :=
  rfl

theorem installNativeRadialPhysicalMesh_gram {s : Schedule} {j : ℕ} (S : Stage s j)
    (hSame : ∀ z, Amplitude z → nativeRadialPhysicalProject s j z = S.project z) :
    let C := nativeRadialMeshSpeciesCoordinates s j
    let T := installNativeRadialPhysicalMesh S hSame
    T.mesh = radialMeshGram (C.inModes (installNativeRadialPhysicalMesh_modes S hSame)) :=
  rfl

theorem installNativeRadialPhysicalMesh_valid {s : Schedule} {j : ℕ} (S : Stage s j)
    (hSame : ∀ z, Amplitude z → nativeRadialPhysicalProject s j z = S.project z) :
    (installNativeRadialPhysicalMesh S hSame).valid = S.valid :=
  rfl

theorem installNativeRadialPhysicalMesh_onTube {s : Schedule} {j : ℕ} (S : Stage s j)
    (hSame : ∀ v, Amplitude v → nativeRadialPhysicalProject s j v = S.project v)
    {z : Amp} (hz : Amplitude z) :
    (installNativeRadialPhysicalMesh S hSame).onTube z = S.onTube z := by
  have hP (y : Space3) : (installNativeRadialPhysicalMesh S hSame).project (DS.translate y z) =
      S.project (DS.translate y z) := hSame _ (amplitude_translated hz y)
  unfold Stage.onTube
  simp only [hP]
  rfl

theorem installNativeRadialPhysicalMesh_fitted {s : Schedule} {j : ℕ} (S : Stage s j)
    (hSame : ∀ v, Amplitude v → nativeRadialPhysicalProject s j v = S.project v)
    {z : Amp} (hz : Amplitude z) :
    (installNativeRadialPhysicalMesh S hSame).fitted z = S.fitted z := by
  have hP (y : Space3) : (installNativeRadialPhysicalMesh S hSame).project (DS.translate y z) =
      S.project (DS.translate y z) := hSame _ (amplitude_translated hz y)
  unfold Stage.fitted
  simp only [hP]
  rfl

/-- Reexpress the mesh while retaining the entire calibrated witness on the identical
physical germs, including count guards. There is no changed placement, dilation, symbol, or
count row. -/
theorem installNativeRadialPhysicalMesh_calibrates {c : Constants} {x : Realized c}
    {f : Factors x} {J : ℝ} (d : Canonical.BH.HighClock x f J) (b : QG.Canonical.BH.Fits)
    (centres : ℝ → Set Amp) (S : ∀ j, Stage d.s j)
    (hSame : ∀ j z, Amplitude z → nativeRadialPhysicalProject d.s j z = (S j).project z)
    (h₁ : ∀ j ≥ d.s.floor, (S j).valid)
    (h₂ : ∀ z, Amplitude z → Tendsto (fun j =>
      normAmp (scalar ((S j).project z) - scalar z)) atTop (𝓝 0))
    (h₃ : ∀ n (v : Fin n → Amp), (∀ i, Annular (v i)) →
      ∀ᶠ R in atTop, ∀ y ∈ centres R, ∀ j ≥ d.s.floor, active R j →
        ∃ η > (0 : ℝ), ∀ᶠ p : Fin n → ℝ in 𝓝 0,
          let z := QG.Canonical.BH.native R j (y + ∑ i, p i • toEnergy units (v i))
          let u := nativeVector (x := x) j z
          Amplitude z ∧ (S j).onTube z ∧ b.fraction j z = (S j).fitted z ∧
          u ∈ x.F.number.root.domain ∧ rawMean x.F.number u ≤
            (r j)^2 * (d.data.windows.counts.edge j - η)) :
    Calibrates d b centres := by
  let T (j : ℕ) := installNativeRadialPhysicalMesh (S j) (hSame j)
  refine ⟨T, h₁, fun z hz => ?_, fun n v hv => ?_⟩
  · have hP (j : ℕ) : (T j).project z = (S j).project z := hSame j z hz
    simpa only [hP] using h₂ z hz
  · filter_upwards [h₃ n v hv] with R hR
    intro y hy j hj hA
    obtain ⟨η, hη, hp⟩ := hR y hy j hj hA
    refine ⟨η, hη, ?_⟩
    filter_upwards [hp] with p h
    dsimp only at h ⊢
    rw [installNativeRadialPhysicalMesh_onTube _ _ h.1,
      installNativeRadialPhysicalMesh_fitted _ _ h.1]
    exact h.2

end QG.Scalar.Geometry
