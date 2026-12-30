import QG.Scalar.Geometry.Radial.Mesh.RadialNativeScalarStrong
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshScalarCalibration

/-! The native Gram matrix on the same family as the fitted fraction germ law. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry
open ScalarModel ScalarModel.BH QG.Canonical.BH QG.Canonical.BH.FractionSymbol

/-- A scalar block installed by its exact retained columns, with any
independently represented scalar-zero TT block, gives the native scalar
action even when the two families use different orthonormal modes. -/
theorem stage_scalar_native_of_gram {s : Schedule} {j : ℕ} (S : Stage s j)
    {ι : Type*} [Fintype ι]
    (c : Fin (nativeRadialMeshWindows s j).count × (nativeRadialMeshWindows s j).Cutoff →
      Fin S.modes.d → ℂ)
    (vTT : ι → Amp) (cTT : ι → Fin S.modes.d → ℂ)
    (hV : ∀ q, (nativeRadialMeshWindows s j).mode q = ∑ i, c q i • S.modes.b i)
    (hVT : ∀ q, vTT q = ∑ i, cTT q i • S.modes.b i)
    (hTT : ∀ q k, vTT q k sc = 0)
    (hM : S.mesh = radialMeshGram c + radialMeshGram cTT) :
    ∀ z, Amplitude z →
      scalar (S.project z) = scalar (nativeRadialPhysicalProject s j z) := by
  intro z hz
  symm
  refine nativeRadialPhysicalProject_scalar_eq_of_action S (fun u hu k => ?_) hz
  have h := radialMesh_stage_scalar_withTT S (nativeRadialMeshWindows s j)
    hu c vTT cTT hV hVT hTT hM
  exact congrFun h k

/-- The common stage carries the actual fraction calibration as soon as
its valid tubes and exact fitted germs use the installed native scalar
block. Strong scalar convergence is derived separately
from that block's contraction and local Parseval. -/
theorem commonNativeStage_fractionCalibrationWitness
    {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ} (d : Canonical.BH.HighClock x f J)
    (b : Fits) (centres : ℝ → Set Amp) (S : ∀ j, Stage d.s j)
    (hValid : ∀ j ≥ d.s.floor, (S j).valid)
    {j₀ : ℕ}
    (hAction : ∀ j ≥ j₀, ∀ z, Amplitude z →
      scalar ((S j).project z) = scalar (nativeRadialPhysicalProject d.s j z))
    (hGerms : ∀ n (v : Fin n → Amp), (∀ i, Annular (v i)) →
      ∀ᶠ R in atTop, ∀ y ∈ centres R, ∀ j ≥ d.s.floor, active R j →
        ∃ η > (0 : ℝ), ∀ᶠ p : Fin n → ℝ in 𝓝 0,
          let z := native R j (y + ∑ i, p i • toEnergy units (v i))
          let u := nativeVector (x := x) j z
          (S j).onTube z ∧ b.fraction j z = (S j).fitted z ∧
          u ∈ x.F.number.root.domain ∧ rawMean x.F.number u ≤
            (r j)^2 * (d.data.windows.counts.edge j - η)) :
    FractionCalibrationWitness d b centres S :=
  ⟨hValid, fun _ hz => stage_scalar_strong_of_native_action S hAction hz, hGerms⟩

end QG.Scalar.Geometry
