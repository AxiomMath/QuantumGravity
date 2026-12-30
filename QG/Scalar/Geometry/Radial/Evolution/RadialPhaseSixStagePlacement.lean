import QG.Scalar.Geometry.Radial.Evolution.RadialPhaseSixSphere
import QG.Scalar.Geometry.Radial.Mesh.RadialTransportedStage

/-! Regular radial stage placement for stationary endpoints in the strong
phase graph at their inverse-dilated physical entrance. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Boson QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule units)
open private rotated_conformal_slot from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryRotation

set_option synthInstance.maxSize 2048

private theorem dilatedEnergy_scalarOnly {L : ℝ} (hL : L ≠ 0) {y : Amp}
    (hy : ScalarOnly y) : ScalarOnly (dilatedEnergy L y) := by
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL).ae hy] with k hk
  exact fun i j => by simp [dilatedEnergy, hk i j]

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- One width works at a fixed stage over the native ratio interval and
all translations. The transported selected solve is regular radial when
its inverse-dilated endpoint has an exact representative in the strong
entrance graph ball. -/
theorem continuation_transported_stage_radialSolve_of_phaseSix_lift
    (A : Canonical.BH.Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    {s : Schedule} {j : ℕ} (S : Stage s j) {d : ℝ} {B : ℕ → ℝ}
    (chart : Canonical.BH.onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    (hpower : ∀ L ∈ Icc (1 / 4 : ℝ) 4,
      4 * S.edge ≤ probePower S.probe (L • dilate L (toAmp units (A.y t))))
    (hBand : 2 / s.band j * (2 * 4 ^ (7 : ℕ) * xNorm 7 (A.y t)) < d / (2 * 4 ^ (6 : ℕ))) :
    ∃ e > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ L ∈ Icc (1 / 4 : ℝ) 4, ∀ (z : Amp) (a : Space3),
      Amplitude z →
      lpNorm (fun k => z k sc - DS.translate a (L • dilate L (toAmp units (A.y t))) k sc) 2 volume < ρ →
      let q := S.radialData z
      let u := toEnergy units q
      let y := dilatedEnergy L⁻¹ u
      let b := dilatedSolve L (A.solve t) u
      (∃ v : AuxiliarySlot → ScalarCompletion 6,
        let p := coordinates 6 y - coordinates 6 (A.y t)
        (p, v) ∈ ball (0 : StrongPhaseSixParameter) e ∧
          phaseSixAuxiliary (A.a t) (p, v) = A.solve t y) →
      regularSolve q b (radialFourthRoot b) := by
  obtain ⟨e, he, hRadial⟩ := continuationCentre_phaseSix_radial_scalar_slots A t hC
  obtain ⟨ρ₁, hρ₁, hPlace⟩ := continuation_transported_stage_radialSolve A t S chart hpower hBand
  obtain ⟨ρ₂, hρ₂, hOverlap⟩ := continuation_native_radialData_overlap A t S 6 hpower hBand
  refine ⟨e, he, min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun L hL z a hz hNear => ?_⟩
  dsimp only
  intro hLift
  let q := S.radialData z
  let u := toEnergy units q
  let y := dilatedEnergy L⁻¹ u
  let c := A.solve t y
  let b := dilatedSolve L (A.solve t) u
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL.1
  have hLinv : 0 < L⁻¹ := inv_pos.mpr hLpos
  obtain ⟨hu, hOverlap₀⟩ := hOverlap L hL z a hz (hNear.trans_le (min_le_right ρ₁ ρ₂))
  obtain ⟨hy, hChart⟩ := continuation_inverse_dilated_overlap A t hL hu hOverlap₀
  have hStat : Energy.Stationary units y 0 c := (chart.2 _ hy hChart).1
  have hScalar : ScalarOnly y :=
    dilatedEnergy_scalarOnly hLinv.ne' (scalarOnly_spherical_energy _)
  have hPos (U : Space3 ≃ₗᵢ[ℝ] Space3) (x : Space3) :
      position y sc (U x) = position y sc x := by
    simp only [y, dilatedEnergy_position hLinv, ← map_smul]
    exact (radial_scalar_fields (spherical_is_radial _) U (L⁻¹⁻¹ • x)).1
  have hVel (U : Space3 ≃ₗᵢ[ℝ] Space3) (x : Space3) :
      velocity y sc (U x) = velocity y sc x := by
    simp only [y, dilatedEnergy_velocity hLinv, ← map_smul]
    exact congrArg (L⁻¹⁻¹ * ·) (radial_scalar_fields (spherical_is_radial _) U (L⁻¹⁻¹ • x)).2
  obtain ⟨v, hBall, hRep⟩ := hLift
  have hCoord : coordinates 6 (A.y t) + (coordinates 6 y - coordinates 6 (A.y t)) =
      coordinates 6 y := by abel
  have hSpheres := hRadial hBall hy hScalar hCoord hRep hStat hPos hVel
  have hStage := (hPlace L hL z a hz (hNear.trans_le (min_le_left ρ₁ ρ₂))).2
  apply hStage
  intro U _
  funext x
  rw [rotated_conformal_slot]
  change c.1.1 (L⁻¹ • U.symm x) = c.1.1 (L⁻¹ • x)
  exact (hSpheres _ _ (by rw [norm_smul, norm_smul, U.symm.norm_map])).1

end QG.Scalar.Geometry.Dirichlet
