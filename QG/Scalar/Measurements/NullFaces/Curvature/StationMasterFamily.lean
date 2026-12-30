import QG.Scalar.Measurements.Stations.Rays.StationIncidentSource

/-! Retain the physical master fields of every compact Ward source in the energy family. -/

noncomputable section

open Set
open scoped Classical Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory
open private station_regular_read from QG.Scalar.Measurements.Stations.Variation.StationEnergyFamily

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {τ b C : ℝ} {χ : Test} {θ : Param} {positive : Bool}

/-- The very same Green pair and smooth displacement give the incident
Cauchy representative, the energy read and all the master field traces.
The choice precedes the harmonic system, including at strength zero. -/
theorem stationMaster_family (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D C positive → (positive = false → z = 0 ∧ θ.1 = 0) →
    FacePolarCertified D → ∀ U : StationEquatorFamily D,
    ∃ W : StationEnergyFamily D positive, W.toStationEquatorFamily = U ∧
      ∀ J : StationCompactSource D, ∃ V : SeedMasterMove P hχ hz (W.A J.slab-W.R J.slab),
        ∀ H, W.read H J.val = V.read H := by
  intro D hStrict hVac hD U
  have hEnergy : ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (H : Harmonics),
        NullData D H positive (A-R) (V.read H) ∧ energyDomain positive D.B (V.read H) := by
    cases positive
    · obtain ⟨rfl,hθ⟩ := hVac rfl
      rcases θ with ⟨a,t⟩
      change a = 0 at hθ
      subst a
      intro J R A hJ hR hA V H
      obtain ⟨hd,he,_⟩ := signedGreen_vacuum_energy_of_move P hχ hz hD hJ hR hA V H
      exact ⟨hd,he⟩
    · exact signedGreen_physical_energy_of_move P hχ hz hD hStrict
  let move (J : StationCompactSource D) :=
    Classical.choice (P.signedGreen_masterMove hχ hz (U.green J.slab).1 (U.green J.slab).2.1)
  let read (H : Harmonics) (J : Source) :=
    if hJ : completeIn D J then (move ⟨J,hJ⟩).read H else 0
  refine ⟨⟨U,read,?_⟩,rfl,fun J => ⟨move J,fun H => ?_⟩⟩
  · intro J hJ
    let i : StationCompactSource D := ⟨J,hJ⟩
    let V := move i
    dsimp only
    simp only [read,dite_eq_left hJ]
    exact ⟨station_regular_read P hχ hz (U.A i.slab - U.R i.slab) V.ξ V.K V.E
      V.gauge V.bondi V.metricSmooth V.metric V.onCut V.scalar,
      hEnergy hJ (U.green i.slab).1 (U.green i.slab).2.1 V⟩
  · change read H J.val = (move J).read H
    simp only [read,dite_eq_left J.property]

end QG.Scalar.Measurements.Stations
