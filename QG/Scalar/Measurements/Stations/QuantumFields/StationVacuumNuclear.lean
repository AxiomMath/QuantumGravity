import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatImage
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatNuclear

/-! The real nuclear bound on the marked vacuum, before choosing the writer or the energy cut. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.Boson

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.Null QG.Scalar.Geometry QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b τ : ℝ} {χ : Test} {hχ : Completion χ} {u : Param}

/-- The same constant works on the real image and its rotation by i.
The closed spaces are fixed by the physical tip before the choice of
inverse, and include every completed profile of that inverse. -/
theorem SeedBox.vacuum_nuclear (B : SeedBox e hχ b τ u)
    (G : EinsteinFlow c) (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (hRadius : e.radius ≤ G.base.radius) (ht : e.time ≤ G.time)
    {M : ℝ} (hGreen : QG.Scalar.Integration.SignedGreen G e M) (hτ : 0 < τ)
    {D : Diamond e b 0} (hd : HEq D (B.D (0,u.2))) :
    ∃ K > (0 : ℝ), ∀ ζ : ℂ, ‖ζ‖ = 1 → ∃ N : Submodule ℝ FaceOneBody,
      IsClosed (N : Set FaceOneBody) ∧ StationRealNuclear c N K 6 ∧
      ∀ {H : Harmonics} {C : ℝ} (V : Inverse H D false C) F (hF : completed D.B F),
        ζ • faceOneBodyOfAmp (V.f F) (V.norm F hF).1 ∈ N := by
  have hb := B.spans.1
  let I : Band := ⟨b/2,b/4,by constructor <;> linarith⟩
  have hI : 2 * I.center = b := by dsimp [I]; ring
  obtain ⟨K,hK,hNuc⟩ := stationFlatSpace_nuclear c D.regular.2.2.2.2.2.2.1
  refine ⟨K,hK,fun ζ hζ =>
    ⟨stationFlatSpace c I D.B ζ,stationFlatSpace_closed _ _ _ _,hNuc I ζ hζ,?_⟩⟩
  intro H C V
  exact B.vacuum_image G hFlow hLift hRadius ht hGreen hτ hd V I hI ζ

end QG.Scalar.Measurements.Stations
