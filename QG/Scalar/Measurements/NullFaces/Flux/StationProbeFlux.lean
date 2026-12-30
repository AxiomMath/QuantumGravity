import QG.Scalar.Measurements.NullFaces.Flux.StationProbeGreen
import QG.Scalar.Measurements.NullFaces.Flux.StationFluxCurrent
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMove
import QG.Scalar.Measurements.NullFaces.Charts.SeedVacuumFace

/-! The signed modal Ward pairing with a homogeneous probe before the rim correction. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory QG.Boson

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b τ : ℝ} {z : Label} {positive : Bool} {χ : Test} {θ : Param}

theorem stationEquatorForm_probe {D : Diamond e b z}
    (hτ : 0 < τ) (hSlab : D.slab = Ioo (-τ) τ) (hd : Canonical.Regular e (stripHistory z τ))
    (E : StationEnergyFamily D positive) (J : StationCompactSource D) (w : Label) :
    stationEquatorForm D (faceWardVariation D w) (E.A J.slab-E.R J.slab) =
      2*c.hbar*(pairAmp (amplitude c.hbar w) (E.incident J)).im := by
  obtain ⟨hR,hA,hRC,hAC⟩ := E.green J.slab
  obtain ⟨hW,hEq⟩ := E.ward w
  have h := strip_legendre hτ hSlab hd J.slab.property hR hA hRC hAC _ hW hEq
  exact h.symm.trans (E.dual J.slab w)

/-- Only the first signed source is compact in the diamond. The second
difference represents the unrestricted Ward derivative of the initial label. -/
theorem stationProbe_modeSum (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (hd : Canonical.Regular e (stripHistory z τ)) :
    let D := P.realize hχ hz
    StationConeControl D → ∀ (E : StationEnergyFamily D positive) (J : StationCompactSource D)
    (U : SeedMasterMove P hχ hz (E.A J.slab-E.R J.slab)) (w : Label)
    {K R A : Source}, Green c D.g D.field D.slab K R true →
    Green c D.g D.field D.slab K A false → A-R = faceWardVariation D w →
    ∀ V : SeedMasterMove P hχ hz (A-R),
    let u := movePoints D.g D.field (E.A J.slab-E.R J.slab) U.ξ
    let v := movePoints D.g D.field (A-R) V.ξ
    let raw (j : ModeIndex) (r : ℝ) :=
      stationFluxMode D u j r * deriv (stationFluxMode D v j) r -
      deriv (stationFluxMode D u j) r * stationFluxMode D v j r
    (∀ j, IntegrableOn (raw j) (Ioc 0 D.rim)) ∧
    HasSum (fun j => ∫ r in Ioc 0 D.rim, raw j r)
      (2*c.hbar*(pairAmp (amplitude c.hbar w) (E.incident J)).im -
        stationGraphCharge D 0 v U.ξ b) := by
  intro D hc E J U w K R A hR hA hw V u v raw
  obtain ⟨hRu,hAu,_⟩ := E.green J.slab
  obtain ⟨hi,_,hs⟩ := stationGraphFlux_signedModeSum P hχ hz hc J.property hRu hAu hR hA
    U.ξ V.ξ U.gauge V.gauge U.bondi V.bondi
  have hPair : stationEquatorForm D (A-R) (E.A J.slab-E.R J.slab) =
      2*c.hbar*(pairAmp (amplitude c.hbar w) (E.incident J)).im := by
    rw [hw]
    exact stationEquatorForm_probe (P.future_mem.1.trans P.future_mem.2) rfl hd E J w
  rw [hPair] at hs
  exact ⟨hi,hs⟩

theorem stationProbe_vacuum_strip (e : Canonical.Background x) (χ : Test) (hτ : 0 < τ) :
    Canonical.Regular e (stripHistory 0 τ) := by
  obtain ⟨_,_,_,hs⟩ := eventually_stripHistory e χ 0 hτ
  simpa only [seedLabel_zero_strength] using hs.self_of_nhds.1

end QG.Scalar.Measurements.Stations
