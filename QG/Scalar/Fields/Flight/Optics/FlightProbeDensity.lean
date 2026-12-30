import QG.Scalar.Fields.Flight.Optics.FlightModalRead
import QG.Scalar.Fields.Flight.Optics.FlightAffineSum
import QG.Scalar.Fields.Flight.Optics.FlightGreenFlux
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeFlux

/-! The derivative of the unrestricted Ward probe gives one affine L² density. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory QG.Scalar.Measurements.Stations
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem flight_probe_density {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {τ b C : ℝ} {z : Label} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (hd : Canonical.Regular e (stripHistory z τ)) :
    let D := P.realize hχ hz
    let hb := D.regular.2.2.2.2.2.2.1
    Strict D C true → FacePolarCertified D → StationConeControl D →
    ∀ W : StationEnergyFamily D true,
    (∀ J : StationCompactSource D, ∃ U : SeedMasterMove P hχ hz (W.A J.slab-W.R J.slab),
      W.read modes J.val = U.read modes) →
    ∀ w : Label, ∃ K R A, Green c D.g D.field D.slab K R true ∧
      Green c D.g D.field D.slab K A false ∧ A-R = faceWardVariation D w ∧
      ∃ (V : SeedMasterMove P hχ hz (A-R)) (g : Profile) (u : FaceAffineL2 D.B),
        (∀ j, EqOn (V.read modes j) (g j) (Ioo 0 D.B)) ∧
        (∀ j t, t ∈ Icc 0 D.B → ContDiffAt ℝ 1 (g j) t) ∧
        (∀ {F : Profile} (hF : energyDomain true D.B F),
          HasSum (fun j => ∫ s in (0:ℝ)..D.B, F j s * deriv (g j) s)
            ⟪facePosition hb hF,u⟫_ℝ) ∧
        ∀ J : StationCompactSource D, sourcePair D.g J.val (faceWardVariation D w) =
          2*c.hbar * ⟪facePosition hb (W.read_energy modes J),u⟫_ℝ := by
  intro D hb hStrict hCert hc W hMaster w
  obtain ⟨K,R,A,hR,hA,hWard⟩ := W.toStationEquatorFamily.probeGreen w
  obtain ⟨V⟩ := P.signedGreen_masterMove hχ hz hR hA
  obtain ⟨g,M,_,hRead,hg,hDeriv⟩ := flight_modal_read P hχ hz hStrict hCert hR hA V modes
  obtain ⟨u,hSum⟩ := flight_affine_sum hb (Z := fun j => deriv (g j))
    (fun j s hs => (hDeriv j s hs).1.continuousAt.continuousWithinAt)
    (fun j s hs => (hDeriv j s hs).2.1)
  refine ⟨K,R,A,hR,hA,hWard,V,g,u,hRead,hg,fun hF => hSum hF,?_⟩
  intro J
  obtain ⟨U,hU⟩ := hMaster J
  have hFlux := flight_green_flux P hχ hz hStrict hCert hc W J U hU hR hA V g hRead hg
    _ (hSum (W.read_energy modes J))
  rw [hWard] at hFlux
  have hEquator := stationEquatorForm_probe (P.future_mem.1.trans P.future_mem.2) rfl hd W J w
  exact (W.dual J.slab w).trans (hEquator.symm.trans hFlux.symm)

end QG.Scalar.Fields
