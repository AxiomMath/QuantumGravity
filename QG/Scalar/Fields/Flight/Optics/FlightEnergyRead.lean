import QG.Scalar.Fields.Flight.Optics.FlightAffineSum
import QG.Scalar.Fields.Flight.Optics.FlightEnergyTests
import QG.Scalar.Fields.Flight.Optics.FlightGreenFlux
import QG.Scalar.Fields.Flight.Optics.FlightModalRead

/-! Transpose the unrestricted smooth-energy probe to the actual compact-source traces. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical.Null QG.Scalar.Laboratory QG.Scalar.Measurements.Stations
open Canonical.BH.RegularFlow QG.Scalar.Geometry.Dirichlet
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

/-- The same affine vector and smooth modal density test every compact
source at a given smooth energy. The constants may depend on that energy. -/
theorem flight_energy_read {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {τ b δ C : ℝ} {z : Label} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (B : StationaryEnergy c) (hLift : e.lift = B.lift) (hRadius : e.radius ≤ B.radius)
    (hd : Canonical.Regular e (stripHistory z τ)) (hδ : δ ∈ Ioc 0 e.small)
    (htime : τ ≤ e.time/δ) (hsize : xNorm 6 (energyData c z) < δ) :
    let D := P.realize hχ hz
    let hb := D.regular.2.2.2.2.2.2.1
    Strict D C true → FacePolarCertified D → StationConeControl D →
    ∀ W : StationEnergyFamily D true,
    (∀ J : StationCompactSource D, ∃ U : SeedMasterMove P hχ hz (W.A J.slab-W.R J.slab),
      W.read modes J.val = U.read modes) →
    ∃ T : StationCompactSource D → Phase → ℝ, (∀ J, Continuous (T J)) ∧
      (∀ J w, T J (coordinates 2 (energyData c w)) =
        (pairAmp (amplitude c.hbar w) (W.incident J)).im) ∧
      ∀ v : Amp, SmoothEnergy v → ∃ (u : FaceAffineL2 D.B) (Z : Profile) (M : ℝ), 0 ≤ M ∧
        (∀ j t, t ∈ Icc 0 D.B → ContDiffAt ℝ 5 (Z j) t ∧
          |Z j t| ≤ M / ((j.degree:ℝ)+1)^9 ∧
          |iteratedDeriv 5 (Z j) t| ≤ M / ((j.degree:ℝ)+1)^9) ∧
        (∀ {F : Profile} (hF : energyDomain true D.B F),
          (∑' j, ∫ s in (0:ℝ)..D.B, F j s * Z j s) = ⟪facePosition hb hF,u⟫_ℝ) ∧
        ∀ J, T J (coordinates 2 v) = ⟪facePosition hb (W.read_energy modes J),u⟫_ℝ := by
  intro D hb hStrict hCert hc W hU
  have hτ := P.future_mem.1.trans P.future_mem.2
  obtain ⟨T,hT,hLabel,hSmooth⟩ := flight_energy_tests B hLift hRadius hτ rfl hd hδ htime hsize W
  refine ⟨T,hT,hLabel,?_⟩
  intro v hv
  obtain ⟨K,R,A,hR,hA,hTest⟩ := hSmooth v hv
  obtain ⟨V⟩ := P.signedGreen_masterMove hχ hz hR hA
  obtain ⟨g,M,hM,hRead,hg,hZ⟩ := flight_modal_read P hχ hz hStrict hCert hR hA V modes
  let Z := fun j => deriv (g j)
  have hCont (j : ModeIndex) : ContinuousOn (Z j) (Icc 0 D.B) :=
    fun t ht => (hZ j t ht).1.continuousAt.continuousWithinAt
  obtain ⟨u,hu⟩ := flight_affine_sum hb hCont (fun j t ht => (hZ j t ht).2.1)
  refine ⟨u,Z,M,hM,hZ,fun hF => (hu hF).tsum_eq,?_⟩
  intro J
  obtain ⟨U,he⟩ := hU J
  have hFlux := flight_green_flux P hχ hz hStrict hCert hc W J U he hR hA V g hRead hg _
    (hu (W.read_energy modes J))
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero c.quantum.ne') ((hTest J).trans hFlux.symm)

end QG.Scalar.Fields
