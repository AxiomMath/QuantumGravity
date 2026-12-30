import QG.Scalar.Fields.Flight.Optics.FlightEnergyRead
import QG.Scalar.Fields.Flight.Optics.FlightEnergyBaire
import QG.Scalar.Measurements.NullFaces.Flux.StationIncidentPairing
import QG.Scalar.Measurements.Stations.Ward.StationWardPair

/-! A uniform label bound for the compact incident readings. -/

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Canonical.Null QG.Scalar.Laboratory Fields
open Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open Barriers (modes)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

theorem stationWardBaire {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {τ b δ C : ℝ} {z : Label} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (B : StationaryEnergy c) (hLift : e.lift = B.lift) (hRadius : e.radius ≤ B.radius)
    (hd : Canonical.Regular e (stripHistory z τ)) (hδ : δ ∈ Ioc 0 e.small)
    (htime : τ ≤ e.time/δ) (hsize : xNorm 6 (energyData c z) < δ) :
    let D := P.realize hχ hz
    Strict D C true → FacePolarCertified D → StationConeControl D →
    ∀ W : StationEnergyFamily D true,
    (∀ J : StationCompactSource D, ∃ U : SeedMasterMove P hχ hz (W.A J.slab-W.R J.slab),
      W.read modes J.val = U.read modes) →
    ∃ j : ℕ, ∃ K ≥ (0:ℝ), ∀ (i : StationCompactSource D) (w : Label),
      |(pairAmp (amplitude c.hbar w) (W.incident i)).im| ≤
        K * ‖faceEnergy (W.read_energy modes i)‖ * xNorm j (energyData c w) := by
  intro D hStrict hCert hControl W hMaster
  obtain ⟨T, hT, hLabel, hSmooth⟩ :=
    flight_energy_read P hχ hz B hLift hRadius hd hδ htime hsize hStrict hCert hControl W hMaster
  have hb := D.regular.2.2.2.2.2.2.1
  let cost (i : StationCompactSource D) := ‖faceEnergy (W.read_energy modes i)‖
  have hLin (i : StationCompactSource D) (a w : Label) (t : ℝ) :
      T i (coordinates 2 (energyData c (a + t • w))) =
        T i (coordinates 2 (energyData c a)) + t * T i (coordinates 2 (energyData c w)) := by
    simp only [hLabel, amplitude_add_label]
    rw [pair_add_left (amplitude_valid c.quantum a) (amplitude_valid c.quantum (t • w))
      (W.incident_valid i)]
    simp only [amplitude_smul_label, ← Complex.coe_smul, pair_smul_left,
      Complex.conj_ofReal, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
  have hPoint (v : Amp) (hv : SmoothEnergy v) :
      ∃ L ≥ (0:ℝ), ∀ i, |T i (coordinates 2 v)| ≤ L * cost i := by
    obtain ⟨u, _, _, _, _, _, hRead⟩ := hSmooth v hv
    refine ⟨D.B * ‖u‖, mul_nonneg hb.le (norm_nonneg _), ?_⟩
    intro i
    rw [hRead]
    calc
      _ ≤ ‖facePosition hb (W.read_energy modes i)‖ * ‖u‖ := abs_real_inner_le_norm _ _
      _ ≤ (D.B * cost i) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (facePosition_norm hb (W.read_energy modes i)) (norm_nonneg _)
      _ = _ := mul_right_comm _ _ _
  obtain ⟨j, K, hK, hBound⟩ := flight_energy_baire c T cost (fun _ => norm_nonneg _) hT hLin hPoint
  refine ⟨j, K, hK, fun i w => ?_⟩
  simpa only [hLabel, cost] using hBound i w

end QG.Scalar.Measurements.Stations
