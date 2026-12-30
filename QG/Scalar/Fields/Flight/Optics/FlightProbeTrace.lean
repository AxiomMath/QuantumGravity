import QG.Scalar.Fields.Flight.Optics.FlightGreenTrace
import QG.Scalar.Measurements.Stations.Optics.StationOpticalData

/-! A closed real trace space for the signed compact image of a prescribed probe box. -/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical.Null QG.Scalar.Laboratory QG.Scalar.Measurements.Stations
open QG.Scalar.Geometry.Dirichlet
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {τ b C : ℝ} {z : Label} {χ : Test} {θ : Param}

/-- Transport the signed reads along the prescribed realization equality,
keeping the original representatives on the first slot. -/
private theorem realized_trace {D : Diamond e b z} {δ : ℝ}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (he : P.realize hχ hz = D)
    (B : StationaryEnergy c) (hLift : e.lift = B.lift) (hRadius : e.radius ≤ B.radius)
    (hd : Canonical.Regular e (stripHistory z τ)) (hδ : δ ∈ Ioc 0 e.small)
    (htime : τ ≤ e.time/δ) (hsize : xNorm 6 (energyData c z) < δ)
    (hCert : FacePolarCertified D) (hc : StationConeControl D)
    (W : StationEnergyFamily D true)
    (hU : ∀ J : StationCompactSource D, ∃ U : SeedMasterMove P hχ hz (W.A J.slab-W.R J.slab),
      ∀ H, W.read H J.val = U.read H)
    (V : Inverse modes D true C) (hV : V.read = W.read modes)
    (hRep : ∀ J : StationCompactSource D, V.f (V.read J.val) =ᵐ[volume] W.incident J) :
    ∃ K ≥ (0:ℝ), ∃ (j : ℕ) (N : Submodule ℝ FaceOneBody),
      IsClosed (N : Set FaceOneBody) ∧ StationRealNuclear c N K j ∧
        ∀ J, faceOneBodyOfAmp (W.incident J) (W.incident_valid J) ∈ N := by
  subst D
  obtain ⟨K,hK,j,N,hN,hTrace,hImage⟩ := flight_green_trace P hχ hz B hLift hRadius
    hd hδ htime hsize hCert hc W (fun J => by
      obtain ⟨U,hU⟩ := hU J
      exact ⟨U,hU modes⟩) V hV
  refine ⟨K,hK,j,N,hN,hTrace,?_⟩
  intro J
  have hG := (V.trace J.val J.property).1.1
  have he : faceOneBodyOfAmp (V.f (V.read J.val)) (V.norm _ hG).1 =
      faceOneBodyOfAmp (W.incident J) (W.incident_valid J) :=
    Subtype.ext (ampLp_congr (V.norm _ hG).1 (W.incident_valid J) (hRep J))
  exact he ▸ hImage _ hG

/-- This is the trace premise of the two-face application. It uses the
same compact comparison as installation. There is no extra regularity
hypothesis on the inverse, and the trace budget may depend on the mark. -/
theorem flight_probe_trace {hχ : Completion χ} {p : Param} {cap : ℝ}
    {B : SeedBox e hχ b τ p} (R : StationProbeBox B cap)
    (G : StationaryEnergy c) (hLift : e.lift = G.lift) (hRadius : e.radius ≤ G.radius)
    (hτ : 0 < τ) (hcap : cap ≤ min e.small (e.time/τ))
    (hC : B.C ≤ C) (h : ∀ θ hθ, (R.family θ hθ).comparison C) :
    ∀ θ hθ, ∃ K ≥ (0:ℝ), ∃ (j : ℕ) (N : Submodule ℝ FaceOneBody),
      IsClosed (N : Set FaceOneBody) ∧ StationRealNuclear c N K j ∧
        ∀ J : StationCompactSource (B.D θ),
          let W := R.family θ hθ
          faceOneBodyOfAmp (W.incident J) (W.incident_valid J) ∈ N := by
  intro θ hθ
  obtain ⟨P,hz,he,hU⟩ := R.signed θ hθ
  obtain ⟨V,hV,hRep,_⟩ := R.comparison θ hθ C hC (h θ hθ)
  have hsize := R.size θ hθ
  have hpos := (Real.sqrt_nonneg _).trans_lt hsize
  have htime : τ ≤ e.time/cap := by
    rw [le_div_iff₀ hpos,mul_comm]
    exact (le_div_iff₀ hτ).mp (hcap.trans (min_le_right ..))
  exact realized_trace P hχ hz he G hLift hRadius (R.strip θ hθ)
    ⟨hpos,hcap.trans (min_le_left ..)⟩ htime hsize (B.certified θ (B.covers hθ))
    (R.control θ hθ) (R.family θ hθ) hU V hV hRep

end QG.Scalar.Fields
