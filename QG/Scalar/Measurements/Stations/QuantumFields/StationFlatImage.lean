import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatInverse
import QG.Scalar.Measurements.Stations.Ward.StationWardClosure

/-! The actual marked inverse has its whole completed image in the synthesized real space. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null Boson QG.Scalar.Geometry QG.Scalar.Laboratory
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b τ C : ℝ} {χ : Test} {hχ : Completion χ} {u : Param} {H : Harmonics}

private theorem flatImage_of_signed (P : SeedDiamondRawInputs e 0 τ b)
    (hχ : Completion χ) (hz : Seed c χ (0,u.2) 0)
    (A : Dirichlet.StationaryEnergy c) (hLift : e.lift = A.lift)
    (I : Band) (hI : 2*I.center = b) :
    let D := P.realize hχ hz
    FacePolarCertified D → StationConeControl D → StationEquatorFamily D →
    ∀ V : Inverse H D false C, ∀ ζ : ℂ, ∀ F (hF : completed D.B F),
      ζ • faceOneBodyOfAmp (V.f F) (V.norm F hF).1 ∈ stationFlatSpace c I D.B ζ := by
  intro D hCert hc E V ζ
  obtain ⟨W,U,_,hRead,_⟩ := stationMaster_density P hχ hz V.strict
    (fun _ => ⟨rfl,rfl⟩) hCert hc E
  apply stationWardClosure V ζ _ (stationFlatSpace_closed _ _ _ _)
  intro J hJ
  let j : StationCompactSource D := ⟨J,hJ⟩
  have hU := (stationFlat_incident_image P hχ hz A hLift I hI hCert hc W j (U j)
    (hRead j modes)).2 ζ
  have hf := (V.norm _ (V.trace J hJ).1.1).1
  have he : V.f (V.read J) =ᵐ[volume] W.incident j :=
    stationDual_unique hf (W.incident_valid j) (V.trace J hJ).2.2 (W.dual j.slab)
  have hOne : faceOneBodyOfAmp (V.f (V.read J)) hf =
      faceOneBodyOfAmp (W.incident j) (W.incident_valid j) :=
    Subtype.ext (ampLp_congr hf (W.incident_valid j) he)
  rw [hOne]
  exact hU

/-- The inclusion needs only the marked vacuum diamond and the original
registration. It applies also when the inverse has chosen other representatives
of its compact sources. The marking band fixes the physical tip phase. -/
theorem SeedBox.vacuum_image (B : SeedBox e hχ b τ u)
    (G : EinsteinFlow c) (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (hRadius : e.radius ≤ G.base.radius) (ht : e.time ≤ G.time)
    {M : ℝ} (hGreen : QG.Scalar.Integration.SignedGreen G e M) (hτ : 0 < τ)
    {D : Diamond e b 0} (hd : HEq D (B.D (0,u.2))) (V : Inverse H D false C)
    (I : Band) (hI : 2*I.center = b) (ζ : ℂ) :
    ∀ F (hF : completed D.B F),
      ζ • faceOneBodyOfAmp (V.f F) (V.norm F hF).1 ∈ stationFlatSpace c I D.B ζ := by
  have hz := (B.label _ B.reference).trans (seedLabel_zero_strength χ u.2)
  have hCert := B.certified _ B.reference
  have hSlab := B.slab (0,u.2)
  obtain ⟨P,hSeed,hP⟩ := B.raw _ B.reference
  rw [← hP] at hCert hSlab hd
  clear hP
  generalize B.z (0,u.2) = z at hz P hSeed hCert hSlab hd
  subst z
  have hD := eq_of_heq hd
  subst D
  obtain ⟨δ,hδ,hTime,hCtrl⟩ := stationConeControl_small G hFlow hLift ht hτ
  obtain ⟨a,ha,hEquator⟩ := stationEquator_sources G hLift hRadius hGreen
  have hZero : xNorm 6 (energyData c 0) = 0 := by rw [energyData_zero,xNorm_zero]
  have hSmall := hZero.trans_lt hδ.1
  obtain ⟨E⟩ := hEquator _ hτ hSlab (stationProbe_vacuum_strip e χ hτ)
    (hZero.trans_lt ha) hδ hTime hSmall
  exact flatImage_of_signed (u := u) P hχ hSeed G.base hLift I hI
    hCert (hCtrl _ hSlab hSmall) E V ζ

end QG.Scalar.Measurements.Stations
