import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatEndpoint
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatWronskian
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeFlux
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatScreen
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatCompletion
import QG.Scalar.Measurements.Area.Traces.Flat
import QG.Scalar.Fields.Returns.Laws.ClosingPulse
import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

/-! Duality between the marked compact Ward data and the annular matched skies. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory QG.Boson
open Barriers (modes)
open Geometry.Dirichlet (StationaryEnergy)
open private annular_screen_everywhere from QG.Scalar.Measurements.Area.Modular.AreaFlux
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b τ a : ℝ} {χ : Test} {I : Band}

/-- The marked radius and the affine cut length coincide. Only interior
agreement is used to identify the derivatives on the half-open cut. -/
private theorem stationFlat_rays (P : SeedDiamondRawInputs e 0 τ b)
    (hχ : Completion χ) (hz : Seed c χ (0,a) 0)
    (B : StationaryEnergy c) (hB : e.lift = B.lift) (hI : 2*I.center = b) :
    let D := P.realize hχ hz
    StationEquatorFamily D → ∀ z : Amp, Annular z →
      ∃ U, Canonical.FlatCone.RaysAt c I z U ∧
        ∃ w K R A, amplitude c.hbar w = z ∧
          Green c D.g D.field D.slab K R true ∧ Green c D.g D.field D.slab K A false ∧
          A-R = faceWardVariation D w ∧ ∃ V : SeedMasterMove P hχ hz (A-R),
            let v := movePoints D.g D.field (A-R) V.ξ
            ∀ j, deriv (transformShape (stationFluxMode D v) j) =ᵐ[volume.restrict (Ioc 0 D.rim)]
              deriv (Canonical.FlatCone.profile c modes z U j) := by
  intro D E z hzA
  obtain ⟨w,hw⟩ := Fields.annularAmplitude_exists_label c.quantum hzA
    (annular_screen_everywhere hzA)
  obtain ⟨U,hU⟩ := Area.Sky.annular_rays c I hzA
  obtain ⟨K,R,A,hR,hA,hW⟩ := E.probeGreen w
  obtain ⟨V⟩ := P.signedGreen_masterMove hχ hz hR hA
  refine ⟨U,hU,w,K,R,A,hw,hR,hA,hW,V,?_⟩
  intro v j
  have hScreen (r : ℝ) (hr : r ∈ Ioc 0 D.rim) :
      transformShape (stationFluxMode D v) j r = Canonical.FlatCone.profile c modes z U j r := by
    have hg : polarGauge D.q D.patch V.ξ v := V.gauge
    have hb : Bondi D v.1 := V.bondi
    have hv : v = movePoints D.g D.field (faceWardVariation D w) V.ξ :=
      congrArg (fun g => movePoints D.g D.field g V.ξ) hW
    rw [hv] at hg hb ⊢
    exact stationFlatScreen_profile P hχ hz B hB w (EventuallyEq.of_eq hw)
      hzA hI hU V.ξ hg hb j r ((P.vacuum_face hχ hz).rim ▸ hr)
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  apply EventuallyEq.deriv_eq
  filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
  exact hScreen s ⟨hs.1,hs.2.le⟩

private theorem stationFlat_restored {z : Label} {D : Diamond e b z}
    (E : StationEnergyFamily D false) (J : StationCompactSource D)
    (hW : Amplitude (toEnergy c (E.incident J))) :
    normAmp (toEnergy c (E.incident J)) = normAmp (E.v J.slab) := by
  have hv := Fields.X_zero_iff.mp ((E.core J.slab).1 0)
  have he : toEnergy c (E.incident J) =ᵐ[volume] -E.v J.slab := by
    filter_upwards [toEnergy_toAmp c (E.v J.slab)] with k hk
    change Real.sqrt (c.hbar * ‖k‖) • (-toAmp c (E.v J.slab) k) = -E.v J.slab k
    rw [smul_neg]
    exact congrArg Neg.neg hk
  rw [← ampLp_norm hW, ampLp_congr hW (amplitude_neg hv) he, ampLp_neg hv, norm_neg,
    ampLp_norm hv]

/-- The physical read is isometric in the unweighted norm. The restored
energy is half the characteristic energy in units of ℏ. Both values
come from the same signed solutions and displacement. -/
theorem stationFlat_incident_image (P : SeedDiamondRawInputs e 0 τ b)
    (hχ : Completion χ) (hz : Seed c χ (0,a) 0)
    (B : StationaryEnergy c) (hB : e.lift = B.lift) (I : Band) (hI : 2*I.center = b) :
    let D := P.realize hχ hz
    FacePolarCertified D → StationConeControl D →
    ∀ (E : StationEnergyFamily D false) (J : StationCompactSource D)
      (U : SeedMasterMove P hχ hz (E.A J.slab-E.R J.slab)),
      E.read modes J.val = U.read modes →
      (normAmp (E.incident J) = halfNorm (E.read modes J.val) ∧
        normAmp (E.v J.slab)^2 = c.hbar/2 * (energyForm false D.B (E.read modes J.val)).toReal) ∧
      ∀ ζ : ℂ, ζ • faceOneBodyOfAmp (E.incident J) (E.incident_valid J) ∈ stationFlatSpace c I D.B ζ := by
  intro D hCert hc E J U hRead
  have hVac := P.vacuum_face hχ hz
  have hd := stationProbe_vacuum_strip e χ (P.future_mem.1.trans P.future_mem.2)
  have hF := (E.trace J.val J.property).2 modes
  rw [hRead] at hF ⊢
  suffices h : (normAmp (E.incident J) = halfNorm (U.read modes) ∧
      Amplitude (toEnergy c (E.incident J)) ∧ normAmp (toEnergy c (E.incident J))^2 =
        c.hbar/2 * (energyForm false D.B (U.read modes)).toReal) ∧
      ∀ ζ : ℂ, ζ • faceOneBodyOfAmp (E.incident J) (E.incident_valid J) ∈ stationFlatSpace c I D.B ζ by
    exact ⟨⟨h.1.1,by rw [← stationFlat_restored E J h.1.2.1,h.1.2.2]⟩,h.2⟩
  refine stationFlat_synthesis_of_flux I D.regular.2.2.2.2.2.2.1 hF.2 (E.incident_valid J) ?_
  intro z hzA
  obtain ⟨Y,hY,w,K,R,A,hw,hR,hA,hW,V,hEq⟩ :=
    stationFlat_rays P hχ hz B hB hI E.toStationEquatorFamily z hzA
  obtain ⟨hRu,hAu,_⟩ := E.green J.slab
  obtain ⟨_,hs⟩ := stationProbe_modeSum P hχ hz hd hc E J U w hR hA hW V
  have hEnd := stationFlat_endpoint P hχ hz J.property hRu hAu hR hA U V
  have hWr (j : ModeIndex) := P.signedGreen_flatWronskian hχ hz hCert J.property hRu hAu hR hA
    U V hF.1 hF.2 j
  have hRadius : D.B = D.rim := hVac.affineLength.trans hVac.rim.symm
  rw [hRadius]
  refine ⟨Y,hY,fun j => (hWr j).1.congr (hEq j),?_⟩
  rw [hw] at hs
  have hSum := (hs.sub hEnd).div_const (2*Real.sqrt c.hbar)
  have hq := Real.sqrt_pos.mpr c.quantum
  have hCancel (p d : ℝ) :
      (2*c.hbar*p - d - -d)/(2*Real.sqrt c.hbar) = Real.sqrt c.hbar*p := by
    apply (div_eq_iff (by positivity : 2*Real.sqrt c.hbar ≠ 0)).mpr
    linear_combination -2*p * Real.sq_sqrt c.quantum.le
  rw [hCancel] at hSum
  refine hSum.congr_fun fun j => ?_
  rw [(hWr j).2,add_sub_cancel_left,mul_div_cancel_left₀ _ (by positivity)]
  exact integral_congr_ae ((hEq j).symm.mul (EventuallyEq.refl _ _))

/-- The unweighted and restored norms for the marked signed solution. -/
theorem stationFlat_incident (P : SeedDiamondRawInputs e 0 τ b)
    (hχ : Completion χ) (hz : Seed c χ (0,a) 0)
    (B : StationaryEnergy c) (hB : e.lift = B.lift) :
    let D := P.realize hχ hz
    FacePolarCertified D → StationConeControl D →
    ∀ (E : StationEnergyFamily D false) (J : StationCompactSource D)
      (U : SeedMasterMove P hχ hz (E.A J.slab-E.R J.slab)),
      E.read modes J.val = U.read modes →
      normAmp (E.incident J) = halfNorm (E.read modes J.val) ∧
        normAmp (E.v J.slab)^2 = c.hbar/2 * (energyForm false D.B (E.read modes J.val)).toReal := by
  intro D hCert hc E J U hRead
  have hb := P.radius_pos
  let I : Band := ⟨b/2,b/4,by constructor <;> linarith⟩
  have hI : 2 * I.center = b := by dsimp [I]; ring
  exact (stationFlat_incident_image P hχ hz B hB I hI hCert hc E J U hRead).1

end QG.Scalar.Measurements.Stations
