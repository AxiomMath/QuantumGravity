import QG.Scalar.Measurements.Stations.AngularModes.StationDegreeTensor
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureScreenCoordinates

/-! Radial integrability of the literal coefficients of a finite angular witness. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open QG.Canonical.StationPlacement QG.Canonical.StationSources QG.Scalar.Laboratory QG.Scalar.Records
open QG.Scalar.Evaporation.TerminalAngularTranslation
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open Barriers (modes)
open private StationBandIndex stationBandMode stationBandMode_injective
  from QG.Scalar.Measurements.Stations.AngularModes.StationDegreeTensor
open private bandApproximation from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularGram
open private dialScreenPoint from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private polarPoint from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularTranslation
open private tip_polar_radius from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTipMomentum
open private tipChart_factor tipFactor tip_pull_ae from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureScreenPolar
open private ae_radius_section from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureScreenCoordinates
open private solidModeVector_memLp from QG.Scalar.BlackHoles.Records.Outgoing.SolidAngleModes

set_option autoImplicit false

/-- The polar half-density of every retained mode is in Lebesgue `L²` on
the positive radial axis whenever the full witness is a valid amplitude. -/
theorem stationSpherical_coeff (A : Annulus)
    (c : (l : ℕ) → Fin (2*l+1) → ℝ → ℂ)
    (hf : Amplitude (bandApproximation modes A c)) (j : StationBandIndex A) :
    MemLp ((Ioi (0:ℝ)).indicator (fun r => (r:ℂ) * c j.1.val j.2 r)) 2 volume := by
  let f := bandApproximation modes A c
  let v := dialScreenPoint f hf
  let J := stationBandMode A
  let a (r : Ioi (0:ℝ)) (k : StationBandIndex A) := -Complex.I * ((r.val:ℂ) * c k.1.val k.2 r.val)
  have hChart (n : Angle) (r : Ioi (0:ℝ)) :
      areaEnclosureTipChart 0 f (n, r) = ∑ k, a r k • solidModeVector modes (J k) n := by
    have hRadius : ‖polarPoint (n, r)‖ = r.val := tip_polar_radius _
    have hDirection : direction (polarPoint (n, r)) = n.val := by
      rw [direction, hRadius]
      change r.val⁻¹ • (r.val • n.val) = n.val
      rw [smul_smul, inv_mul_cancel₀ r.property.ne', one_smul]
    have hPack : packFrame f (polarPoint (n, r)) =
        ∑ k : StationBandIndex A, c k.1.val k.2 r.val • solidModeVector modes (J k) n := by
      simp only [packFrame, solidModeVector, ← WithLp.toLp_smul, ← WithLp.toLp_sum, Fintype.sum_sigma]
      apply congrArg (WithLp.toLp 2)
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      cases i <;> simp [f, bandApproximation, hRadius, hDirection, J, stationBandMode,
        BH.angularFiber, Finset.univ_eq_attach]
    rw [tipChart_factor, hPack, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [smul_smul]
      simp [tipFactor, a, mul_assoc]
  have hMode (k : StationBandIndex A) :
      (solidModeLp modes (J k) : Angle → RealFrameFibre) =ᵐ[solid] solidModeVector modes (J k) :=
    (solidModeVector_memLp modes (J k)).coeFn_toLp
  have hOrth : Orthonormal ℂ (fun k => solidModeLp modes (J k)) :=
    (solidModeLp_orthonormal modes).comp J (stationBandMode_injective A)
  have hAngular (r : Ioi (0:ℝ)) :
      solidModeCoefficient modes (J j) (fun n => ∑ k, a r k • solidModeVector modes (J k) n) = a r j := by
    let S := ∑ k, a r k • solidModeLp modes (J k)
    have hScaled (k : StationBandIndex A) :
        ((a r k • solidModeLp modes (J k) : Lp RealFrameFibre 2 solid) : Angle → RealFrameFibre)
          =ᵐ[solid] fun n => a r k • solidModeVector modes (J k) n :=
      (Lp.coeFn_smul (a r k) (solidModeLp modes (J k))).trans
        ((hMode k).mono fun n hn => by simp only [Pi.smul_apply, hn])
    have hS : (S : Angle → RealFrameFibre) =ᵐ[solid] fun n => ∑ k, a r k • solidModeVector modes (J k) n := by
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun k => a r k • solidModeLp modes (J k)),
        ae_all_iff.mpr hScaled] with n hn hk
      exact hn.trans (Finset.sum_congr rfl fun k _ => hk k)
    calc
      _ = ⟪solidModeLp modes (J j), S⟫_ℂ := by
        rw [solidModeCoefficient, L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hMode j, hS] with n hn hSn
        rw [hn, hSn]
      _ = _ := hOrth.inner_right_fintype (a r) j
  have hRep : frameRep (v : RealFrameAmbient) =ᵐ[volume] f := frameRep_ampLp hf
  have hTip : areaEnclosureTipChart 0 (frameRep (v : RealFrameAmbient)) =ᵐ[radialAngularMeasure]
      areaEnclosureTipChart 0 f := by
    filter_upwards [tip_pull_ae hRep] with p hp
    simp only [tipChart_factor, packFrame, hp]
  let Z := areaEnclosureScreenCoordinates 0 v (J j)
  have hRead : (Z : Ioi (0:ℝ) → ℂ) =ᵐ[areaRadialMeasure] fun r => a r j := by
    filter_upwards [areaEnclosureScreenCoordinates_apply_ae 0 v (J j), ae_radius_section hTip]
      with r hr hSlice
    change areaEnclosureScreenCoordinates 0 v (J j) r = a r j
    rw [hr, ← hAngular r, solidModeCoefficient, solidModeCoefficient]
    apply integral_congr_ae
    filter_upwards [hSlice] with n hn
    rw [hn, hChart]
  have hRadial : MemLp (fun r : Ioi (0:ℝ) => (r.val:ℂ) * c j.1.val j.2 r.val) 2 areaRadialMeasure := by
    refine (((Lp.memLp Z).ae_eq hRead).const_mul Complex.I).ae_eq (.of_forall fun r => ?_)
    simp [a, ← mul_assoc]
  rw [memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet,
    ← map_comap_subtype_coe measurableSet_Ioi,
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi).memLp_map_measure_iff]
  exact hRadial

end QG.Scalar.Measurements.Stations
