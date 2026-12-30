import QG.Scalar.Measurements.NullFaces.Flux.StationProbeHigh
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeLow
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeOdd
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeSplit
import QG.Scalar.Measurements.NullFaces.Flux.StationFluxRimSum

/-! The mixed scalar series after removal of the tensor endpoint in each mode. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param ModeIndex Profile Duo angular movePoints tensorT energyDomain)
open QG.Canonical.Null (Strict completeIn NullData rawEven oddProfile φr φu)
open QG.Scalar.Barriers (modes)
open scoped Topology

namespace QG.Scalar.Laboratory

open private stationFluxRimSum_group stationFluxRimSwap stationFluxRimSwap_scalar
  from QG.Scalar.Measurements.NullFaces.Flux.StationFluxRimSum
open private seedPhysicalAffineRead_eval from QG.Scalar.Measurements.NullFaces.MasterFields.SeedPhysicalPolarRead
open private lowRim_polarA_zero from QG.Scalar.Measurements.NullFaces.Flux.SeedLowRimLocal
open private stationFluxHigh_raw_eq from QG.Scalar.Measurements.NullFaces.Flux.StationFluxHigh

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- With the tensor endpoint removed, only the grouped scalar series remains. -/
theorem SeedDiamondRawInputs.stationProbeGroup {C : ℝ}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D C true → FacePolarCertified D →
    ∀ {Ju Ru Au Jv Rv Av : Source}, completeIn D Ju →
      Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
      Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
      ∀ (U : SeedMasterMove P hχ hz (Au-Ru)) (V : SeedMasterMove P hχ hz (Av-Rv)),
        let u := movePoints D.g D.field (Au-Ru) U.ξ
        let v := movePoints D.g D.field (Av-Rv) V.ξ
        let R := D.rim
        let X := P.polarLieCoordinate U.ξ
        let Y := seedTraceRawEven P V.K V.E modes
        let F := U.read modes
        let G := V.read modes
        NullData D modes true (Au-Ru) F → energyDomain true D.B F →
        ∀ L : ℝ, HasSum (fun j : ModeIndex =>
          (∫ r in Ioc 0 R, stationFluxLowSkew (stationFluxMode D u j) (stationFluxMode D v j) r) -
            stationProbeSkew D F G j -
            (if j.type = .scalar then 0 else stationFluxMode D u j R * tensorT (stationFluxMode D v j) R)) L →
          HasSum (fun j : ModeIndex => if j.type = .scalar then
            let α := seedPolarLieAlpha modes j X (0,R)
            let β := seedPolarLieBeta modes j X (0,R)
            let Z := rawEven D modes v j R
            let N := seedProjectedMomentum D modes j v R
            α * (N 1 - R*φu D R*Z 1) +
              β * (2/R * (∫ r in Ioc 0 R, r^2 * φr D r * deriv (Y j) r 1) - R*φr D R*Z 1)
            else 0) L := by
  intro D hStrict hCert Ju Ru Au Jv Rv Av hJu hRu hAu hRv hAv U V u v R X Y F G hF hE L hSum
  let raw (j : ModeIndex) := ∫ r in Ioc 0 R,
    stationFluxLowSkew (stationFluxMode D u j) (stationFluxMode D v j) r
  let skew := stationProbeSkew D F G
  let tensor (j : ModeIndex) := if j.type = .scalar then 0
    else stationFluxMode D u j R * tensorT (stationFluxMode D v j) R
  let f (j : ModeIndex) := raw j - skew j - tensor j
  let w (j : ModeIndex) :=
    let α := seedPolarLieAlpha modes j X (0,R)
    let β := seedPolarLieBeta modes j X (0,R)
    let Z := rawEven D modes v j R
    let N := seedProjectedMomentum D modes j v R
    α * (N 1 - R*φu D R*Z 1) +
      β * (2/R * (∫ r in Ioc 0 R, r^2 * φr D r * deriv (Y j) r 1) - R*φr D R*Z 1)
  have hR : 0 < R := P.rim_pos
  have hSplit (j : ModeIndex) : stationProbeEven D v X j =
      rawEven D modes u j R 0 * tensorT (fun r => rawEven D modes v j r 0) R + w j := by
    simpa only [w, add_assoc] using P.stationProbeSplit hχ hz hJu hRu hAu hRv hAv U V j
  refine stationFluxRimSum_group (f := f) (w := w) hSum ?_ ?_ ?_
  · intro j hj
    let a := stationProbeAction D F j
    let g (r : ℝ) := Real.sqrt c.hbar * oddProfile D modes (Av-Rv).1 j r
    have hSkew : skew j = ∫ r in Ioc 0 R, a r * deriv g r - deriv a r * g r := by
      change (∫ r in Ioc 0 R, stationFluxLowSkew a (stationProbeAction D G j) r) = _
      rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      have hGerm : stationProbeAction D G j =ᶠ[𝓝 r] g := by
        filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
        change Real.sqrt c.hbar * seedPhysicalAffineRead D modes (Av-Rv) v Y j (D.affine s) = _
        rw [seedPhysicalAffineRead_eval D modes (Av-Rv) v Y j (Ioo_subset_Ioc_self hs), ite_eq_left hj]
      simp only [stationFluxLowSkew, hGerm.eq_of_nhds, hGerm.deriv_eq]
    have hOdd := P.stationProbeOdd hχ hz hJu hRu hAu hRv hAv U V hF hE j hj
    change raw j = stationFluxMode D u j R * tensorT (stationFluxMode D v j) R +
      (∫ r in Ioc 0 R, a r * deriv g r - deriv a r * g r) at hOdd
    have hTensor : tensor j = stationFluxMode D u j R * tensorT (stationFluxMode D v j) R := by
      simp [tensor, hj]
    change raw j - skew j - tensor j = 0
    rw [hOdd, hSkew, hTensor]
    ring
  · intro j hj hd
    have hLow := P.stationProbeLow hχ hz hStrict hJu hRu hAu hRv hAv U V j hj hd
    change raw j - skew j = stationProbeEven D v X j at hLow
    have hFirst : rawEven D modes u j R 0 = 0 := by
      simp [rawEven, lowRim_polarA_zero (c := c) j hd]
    have hTensor : tensor j = 0 := ite_eq_left hj
    change raw j - skew j - tensor j = w j
    rw [hTensor, sub_zero, hLow, hSplit, hFirst, zero_mul, zero_add]
  · intro j hj hd
    let k := stationFluxRimSwap j
    obtain ⟨hk,hDegree,hComponent⟩ := stationFluxRimSwap_scalar hj hd
    have hRawU : rawEven D modes u k = rawEven D modes u j :=
      stationFluxHigh_raw_eq D u hDegree.symm hComponent.symm
    have hRawV : rawEven D modes v k = rawEven D modes v j :=
      stationFluxHigh_raw_eq D v hDegree.symm hComponent.symm
    have hu : stationFluxMode D u k R = rawEven D modes u j R 0 := by
      rw [stationFluxMode_eq_rawEven_polar D u hk hR.ne', hRawU]
    have hv (r : ℝ) (hr : r ∈ Ioc 0 R) :
        stationFluxMode D v k r = rawEven D modes v j r 0 := by
      rw [stationFluxMode_eq_rawEven_polar D v hk hr.1.ne', hRawV]
    have hT : tensorT (stationFluxMode D v k) R =
        tensorT (fun r => rawEven D modes v j r 0) R := by
      have hInt : (∫ r in (0 : ℝ)..R, stationFluxMode D v k r) =
          ∫ r in (0 : ℝ)..R, rawEven D modes v j r 0 :=
        intervalIntegral.integral_congr_Ioo_of_le hR.le fun r hr => hv r (Ioo_subset_Ioc_self hr)
      simp only [tensorT, hv R ⟨hR,le_rfl⟩, hInt]
    have hTensorJ : tensor j = 0 := ite_eq_left hj
    have hTensorK : tensor k =
        rawEven D modes u j R 0 * tensorT (fun r => rawEven D modes v j r 0) R := by
      have hk' : k.type = .polar := hk
      simp [tensor, hk', hu, hT]
    have hHigh := P.stationProbeHigh hχ hz hCert hJu hRu hAu hRv hAv U V
      j k hj hk hd hDegree.symm hComponent.symm
    change (raw j + raw k) - (skew j + skew k) = stationProbeEven D v X j at hHigh
    change (raw j - skew j - tensor j) + (raw k - skew k - tensor k) = w j
    rw [hTensorJ, hTensorK]
    linarith only [hHigh.trans (hSplit j)]

end QG.Scalar.Laboratory
