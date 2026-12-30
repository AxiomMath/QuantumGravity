import QG.Scalar.Measurements.NullFaces.Flux.StationProbeEven
import QG.Scalar.Measurements.NullFaces.Flux.StationFluxHigh
import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxRimHigh

/-! The high even mixed endpoint with a compact first source. -/

noncomputable section

open Filter Matrix MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (completeIn polarB polarM rawEven)
open QG.Scalar.Barriers (modes)
open scoped ContDiff Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private highEnergy_a from QG.Scalar.Measurements.NullFaces.Flux.SeedHighEnergyCoefficients
open private seedFluxEven_det_pos from QG.Scalar.Measurements.NullFaces.Flux.SeedFluxEven

set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem probeHigh_boundary_pair (B M : Block2) (t s w : Duo) :
    -dot2 (B.mulVec t) (w - B.mulVec s) +
      dot2 t ((M - B.transpose * B).mulVec s) =
    dot2 t (M.mulVec s - B.transpose.mulVec w) := by
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
  simp only [dot2, Fin.sum_univ_two, Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  ring

theorem SeedDiamondRawInputs.stationProbeHigh
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    FacePolarCertified D →
    ∀ {Ju Ru Au Jv Rv Av : Source}, completeIn D Ju →
      Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
      Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
      ∀ (U : SeedMasterMove P hχ hz (Au-Ru)) (V : SeedMasterMove P hχ hz (Av-Rv)),
        let u := movePoints D.g D.field (Au-Ru) U.ξ
        let v := movePoints D.g D.field (Av-Rv) V.ξ
        ∀ (j k : ModeIndex), j.type = .scalar → k.type = .polar → 2 ≤ j.degree →
          j.degree = k.degree → j.component.val = k.component.val →
          let raw := fun i => ∫ r in Ioc 0 D.rim,
            stationFluxLowSkew (stationFluxMode D u i) (stationFluxMode D v i) r
          let skew := stationProbeSkew D (U.read modes) (V.read modes)
          (raw j + raw k) - (skew j + skew k) =
            stationProbeEven D v (P.polarLieCoordinate U.ξ) j := by
  intro D hD Ju Ru Au Jv Rv Av hJu hRu hAu hRv hAv U V u v j k hj hk hHigh hd hc raw skew
  let Y := seedTraceRawEven P U.K U.E modes
  let Z := seedTraceRawEven P V.K V.E modes
  have hTrace {h : Source} (T : SeedMasterMove P hχ hz h) (i : ModeIndex) :
      let F := seedTraceRawEven P T.K T.E modes i
      let w := movePoints D.g D.field h T.ξ
      F 0 = 0 ∧ (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m F r) ∧
        ∀ r ∈ Ioc 0 D.rim, F =ᶠ[𝓝 r] rawEven D modes w i := by
    refine ⟨(P.traceRawEven_vertex (E := T.E) T.metricSmooth modes i).1, ?_, ?_⟩
    · intro r hr m
      exact P.traceRawEven_smoothAt T.metricSmooth T.onCut modes i hr m
    · intro r hr
      exact P.traceRawEven_agrees hχ hz _ T.K T.E T.metric T.scalar modes i hr
  have hY := hTrace U
  have hZ := hTrace V
  have hFlux := P.stationFluxHigh_integral hχ hz hD (Au-Ru) u (Av-Rv) v Y Z hY hZ
    j k hj hk hHigh hd hc
  let a := angular j
  let R := D.rim
  let X := P.polarLieCoordinate U.ξ
  let t : Duo := ![seedPolarLieY modes j X (0,R),seedPolarLieAlpha modes j X (0,R)]
  have hr : R ∈ Ioc 0 D.rim := ⟨P.rim_pos, le_rfl⟩
  have hr' : R ∈ Icc 0 D.rim := Ioc_subset_Icc_self hr
  have ha : 2 < a := by linarith [highEnergy_a j hHigh]
  have hM : IsUnit (polarM D a R).det :=
    isUnit_iff_ne_zero.mpr (seedFluxEven_det_pos P hχ hz hD j hHigh hr).ne'
  obtain ⟨hRaw, hMomentum⟩ := P.signedGreen_rimOrbit_explicit hχ hz
    hJu hRu hAu U.gauge U.bondi modes j ha
  have hPrimitiveY := P.signedGreen_projectedMomentum_eq_primitive hχ hz
    hRu hAu U.gauge U.bondi modes j ha (hY j).2.1 (hY j).2.2 hr'
  have hPrimitiveZ := P.signedGreen_projectedMomentum_eq_primitive hχ hz
    hRv hAv V.gauge V.bondi modes j ha (hZ j).2.1 (hZ j).2.2 hr'
  have hExtY := seedPolarMomentum_eqOn D a (fun s hs => ((hY j).2.2 s hs).deriv_eq) hr'
  have hExtZ := seedPolarMomentum_eqOn D a (fun s hs => ((hZ j).2.2 s hs).deriv_eq) hr'
  have hNY : seedPolarMomentum D a (Y j) R = (polarM D a R).mulVec t :=
    hExtY.trans (hPrimitiveY.symm.trans hMomentum)
  have hShiftY : seedFluxEvenShift D a (Y j) R = t := by
    rw [seedFluxEvenShift, hNY, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]
  have hShiftZ : (polarM D a R).mulVec (seedFluxEvenShift D a (Z j) R) =
      seedProjectedMomentum D modes j v R := by
    rw [seedFluxEvenShift, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]
    exact hExtZ.trans hPrimitiveZ.symm
  have hRawY : Y j R = (polarB D a R).mulVec t := ((hY j).2.2 R hr).eq_of_nhds.trans hRaw
  have hRawZ : Z j R = rawEven D modes v j R := ((hZ j).2.2 R hr).eq_of_nhds
  have hReadY : seedFluxEvenRead D a (Y j) R = 0 := by
    rw [seedFluxEvenRead, hShiftY, hRawY, sub_self]
  have hZero (w : Duo) : dot2 0 w = 0 := by simp [dot2]
  calc
    _ = seedFluxEvenBoundary D a (Y j) (Z j) R := hFlux
    _ = stationProbeEven D v X j := by
      simp only [seedFluxEvenBoundary, hReadY, hShiftY, hZero, zero_sub]
      rw [seedFluxEvenRead, probeHigh_boundary_pair, hShiftZ, hRawZ]
      rfl

end QG.Scalar.Laboratory
