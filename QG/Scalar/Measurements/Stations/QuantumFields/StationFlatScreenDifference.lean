import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatScreenBase
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatScreenRay
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatScreenTransport

/-! The displaced Ward field and the matched family solve the same two null constraints. -/

noncomputable section
open Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Diamond Bondi polarGauge tangentBlock tangentMix)
open QG.Scalar.Geometry.Dirichlet (StationaryEnergy)
open scoped Topology ContDiff InnerProductSpace

namespace QG.Scalar.Laboratory

open private stationFlatScreen_chart stationFlatScreen_moved_pair
  from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatScreenBase
open private stationFlatScreen_matched_rr from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatScreenRay
open private stationFlatScreen_radial_null stationFlatScreen_tangent_ratio
  from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatScreenTransport
open private rayCap rayDisplacement_contDiffOn_cap rayDisplacement_tip_eq_zero
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleVertex
open private rayDisplacement rayDisplacement_contDiffAt rayDisplacement_affine_hasDerivAt
  from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleDisplacement
open private screenAxis freeVariationTensor from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private screenAxis_tangent from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleScreenOde

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b τ : ℝ} {χ : Test} {θ : ℝ} {z : Amp} {I : Band} {U : ℝ → Rays}

private def stationFlatScreenPoint (b : ℝ) (p : Space3 × ℝ) : Four :=
  (b-p.2,p.2 • p.1)

private def stationFlatScreenDifference (b : ℝ) (U : ℝ → Rays)
    (ξ : Four → Four) (q₀ : Four) (p : Space3 × ℝ) : Four :=
  (ξ (stationFlatScreenPoint b p) - rayDisplacement U p) - q₀

private theorem stationFlatScreenDifference_angular {ξ : Four → Four} {q₀ : Four}
    {n : Space3} {r : ℝ} (hn : 0 < ‖n‖) (hr : 0 < r)
    (hU : Canonical.FlatCone.RaysAt c I z U)
    (hξ : DifferentiableAt ℝ ξ (stationFlatScreenPoint b (n,r))) (X : Space3) :
    let J := fun m => rayDisplacement U (m,r)
    let Z := fun m => stationFlatScreenDifference b U ξ q₀ (m,r)
    HasFDerivAt Z
      (fderiv ℝ (fun m => ξ (stationFlatScreenPoint b (m,r))) n - fderiv ℝ J n) n ∧
    fderiv ℝ Z n X =
      fderiv ℝ ξ (stationFlatScreenPoint b (n,r)) (r • ((0,X) : Four)) - fderiv ℝ J n X := by
  intro J Z
  let L : Space3 →L[ℝ] Four :=
    r • ((0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3))
  have hp : HasFDerivAt (fun m => stationFlatScreenPoint b (m,r)) L n := by
    convert L.hasFDerivAt.const_add ((b-r,0) : Four) using 1
    funext m
    simp [stationFlatScreenPoint,L]
  have hJ : DifferentiableAt ℝ J n :=
    ((rayDisplacement_contDiffAt hU (n,r) hn hr).differentiableAt one_ne_zero).comp n
      (f := fun m : Space3 => (m,r)) (differentiableAt_id.prodMk (differentiableAt_const r))
  have hX := hξ.hasFDerivAt.comp n hp
  have h := (hX.sub hJ.hasFDerivAt).sub_const q₀
  change HasFDerivAt Z _ n at h
  refine ⟨?_, ?_⟩
  · change HasFDerivAt Z (fderiv ℝ (ξ ∘ fun m => stationFlatScreenPoint b (m,r)) n - fderiv ℝ J n) n
    rw [hX.fderiv]
    exact h
  · rw [h.fderiv]
    simp only [_root_.sub_apply,ContinuousLinearMap.comp_apply]
    congr 1

private theorem stationFlatScreenDifference_radial {ξ : Four → Four} {q₀ : Four}
    {n : Space3} {r : ℝ} (hn : 0 < ‖n‖) (hr : 0 < r)
    (hU : Canonical.FlatCone.RaysAt c I z U)
    (hξ : DifferentiableAt ℝ ξ (stationFlatScreenPoint b (n,r))) :
    HasDerivAt (fun t => stationFlatScreenDifference b U ξ q₀ (n,t))
      (fderiv ℝ ξ (stationFlatScreenPoint b (n,r)) (-1,n) -
        deriv (fun t => rayDisplacement U (n,t)) r) r := by
  have hp : HasDerivAt (fun t => stationFlatScreenPoint b (n,t)) (-1,n) r := by
    simpa only [stationFlatScreenPoint,one_smul] using
      ((hasDerivAt_id' r).const_sub b).prodMk ((hasDerivAt_id' r).smul_const n)
  have hJ := rayDisplacement_affine_hasDerivAt hU (n,r) hn hr
  rw [← hJ.deriv] at hJ
  exact ((hξ.hasFDerivAt.comp_hasDerivAt r hp).sub hJ).sub_const q₀

private theorem stationFlatScreen_ratio
    (P : SeedDiamondRawInputs e 0 τ b) (hχ : Completion χ) (hz : Seed c χ (0,θ) 0)
    (B : StationaryEnergy c) (hB : e.lift = B.lift) (w : Label) (hw : amplitude c.hbar w =ᵐ[volume] z)
    (hzA : Annular z) (hI : 2 * I.center = b) (hU : Canonical.FlatCone.RaysAt c I z U)
    (ξ : Four → Four) :
    let D := P.realize hχ hz
    let v := movePoints D.g D.field (faceWardVariation D w) ξ
    polarGauge D.q D.patch ξ v → Bondi D v.1 →
    ∃ q₀ : Four, let Z := stationFlatScreenDifference b U ξ q₀
      ∀ n : Space3, ‖n‖ = 1 → ∀ r ∈ Ioc 0 b, ∀ i : Axis,
      ⟪screenAxis n i,(Z (n,r)).2⟫_ℝ / r = ⟪screenAxis n i,(Z (n,b)).2⟫_ℝ / b := by
  intro D v hP hBondi
  obtain ⟨hSmooth,δ,hδ,C,_,shift,_,_,_,_,_,_,hTip⟩ := hP
  let Z := stationFlatScreenDifference b U ξ (shift 0)
  have hb : 0 < b := D.regular.2.2.2.2.1
  have hp (n : Space3) (hn : ‖n‖ = 1) : 0 < ‖n‖ := by rw [hn]; exact zero_lt_one
  have hξ (n : Space3) (hn : ‖n‖ = 1) (r : ℝ) (hr : r ∈ Ioc 0 b) :
      DifferentiableAt ℝ ξ (stationFlatScreenPoint b (n,r)) := by
    obtain ⟨ha,h⟩ := stationFlatScreen_chart P hχ hz r hr
    rw [show stationFlatScreenPoint b (n,r) = radialMap D.q (0,r) n from (h n).1.symm]
    exact (hSmooth _ ha n hn 1).differentiableAt one_ne_zero
  have hTipZ (n : Space3) (hn : ‖n‖ = 1) :
      Tendsto (fun t => Z (n,t)) (𝓝[>] 0) (𝓝 0) := by
    have hξt : Tendsto (fun t => ξ (stationFlatScreenPoint b (n,t)) - shift 0) (𝓝[>] 0) (𝓝 0) := by
      apply squeeze_zero_norm' (a := fun t => C*t)
      · filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hb)] with t ht
        have ht' : t ∈ Ioc 0 b := ⟨ht.1,ht.2.le.trans (min_le_right _ _)⟩
        have hc := (stationFlatScreen_chart P hχ hz t ht').2 n
        have h := (hTip (0,t) ⟨⟨neg_lt_zero.mpr hδ,hδ⟩,ht.1,ht.2.trans_le (min_le_left _ _)⟩ n hn).1
        change ‖ξ (radialMap D.q (0,t) n) - shift 0‖ ≤ C*t at h
        rw [hc.1] at h
        exact h
      · simpa only [mul_zero,id_eq] using tendsto_const_nhds.mul
          (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0))
    have hM : Tendsto (fun t : ℝ => (n,t)) (𝓝[>] 0) (𝓝[rayCap b] (n,0)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨(continuous_const.prodMk continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
      filter_upwards [Ioo_mem_nhdsGT hb] with t ht
      exact ⟨hp n hn, Ioo_subset_Icc_self ht⟩
    have hJ := ((rayDisplacement_contDiffOn_cap hU hb 0).continuousOn (n,0)
      ⟨hp n hn,le_rfl,hb.le⟩).tendsto.comp hM
    rw [rayDisplacement_tip_eq_zero hU hn] at hJ
    simpa only [Z,stationFlatScreenDifference,Function.comp_def,zero_sub,neg_zero,sub_sub,add_comm]
      using hξt.sub hJ
  have hR n hn r hr := stationFlatScreenDifference_radial (q₀ := shift 0)
    (hp n hn) hr.1 hU (hξ n hn r hr)
  have hA n hn r hr := stationFlatScreenDifference_angular (q₀ := shift 0)
    (hp n hn) hr.1 hU (hξ n hn r hr)
  have hRR (n : Space3) (hn : ‖n‖ = 1) (r : ℝ) (hr : r ∈ Ioc 0 b) :
      minkowski (-1,n) (deriv (fun t => Z (n,t)) r) = 0 := by
    obtain ⟨ha,hchart⟩ := stationFlatScreen_chart P hχ hz r hr
    obtain ⟨hpoint,hL,_⟩ := hchart n
    have h := (hBondi _ ha n hn).1
    rw [hpoint,hL] at h
    erw [stationFlatScreen_moved_pair B hB D w hw (hξ n hn r hr)] at h
    let m : Angle := ⟨n,mem_sphere_zero_iff_norm.mpr hn⟩
    have hJ := stationFlatScreen_matched_rr hzA hU m hr.1
    dsimp [m] at hJ
    rw [hI] at hJ
    erw [(hR n hn r hr).deriv]
    simp only [stationFlatScreenPoint, rayDisplacement, minkowski, Prod.fst_sub, Prod.snd_sub,
      inner_sub_right] at h hJ ⊢
    simp only [real_inner_comm n] at h hJ
    linarith only [h,hJ]
  have hMix (n : Space3) (hn : ‖n‖ = 1) (r : ℝ) (hr : r ∈ Ioc 0 b) (i : Axis) :
      minkowski (deriv (fun t => Z (n,t)) r) (r • ((0,screenAxis n i) : Four)) +
      minkowski (-1,n) (fderiv ℝ (fun m => Z (m,r)) n (screenAxis n i)) = 0 := by
    obtain ⟨ha,hchart⟩ := stationFlatScreen_chart P hχ hz r hr
    obtain ⟨hpoint,hL,hX⟩ := hchart n
    have h := (hBondi _ ha n hn).2.1 i
    unfold QG.Canonical.Null.tangentMix at h
    rw [hpoint,hL,hX] at h
    erw [stationFlatScreen_moved_pair B hB D w hw (hξ n hn r hr)] at h
    let m : Angle := ⟨n,mem_sphere_zero_iff_norm.mpr hn⟩
    have hJ := matchedSky_positionVariation_mixed hzA hU m
      (screenAxis_tangent n hn i) hr.1
    dsimp [m] at hJ
    rw [hI] at hJ
    erw [(hR n hn r hr).deriv,(hA n hn r hr (screenAxis n i)).2]
    simp [stationFlatScreenPoint, screenAxis, rayDisplacement, minkowski,
      inner_sub_left, inner_sub_right] at h hJ ⊢
    linarith only [h,hJ]
  have hRd (n : Space3) (hn : ‖n‖ = 1) (r : ℝ) (hr : r ∈ Ioc 0 b) :=
    (hR n hn r hr).differentiableAt
  exact ⟨shift 0, stationFlatScreen_tangent_ratio hRd (fun n hn r hr =>
    (hA n hn r hr 0).1.differentiableAt) (stationFlatScreen_radial_null hRd hTipZ hRR) hMix⟩

end QG.Scalar.Laboratory
