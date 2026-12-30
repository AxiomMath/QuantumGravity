import QG.Scalar.Measurements.Stations.Cells.StationCellZeroTime
import QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative
import QG.Scalar.Measurements.Stations.Waves.StationWaveStrip

/-! First derivative regularity of the time jets at the moving seam. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv angularSliceDeriv_eq from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private hasDerivAt_zeroAfter from QG.Scalar.Measurements.Stations.Cells.StationCellZeroTime
open private stationWaveTime_zero stationWaveTime_succ
  from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false

private theorem stationWaveInside_hasDerivAt {b : ℝ} {H : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hH : DifferentiableAt ℝ H p) (hFace : H (b-p.2,p.2) = 0)
    (hTime : p.1 = b-p.2 → angularSliceDeriv H p = 0) :
    HasDerivAt (fun t => stationWaveInside b H (t,p.2))
      (stationWaveInside b (angularSliceDeriv H) p) p.1 := by
  have hSlice : HasDerivAt (fun t => H (t,p.2)) (angularSliceDeriv H p) p.1 :=
    (hH.hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))).congr_deriv
        (angularSliceDeriv_eq hH).symm
  have hLt (t : ℝ) : t+p.2 < b ↔ t < b-p.2 := by
    constructor <;> intro ht <;> linarith only [ht]
  simpa only [stationWaveInside, hLt] using hasDerivAt_zeroAfter hSlice hFace hTime

private theorem stationWaveSeam_fderiv {b : ℝ} {H : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hH : DifferentiableAt ℝ H p) (hp : (b-p.2,p.2) = p)
    (hFace : ∀ᶠ x in 𝓝 p.2, H (b-x,x) = 0) (hTime : angularSliceDeriv H p = 0) :
    fderiv ℝ H p = 0 := by
  have hNormal : fderiv ℝ H p (1,0) = 0 := (angularSliceDeriv_eq hH).symm.trans hTime
  have hLine : HasDerivAt (fun x : ℝ => (b-x,x)) ((-1,1) : ℝ × ℝ) p.2 :=
    ((hasDerivAt_id' p.2).const_sub b).prodMk (hasDerivAt_id' p.2)
  have hFaceEq : (fun x => H (b-x,x)) =ᶠ[𝓝 p.2] (fun _ => 0) := hFace
  have hTangent : fderiv ℝ H p (-1,1) = 0 :=
    (hH.hasFDerivAt.comp_hasDerivAt_of_eq p.2 hLine hp.symm).deriv.symm.trans
      (hFaceEq.deriv_eq.trans (deriv_const p.2 0))
  apply ContinuousLinearMap.ext
  intro z
  have hDecomp : z = (z.1+z.2) • ((1,0) : ℝ × ℝ) + z.2 • ((-1,1) : ℝ × ℝ) := by
    ext <;> simp [smul_eq_mul]
  change fderiv ℝ H p z = 0
  conv_lhs => rw [hDecomp]
  simp only [map_add, map_smul, hNormal, hTangent, smul_zero, add_zero]

private theorem stationWaveInside_contDiffAt {b : ℝ} {H : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hNear : ∀ᶠ p in 𝓝 q, ContDiffAt ℝ 1 H p ∧
      (p.1 + p.2 = b → H p = 0 ∧ fderiv ℝ H p = 0)) :
    ContDiffAt ℝ 1 (stationWaveInside b H) q := by
  obtain ⟨U, hU, hOpen, hq⟩ := mem_nhds_iff.mp hNear
  let D (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ := if p.1 + p.2 < b then fderiv ℝ H p else 0
  have hSum : Continuous (fun p : ℝ × ℝ => p.1+p.2) := continuous_fst.add continuous_snd
  have hD : ContinuousOn D U := by
    apply ContinuousOn.if
    · rintro p ⟨hp, hBoundary⟩
      exact ((hU hp).2 (frontier_lt_subset_eq hSum continuous_const hBoundary)).2
    · intro p hp
      exact (((hU hp.1).1.fderiv_right (m := 0) (by simp)).continuousAt).continuousWithinAt
    · exact continuousOn_const
  apply (contDiffAt_succ_iff_hasFDerivAt (n := 0)).2
  refine ⟨D, ⟨U, hOpen.mem_nhds hq, ?_⟩, contDiffAt_zero.mpr ⟨U, hOpen.mem_nhds hq, hD⟩⟩
  intro p hp
  rcases lt_trichotomy (p.1+p.2) b with hlt | heq | hgt
  · have hBranch : stationWaveInside b H =ᶠ[𝓝 p] H :=
      (hSum.continuousAt.eventually (gt_mem_nhds hlt)).mono fun _ hy => ite_eq_left hy
    have hDiff := (hU hp).1.differentiableAt_one.hasFDerivAt
    simpa only [D, ite_eq_left hlt] using hDiff.congr_of_eventuallyEq hBranch
  · obtain ⟨hValue, hGrad⟩ := (hU hp).2 heq
    have hBranch : ¬p.1+p.2 < b := not_lt_of_ge heq.ge
    have hSmall : (fun v => H v) =o[𝓝 p] (fun v => v-p) := by
      simpa only [hValue, hGrad, zero_apply, sub_zero]
        using (hU hp).1.differentiableAt_one.hasFDerivAt.isLittleO
    rw [show D p = 0 from ite_eq_right hBranch]
    apply HasFDerivAt.of_isLittleO
    simp only [stationWaveInside, ite_eq_right hBranch, zero_apply, sub_zero]
    apply Asymptotics.IsLittleO.of_bound
    intro c hc
    filter_upwards [hSmall.bound hc] with v hv
    split_ifs
    · exact hv
    · exact (norm_zero : ‖(0 : ℝ)‖ = 0).le.trans (mul_nonneg hc.le (norm_nonneg _))
  · have hBranch : stationWaveInside b H =ᶠ[𝓝 p] (fun _ => 0) :=
      (hSum.continuousAt.eventually (lt_mem_nhds hgt)).mono
        fun _ hy => ite_eq_right (not_lt_of_ge hy.le)
    simpa only [D, ite_eq_right (not_lt_of_ge hgt.le)]
      using (hasFDerivAt_const (c := (0:ℝ)) (x := p)).congr_of_eventuallyEq hBranch

/-- The original trace jets control the first derivatives of every retained zero-extended jet. -/
theorem stationWaveSeam {b r : ℝ} {Y : ℝ × ℝ → ℝ} {d : ℕ}
    (hy : ContDiffAt ℝ (↑(d+2) : WithTop ℕ∞) Y (b-r,r))
    (hz : ∀ᶠ x in 𝓝 r, ∀ i ≤ d+1, stationWaveTime Y i (b-x,x) = 0)
    (j : ℕ) (hj : j ≤ d) :
    ContDiffAt ℝ 1 (stationWaveTime (stationWaveInside b Y) j) (b-r,r) ∧
      stationWaveTime (stationWaveInside b Y) j (b-r,r) = 0 := by
  have hSnd : Tendsto (Prod.snd : ℝ × ℝ → ℝ) (𝓝 (b-r,r)) (𝓝 r) :=
    continuous_snd.continuousAt
  have hReg (i : ℕ) (hi : i ≤ d) :
      ∀ᶠ p in 𝓝 (b-r,r), ContDiffAt ℝ 1 (stationWaveTime Y i) p := by
    filter_upwards [hy.eventually (ENat.natCast_ne_coe_top (d+2))] with p hp
    exact stationWaveTime_regular i 1 (hp.of_le (by exact_mod_cast (show 1+i ≤ d+2 by omega)))
  have hFormula (i : ℕ) (hi : i ≤ d) :
      stationWaveTime (stationWaveInside b Y) i =ᶠ[𝓝 (b-r,r)]
        stationWaveInside b (stationWaveTime Y i) := by
    induction i with
    | zero => simp only [stationWaveTime_zero, EventuallyEq.rfl]
    | succ i ih =>
      have hPrev := ih (Nat.le_of_succ_le hi)
      rw [stationWaveTime_succ]
      filter_upwards [eventually_eventually_nhds.mpr hPrev, hReg i (Nat.le_of_succ_le hi),
        hSnd.eventually hz] with p hPrevP hRegP hzP
      have hSlice : Tendsto (fun t : ℝ => (t,p.2)) (𝓝 p.1) (𝓝 p) :=
        (continuous_id.prodMk continuous_const).continuousAt
      change (stationWaveTime (stationWaveInside b Y) i) =ᶠ[𝓝 p]
        stationWaveInside b (stationWaveTime Y i) at hPrevP
      have hSliceEq : (fun t => stationWaveTime (stationWaveInside b Y) i (t,p.2)) =ᶠ[𝓝 p.1]
          (fun t => stationWaveInside b (stationWaveTime Y i) (t,p.2)) :=
        hPrevP.comp_tendsto hSlice
      rw [angularSliceDeriv, hSliceEq.deriv_eq]
      have hD := stationWaveInside_hasDerivAt hRegP.differentiableAt_one
        (hzP i (by omega)) (fun hp => by
          rw [← stationWaveTime_succ, ← show (b-p.2,p.2) = p from Prod.ext hp.symm rfl]
          exact hzP (i+1) (by omega))
      simpa only [stationWaveTime_succ] using hD.deriv
  have hGlued : ContDiffAt ℝ 1 (stationWaveInside b (stationWaveTime Y j)) (b-r,r) := by
    apply stationWaveInside_contDiffAt
    filter_upwards [hReg j hj, hSnd.eventually (eventually_eventually_nhds.mpr hz)] with p hRegP hzP
    refine ⟨hRegP, fun hp => ?_⟩
    have hp' : (b-p.2,p.2) = p := Prod.ext (by dsimp; linarith only [hp]) rfl
    have hTrace : ∀ᶠ x in 𝓝 p.2, stationWaveTime Y j (b-x,x) = 0 :=
      hzP.mono fun _ hy => hy j (hj.trans (Nat.le_succ d))
    have hNormal : angularSliceDeriv (stationWaveTime Y j) p = 0 := by
      rw [← stationWaveTime_succ, ← hp']
      exact (mem_of_mem_nhds hzP) (j+1) (Nat.succ_le_succ hj)
    have hTraceEq : (fun x => stationWaveTime Y j (b-x,x)) =ᶠ[𝓝 p.2] (fun _ => 0) := hTrace
    have hValue := hTraceEq.eq_of_nhds
    exact ⟨(congrArg (stationWaveTime Y j) hp'.symm).trans hValue,
      stationWaveSeam_fderiv hRegP.differentiableAt_one hp' hTrace hNormal⟩
  refine ⟨hGlued.congr_of_eventuallyEq (hFormula j hj), ?_⟩
  rw [(hFormula j hj).eq_of_nhds]
  simp only [stationWaveInside, sub_add_cancel, lt_irrefl, ite_false]

end QG.Scalar.Measurements.Stations
