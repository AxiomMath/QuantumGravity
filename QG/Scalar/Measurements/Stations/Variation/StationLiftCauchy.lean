import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMixedSeries
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMixedSmooth
import QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

/-! Solve the flat principal-part wave equation with smooth equatorial Cauchy data. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  radial_angular_comm from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private stationWaveTime_succ stationWaveTime_zero
  from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false

private def stationLift_null (z : ℝ × ℝ) : ℝ × ℝ := (z.2 + z.1, z.2 - z.1)

private theorem stationLift_null_smooth : ContDiff ℝ ∞ stationLift_null :=
  (contDiff_snd.add contDiff_fst).prodMk (contDiff_snd.sub contDiff_fst)

private theorem stationLift_null_deriv {U : ℝ × ℝ → ℝ} (hU : ContDiff ℝ ∞ U)
    (z : ℝ × ℝ) :
    angularSliceDeriv (U ∘ stationLift_null) z =
      angularSliceDeriv U (stationLift_null z) - radialSliceDeriv U (stationLift_null z) ∧
    radialSliceDeriv (U ∘ stationLift_null) z =
      angularSliceDeriv U (stationLift_null z) + radialSliceDeriv U (stationLift_null z) := by
  have hU' := hU.differentiable (by simp) (stationLift_null z)
  have ht : HasDerivAt (fun t => stationLift_null (t,z.2)) ((1 : ℝ),-1) z.1 := by
    simpa only [stationLift_null, zero_add, zero_sub] using
      (((hasDerivAt_const z.1 z.2).fun_add (hasDerivAt_id' z.1)).prodMk
        ((hasDerivAt_const z.1 z.2).fun_sub (hasDerivAt_id' z.1)))
  have hr : HasDerivAt (fun r => stationLift_null (z.1,r)) ((1 : ℝ),1) z.2 := by
    simpa only [stationLift_null, add_zero, sub_zero] using
      (((hasDerivAt_id' z.2).fun_add (hasDerivAt_const z.2 z.1)).prodMk
        ((hasDerivAt_id' z.2).fun_sub (hasDerivAt_const z.2 z.1)))
  constructor
  · change deriv (U ∘ fun t => stationLift_null (t,z.2)) z.1 = _
    rw [(hU'.hasFDerivAt.comp_hasDerivAt z.1 ht).deriv,
      show ((1,-1) : ℝ × ℝ) = ((1,0) : ℝ × ℝ) - (0,1) by ext <;> norm_num,
      map_sub, angularSliceDeriv_eq hU', radialSliceDeriv_eq hU']
  · change deriv (U ∘ fun r => stationLift_null (z.1,r)) z.2 = _
    rw [(hU'.hasFDerivAt.comp_hasDerivAt z.2 hr).deriv,
      show ((1,1) : ℝ × ℝ) = ((1,0) : ℝ × ℝ) + (0,1) by ext <;> norm_num,
      map_add, angularSliceDeriv_eq hU', radialSliceDeriv_eq hU']

private theorem stationLift_null_wave {U : ℝ × ℝ → ℝ} (hU : ContDiff ℝ ∞ U)
    (z : ℝ × ℝ) :
    angularSliceDeriv (angularSliceDeriv (U ∘ stationLift_null)) z -
      radialSliceDeriv (radialSliceDeriv (U ∘ stationLift_null)) z =
      -4 * angularSliceDeriv (radialSliceDeriv U) (stationLift_null z) := by
  let X := angularSliceDeriv U
  let Y := radialSliceDeriv U
  let a := stationLift_null z
  have hDU : ContDiff ℝ ∞ (fderiv ℝ U) := hU.fderiv_right (by simp)
  have hX : ContDiff ℝ ∞ X := by
    rw [show X = fun w => fderiv ℝ U w (1,0) from
      funext fun w => angularSliceDeriv_eq (hU.differentiable (by simp) w)]
    exact hDU.clm_apply contDiff_const
  have hY : ContDiff ℝ ∞ Y := by
    rw [show Y = fun w => fderiv ℝ U w (0,1) from
      funext fun w => radialSliceDeriv_eq (hU.differentiable (by simp) w)]
    exact hDU.clm_apply contDiff_const
  have hTime : angularSliceDeriv (U ∘ stationLift_null) = (X - Y) ∘ stationLift_null :=
    funext fun w => (stationLift_null_deriv hU w).1
  have hRadial : radialSliceDeriv (U ∘ stationLift_null) = (X + Y) ∘ stationLift_null :=
    funext fun w => (stationLift_null_deriv hU w).2
  rw [hTime, hRadial, (stationLift_null_deriv (U := X - Y) (hX.sub hY) z).1,
    (stationLift_null_deriv (U := X + Y) (hX.add hY) z).2]
  change angularSliceDeriv (X - Y) a - radialSliceDeriv (X - Y) a -
    (angularSliceDeriv (X + Y) a + radialSliceDeriv (X + Y) a) =
    -4 * angularSliceDeriv Y a
  have hXd := hX.differentiable (by simp) a
  have hYd := hY.differentiable (by simp) a
  have hComm : radialSliceDeriv X a = angularSliceDeriv Y a :=
    radial_angular_comm ((hU.contDiffAt (x := a)).of_le (by simp))
  rw [angularSliceDeriv_eq (hXd.sub hYd), radialSliceDeriv_eq (hXd.sub hYd),
    angularSliceDeriv_eq (hXd.add hYd), radialSliceDeriv_eq (hXd.add hYd),
    fderiv_sub hXd hYd, fderiv_add hXd hYd]
  simp only [sub_apply, add_apply,
    ← angularSliceDeriv_eq hXd, ← angularSliceDeriv_eq hYd,
    ← radialSliceDeriv_eq hXd, ← radialSliceDeriv_eq hYd, hComm]
  ring

theorem stationLift_cauchy {V : ℝ × ℝ → ℝ} (hV : ContDiff ℝ ∞ V)
    {f p : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p) :
    ∃ W : ℝ × ℝ → ℝ, ContDiff ℝ ∞ W ∧ (∀ x, stationWaveResidual V W x = 0) ∧
      ∀ r, W (0,r) = f r ∧ stationWaveTime W 1 (0,r) = p r ∧
        (f =ᶠ[𝓝 r] 0 → p =ᶠ[𝓝 r] 0 → W =ᶠ[𝓝 (0,r)] 0) := by
  let invNull (z : ℝ × ℝ) : ℝ × ℝ := ((z.1-z.2)/2, (z.1+z.2)/2)
  have hInv : ContDiff ℝ ∞ invNull := by unfold invNull; fun_prop
  have hInverse (z : ℝ × ℝ) : invNull (stationLift_null z) = z := by
    ext <;> simp only [invNull, stationLift_null] <;> ring
  let A : ℝ × ℝ → ℝ →L[ℝ] ℝ := fun _ => ContinuousLinearMap.id ℝ ℝ
  let B (z : ℝ × ℝ) : ℝ →L[ℝ] ℝ := (V (invNull z)/4) • ContinuousLinearMap.id ℝ ℝ
  let g (r : ℝ) := (deriv f r-p r)/2
  have hA : ContDiff ℝ ∞ A := contDiff_const
  have hB : ContDiff ℝ ∞ B := ((hV.comp hInv).div_const 4).smul contDiff_const
  have hdf : ContDiff ℝ ∞ (deriv f) := contDiff_infty.mpr fun n =>
    (hf.of_le (show (n : ℕ∞ω) + 1 ≤ ∞ by simp)).deriv'
  have hg : ContDiff ℝ ∞ g := (hdf.sub hp).div_const 2
  obtain ⟨U, P, hU, hP, hEqU, hEqP, hZero⟩ :=
    QG.Scalar.Laboratory.seedMasterMixedSeries hA.continuous hB.continuous hf.continuous hg.continuous
  obtain ⟨hU', hP', hUy, hPx⟩ := QG.Scalar.Laboratory.seedMasterMixedSmooth hA hB hf hg hU hP hEqU hEqP
  have hUY : radialSliceDeriv U = P := by
    funext z
    rw [radialSliceDeriv_eq (hU'.differentiable (by simp) z), hUy]
    rfl
  have hPX (z : ℝ × ℝ) : angularSliceDeriv P z = (V (invNull z)/4) * U z := by
    rw [angularSliceDeriv_eq (hP'.differentiable (by simp) z), hPx]
    simp [B, smul_eq_mul]
  have hDiagU (r : ℝ) : U (r,r) = f r := by
    simpa only [intervalIntegral.integral_same, add_zero] using hEqU r r
  have hDiagP (r : ℝ) : P (r,r) = g r := by
    simpa only [intervalIntegral.integral_same, add_zero] using hEqP r r
  have hDiag (r : ℝ) : stationLift_null (0,r) = (r,r) := by simp [stationLift_null]
  refine ⟨U ∘ stationLift_null, hU'.comp stationLift_null_smooth, ?_, ?_⟩
  · intro z
    unfold stationWaveResidual
    rw [stationLift_null_wave hU' z, hUY, hPX, hInverse]
    change -4 * (V z / 4 * U (stationLift_null z)) + V z * U (stationLift_null z) = 0
    ring
  · intro r
    refine ⟨by rw [Function.comp_apply, hDiag, hDiagU], ?_, ?_⟩
    · have hUr := hU'.differentiable (by simp) (r,r)
      have hChain : HasDerivAt (fun t => U (t,t)) (fderiv ℝ U (r,r) (1,1)) r :=
        hUr.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t,t)) r
          ((hasDerivAt_id' r).prodMk (hasDerivAt_id' r))
      have hDiagD : HasDerivAt (fun t => U (t,t)) (deriv f r) r :=
        ((hf.differentiable (by simp) r).hasDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall hDiagU)
      have hSum := hChain.unique hDiagD
      rw [show ((1,1) : ℝ × ℝ) = ((1,0) : ℝ × ℝ) + (0,1) by ext <;> norm_num, map_add,
        ← angularSliceDeriv_eq hUr, ← radialSliceDeriv_eq hUr, hUY, hDiagP] at hSum
      rw [show (1 : ℕ) = 0 + 1 by rfl, stationWaveTime_succ, stationWaveTime_zero,
        (stationLift_null_deriv hU' (0,r)).1, hDiag, hUY, hDiagP]
      dsimp only [g] at hSum ⊢
      linarith only [hSum]
    · intro hfZero hpZero
      have hData : {t : ℝ | f t = 0 ∧ g t = 0} ∈ 𝓝 r := by
        filter_upwards [eventually_eventuallyEq_nhds.mpr hfZero, hpZero] with t hft hpt
        exact ⟨hft.eq_of_nhds, by simp [g, hft.deriv_eq, hpt]⟩
      obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp hData
      let I := Icc (r-δ/2) (r+δ/2)
      have hI : I ∈ 𝓝 r := Icc_mem_nhds (by linarith) (by linarith)
      have hSubset (t : ℝ) (ht : t ∈ I) : f t = 0 ∧ g t = 0 := by
        apply hBall
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hSquare : I ×ˢ I ∈ 𝓝 (stationLift_null (0,r)) := by
        rw [hDiag, nhds_prod_eq]
        exact Filter.prod_mem_prod hI hI
      filter_upwards [stationLift_null_smooth.continuous.continuousAt.preimage_mem_nhds hSquare] with z hz
      exact (hZero (r-δ/2) (r+δ/2) hSubset (stationLift_null z) hz).1

end QG.Scalar.Measurements.Stations
