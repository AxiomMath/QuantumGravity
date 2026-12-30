import QG.ScalarModel.Newton
import QG.Geometry.Constraints.EinsteinChart
import QG.Geometry.Hamiltonian.MixedVertex
import QG.Geometry.Hamiltonian.NewtonVertex
import QG.Geometry.Hamiltonian.TwoAxisForce

/-! Compact probes for the independent Newton calibrations. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Laboratory
open ScalarModel
open QG.Geometry (axisPacket blockRead gradientOuter transverseTest scalarL2 tensorL2
  block_pair tensorL2_inner testD_apply testD_comm multiplyTest_apply
  transverseBlock transverseBlock_apply testLap testD spatial_congr_nhds)
open QG.Geometry.LocalBlock (along single separated mixed last off)

private def calibrationCutoff : ContDiffBump (0 : Space3) :=
  ⟨1, 2, by norm_num, by norm_num⟩

/-- Two intersecting scalar directions test the compact transverse block. -/
def calibrationScalar : Test :=
  axisPacket calibrationCutoff 0 + axisPacket calibrationCutoff 1

private theorem calibrationScalar_compact : HasCompactSupport ⇑calibrationScalar := by
  have h (i : Axis) : HasCompactSupport ⇑(axisPacket calibrationCutoff i) := by
    simp only [show ⇑(axisPacket calibrationCutoff i) =
      (fun x : Space3 => Real.cos (x i)) * ⇑calibrationCutoff from rfl]
    exact calibrationCutoff.hasCompactSupport.mul_left
  exact (h 0).add (h 1)

private theorem cutScalar_deriv (i : Axis) :
    ⇑(testD i calibrationScalar) =ᶠ[𝓝 0]
      fun x => -Real.sin (x 0) * kr 0 i + -Real.sin (x 1) * kr 1 i := by
  have h : ⇑calibrationScalar =ᶠ[𝓝 0] fun x => Real.cos (x 0) + Real.cos (x 1) := by
    filter_upwards [calibrationCutoff.eventuallyEq_one_of_mem_ball
      (mem_ball_self calibrationCutoff.rIn_pos)] with x hx
    simp [calibrationScalar, QG.Geometry.axisPacket_apply, show calibrationCutoff x = 1 from hx]
  have hd (j : Axis) : Differentiable ℝ (fun x : Space3 => Real.cos (x j)) :=
    Real.differentiable_cos.comp (EuclideanSpace.proj j : Space3 →L[ℝ] ℝ).differentiable
  refine (spatial_congr_nhds h [i]).trans (Eventually.of_forall fun x => ?_)
  change partialD (fun x => Real.cos (x 0) + Real.cos (x 1)) i x = _
  unfold partialD
  rw [fderiv_fun_add (hd 0 x) (hd 1 x)]
  change partialD (fun x => Real.cos (x 0)) i x + partialD (fun x => Real.cos (x 1)) i x = _
  rw [along 0 i _ Real.differentiable_cos, along 1 i _ Real.differentiable_cos]
  simp only [Real.deriv_cos]

private def calibrationStress : TensorTest := gradientOuter calibrationScalar calibrationScalar

private theorem stress_symm (i j : Axis) : calibrationStress i j = calibrationStress j i := by
  ext x
  simp only [calibrationStress, gradientOuter, multiplyTest_apply, mul_comm]

private theorem stress_diag (i : Axis) (hi : i = 0 ∨ i = 1) :
    ⇑(calibrationStress i i) =ᶠ[𝓝 0] fun x => Real.sin (x i) * Real.sin (x i) := by
  rcases hi with rfl | rfl
  · filter_upwards [cutScalar_deriv 0] with x hx
    simp [calibrationStress, gradientOuter, multiplyTest_apply, hx, kr]
  · filter_upwards [cutScalar_deriv 1] with x hx
    simp [calibrationStress, gradientOuter, multiplyTest_apply, hx, kr]

private theorem stress_mixed :
    ⇑(calibrationStress 0 1) =ᶠ[𝓝 0] fun x => Real.sin (x 0) * Real.sin (x 1) := by
  filter_upwards [cutScalar_deriv 0, cutScalar_deriv 1] with x hx hy
  simp [calibrationStress, gradientOuter, multiplyTest_apply, hx, hy, kr]

private theorem stress_row_two (j : Axis) :
    ⇑(calibrationStress 2 j) =ᶠ[𝓝 0] (0 : Function3) := by
  filter_upwards [cutScalar_deriv 2] with x hx
  simp [calibrationStress, gradientOuter, multiplyTest_apply, hx, kr]

private theorem block_read_two : blockRead 2 calibrationStress 0 = -4 := by
  let s : ℝ → ℝ := fun t => Real.sin t * Real.sin t
  have hs : Differentiable ℝ s := Real.differentiable_sin.mul Real.differentiable_sin
  have hsingle (i : Axis) (hi : i ≠ 2) : partialD (fun x => s (x i)) 2 = 0 := by
    simp [along i 2 s hs, kr, hi]
    rfl
  have hmix : partialD (fun x => Real.sin (x 0) * Real.sin (x 1)) 2 = 0 := by
    simp [separated _ _ Real.differentiable_sin Real.differentiable_sin, kr]
    rfl
  have hzero (i j : Axis) : ⇑(transverseTest i 2 (calibrationStress i j)) =ᶠ[𝓝 0]
      (0 : Function3) := by
    fin_cases i <;> fin_cases j
    · exact off (stress_diag 0 (Or.inl rfl)) (by decide) (hsingle 0 (by decide))
    · exact off stress_mixed (by decide) hmix
    · rw [stress_symm]; exact QG.Geometry.LocalBlock.zero (stress_row_two _) _ _
    · rw [stress_symm]; exact off stress_mixed (by decide) hmix
    · exact off (stress_diag 1 (Or.inr rfl)) (by decide) (hsingle 1 (by decide))
    · rw [stress_symm]; exact QG.Geometry.LocalBlock.zero (stress_row_two _) _ _
    all_goals exact QG.Geometry.LocalBlock.zero (stress_row_two _) _ _
  have houter (i j : Axis) : transverseTest j 2 (transverseTest i 2 (calibrationStress i j)) 0 = 0 :=
    (QG.Geometry.LocalBlock.zero (hzero i j) _ _).eq_of_nhds
  have htrace (i j : Axis) : transverseTest 2 2 (transverseTest i j (calibrationStress i j)) 0 =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2 else 0 := by
    have he : transverseTest 1 0 (calibrationStress 1 0) =
        transverseTest 0 1 (calibrationStress 0 1) := by
      rw [stress_symm 1 0]
      simp [transverseTest, kr, testD_comm (calibrationStress 0 1) 1 0]
    fin_cases i <;> fin_cases j <;> norm_num
    · exact (QG.Geometry.LocalBlock.zero (single 0 s hs (stress_diag 0 (Or.inl rfl))) _ _).eq_of_nhds
    · exact last (mixed stress_mixed)
    · exact (QG.Geometry.LocalBlock.zero (hzero 0 2) _ _).eq_of_nhds
    · rw [he]; exact last (mixed stress_mixed)
    · exact (QG.Geometry.LocalBlock.zero (single 1 s hs (stress_diag 1 (Or.inr rfl))) _ _).eq_of_nhds
    · exact (QG.Geometry.LocalBlock.zero (hzero 1 2) _ _).eq_of_nhds
    all_goals exact (QG.Geometry.LocalBlock.zero
      (QG.Geometry.LocalBlock.zero (stress_row_two _) _ _) _ _).eq_of_nhds
  simp only [blockRead, sum_apply, _root_.sub_apply, _root_.add_apply, houter, htrace]
  norm_num [Fin.sum_univ_three]

private theorem compact_testD {f : Test} (hf : HasCompactSupport ⇑f) (i : Axis) :
    HasCompactSupport ⇑(testD i f) :=
  HasCompactSupport.of_support_subset_isCompact hf
    (subset_closure.trans (SchwartzMap.tsupport_lineDerivOp_subset (axis i) f))

private theorem compact_sum {ι : Type*} (s : Finset ι) (f : ι → Function3)
    (hf : ∀ i ∈ s, HasCompactSupport (f i)) : HasCompactSupport (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [HasCompactSupport]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem compact_testLap {f : Test} (hf : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(testLap f) := by
  rw [show testLap f = ∑ i, testD i (testD i f) from by
    simp only [testLap, sum_apply, ContinuousLinearMap.comp_apply]]
  change HasCompactSupport (∑ i : Axis, (testD i (testD i f) : Function3))
  exact compact_sum _ _ fun i _ => compact_testD (compact_testD hf i) i

private theorem compact_transverse {f : Test} (hf : HasCompactSupport ⇑f) (i j : Axis) :
    HasCompactSupport ⇑(transverseTest i j f) :=
  (compact_testLap hf).smul_left.sub (compact_testD (compact_testD hf j) i)

private theorem compact_stress (i j : Axis) : HasCompactSupport ⇑(calibrationStress i j) := by
  change HasCompactSupport ((testD i calibrationScalar : Function3) * (testD j calibrationScalar : Function3))
  exact (compact_testD calibrationScalar_compact j).mul_left

private def calibrationSeed : Test := blockRead 2 calibrationStress

private theorem calibrationSeed_compact : HasCompactSupport ⇑calibrationSeed := by
  change HasCompactSupport (∑ i : Axis, ∑ j : Axis,
    ((transverseTest j 2 (transverseTest i 2 (calibrationStress i j)) : Function3) +
      (transverseTest j 2 (transverseTest i 2 (calibrationStress i j)) : Function3) -
      (transverseTest 2 2 (transverseTest i j (calibrationStress i j)) : Function3)))
  refine compact_sum _ _ (fun i _ => compact_sum _ _ (fun j _ => ?_))
  have h := compact_transverse (compact_transverse (compact_stress i j) i 2) j 2
  exact (h.add h).sub (compact_transverse (compact_transverse (compact_stress i j) i j) 2 2)

/-- The adjoint transverse block applied to the two-axis scalar stress is
used as the seed of the compact TT calibration test. -/
def calibrationTensor : TT := transverseBlock 2 2 calibrationSeed

theorem calibrationTensor_compact (i j : Axis) :
    HasCompactSupport ⇑(calibrationTensor.val i j) := by
  rw [calibrationTensor, transverseBlock_apply]
  have h := compact_transverse (compact_transverse calibrationSeed_compact j 2) i 2
  exact ((h.add h).sub (compact_transverse
    (compact_transverse calibrationSeed_compact 2 2) i j)).smul_left

theorem calibration_force_pos : 0 < forcePair calibrationScalar calibrationTensor := by
  have hp : forcePair calibrationScalar calibrationTensor =
      ⟪tensorL2 calibrationStress, tensorL2 calibrationTensor.val⟫_ℝ := by
    rw [tensorL2_inner]
    simp only [forcePair, calibrationStress, gradientOuter, multiplyTest_apply, testD_apply]
    apply integral_congr_ae
    filter_upwards with x
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hp, calibrationTensor, block_pair]
  change 0 < (2 : ℝ)⁻¹ * ⟪scalarL2 calibrationSeed, scalarL2 calibrationSeed⟫_ℝ
  apply mul_pos (by norm_num)
  apply real_inner_self_pos.mpr
  intro hc
  have hs : calibrationSeed = 0 :=
    QG.Approximation.toL2_injective (hc.trans (map_zero scalarL2).symm)
  have he := congrArg (fun g : Test => g 0) hs
  norm_num [calibrationSeed, block_read_two] at he

private def squaredRadiusCutoff (a : ℝ) : ContDiffBump a :=
  ⟨1, 2, by norm_num, by norm_num⟩

private def squaredRadiusProfile (a : ℝ) (x : Space3) : ℝ :=
  squaredRadiusCutoff a (‖x‖ ^ 2)

private theorem squaredRadiusProfile_support (a : ℝ) :
    tsupport (squaredRadiusProfile a) ⊆ {x : Space3 | ‖x‖ ^ 2 ∈ Icc (a - 2) (a + 2)} := by
  apply closure_minimal _ (isClosed_Icc.preimage (continuous_norm.pow 2))
  intro x hx
  have h : ‖x‖ ^ 2 ∈ Function.support (squaredRadiusCutoff a) := hx
  rw [(squaredRadiusCutoff a).support_eq] at h
  have ha : |‖x‖ ^ 2 - a| < 2 := by simpa [Real.dist_eq, squaredRadiusCutoff] using h
  obtain ⟨hl, hr⟩ := abs_lt.mp ha
  change ‖x‖ ^ 2 ∈ Icc (a - 2) (a + 2)
  exact ⟨by linarith, by linarith⟩

private theorem squaredRadiusProfile_compact (a : ℝ) : HasCompactSupport (squaredRadiusProfile a) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 (Real.sqrt (|a| + 2)))
  intro x hx
  have hb := (squaredRadiusProfile_support a (subset_tsupport _ hx)).2
  rw [mem_closedBall, dist_zero_right]
  exact Real.le_sqrt_of_sq_le (hb.trans (by linarith [le_abs_self a]))

private def squaredRadiusTest (a : ℝ) : Test :=
  (squaredRadiusProfile_compact a).toSchwartzMap
    ((squaredRadiusCutoff a).contDiff.comp (contDiff_norm_sq ℝ))

private theorem squaredRadiusTest_at_center {a : ℝ} {x : Space3} (hx : ‖x‖ ^ 2 = a) :
    squaredRadiusTest a x = 1 := by
  change squaredRadiusCutoff a (‖x‖ ^ 2) = 1
  rw [hx]
  exact (squaredRadiusCutoff a).one_of_mem_closedBall
    (mem_closedBall_self (squaredRadiusCutoff a).rIn_pos.le)

private theorem squaredRadiusTest_radial {a : ℝ} {x : Space3} (hx : ‖x‖ ^ 2 = a) :
    radialTest (squaredRadiusTest a) := by
  refine ⟨squaredRadiusProfile_compact a, ?_, fun y z hy => ?_⟩
  · intro hz
    have h := congrArg (fun g : Test => g x) hz
    rw [squaredRadiusTest_at_center hx, FunLike.coe_zero, Pi.zero_apply] at h
    exact one_ne_zero h
  · change squaredRadiusCutoff a (‖y‖ ^ 2) = squaredRadiusCutoff a (‖z‖ ^ 2)
    rw [hy]

/-- The weighing probe is supported inside radius two. -/
def calibrationInner : Test := squaredRadiusTest 0

/-- The scalar timing probe occupies the exterior band around radius five. -/
def calibrationOuter : Test := squaredRadiusTest 25

private theorem calibrationInner_radial : radialTest calibrationInner :=
  squaredRadiusTest_radial (x := (0 : Space3)) (by simp)

private theorem calibrationOuter_radial : radialTest calibrationOuter :=
  squaredRadiusTest_radial (x := (5 : ℝ) • axis 0) (by
    norm_num [norm_smul, axis, EuclideanSpace.single, PiLp.norm_single])

/-- The radial calibration bump fits in the same open ball after any translation. -/
theorem calibrationInner_support : tsupport (calibrationInner : Space3 → ℝ) ⊆ ball 0 2 := by
  intro x hx
  have h := (squaredRadiusProfile_support 0 hx).2
  rw [mem_ball, dist_zero_right]
  by_contra! hn
  nlinarith only [h, hn, sq_nonneg (‖x‖ - 2)]

private theorem calibration_outerBand : outerBand calibrationInner calibrationOuter := by
  refine ⟨2, calibrationInner_support, ?_⟩
  intro x hx
  have h := (squaredRadiusProfile_support 25 hx).1
  by_contra! hn
  have hs := sq_le_sq₀ (norm_nonneg x) (show (0 : ℝ) ≤ 2 by norm_num)
  linarith only [h, hs.mpr hn]

theorem calibration_data : calibrationData calibrationInner calibrationOuter
    calibrationScalar calibrationTensor :=
  ⟨calibrationInner_radial, calibrationOuter_radial, calibration_outerBand,
    calibrationScalar_compact, calibrationTensor_compact, calibration_force_pos⟩

/-- The three canonical calibration definitions have a common concrete choice
of compactly supported test profiles. -/
theorem exists_calibrationData : ∃ p q f e, calibrationData p q f e :=
  ⟨calibrationInner, calibrationOuter, calibrationScalar, calibrationTensor, calibration_data⟩

private theorem newton_profile (p : Test) :
    Continuous (newton p) ∧
      ∀ x : Space3, Integrable (fun y => p y ^ 2 / (4 * Real.pi * ‖x - y‖)) := by
  let c : Constants := ⟨1, 1, by norm_num, by norm_num⟩
  let C := QG.Geometry.einsteinChart c
  let z := momentumPulse p
  have hQ : QG.Geometry.quadraticSource z = fun y => (1 / 8) * p y ^ 2 := by
    funext y
    simp [QG.Geometry.quadraticSource, z, momentumPulse, QG.Geometry.tensorSquare,
      QG.Geometry.gradientSquare, QG.Geometry.curvCoeff_zero, QG.Geometry.partialD_zero]
    ring
  have hscale (x : Space3) :
      (fun y => (8 : ℝ) * (QG.Geometry.quadraticSource z y / (4 * Real.pi * ‖x - y‖))) =
        fun y => p y ^ 2 / (4 * Real.pi * ‖x - y‖) := by
    rw [hQ]
    funext y
    ring
  have hN : newton p = fun x => 8 * QG.Geometry.vertexU C z x := by
    funext x
    rw [(QG.Geometry.newton_vertex C z x).2, QG.Geometry.newton, ← integral_const_mul, hscale]
    rfl
  refine ⟨?_, fun x => ?_⟩
  · rw [hN]
    exact continuous_const.mul (((QG.Geometry.rayPot_end C z 2).scalar.smooth :
      ContDiff ℝ 2 (QG.Geometry.rayPot C z 2).u).continuous.div_const _)
  · rw [← hscale]
    exact ((QG.Geometry.newton_vertex C z x).1).const_mul _

private theorem test_support_nonempty {p : Test} (hp : p ≠ 0) :
    (Function.support (p : Function3)).Nonempty := by
  by_contra! h
  apply hp
  ext x
  have hx : x ∉ Function.support (p : Function3) := by simp [h]
  exact Function.notMem_support.mp hx

private theorem newton_pos_of_test {q : Test} (hq : q ≠ 0) (x : Space3) : 0 < newton q x := by
  let K (y : Space3) := q y ^ 2 / (4 * Real.pi * ‖x - y‖)
  have hK : Function.support K = Function.support (q : Function3) \ {x} := by
    ext y
    simp [K, Function.mem_support, Real.pi_ne_zero, eq_comm]
    rw [eq_comm (a := 0) (b := ‖x - y‖), norm_eq_zero, sub_eq_zero]
    intro _
    rfl
  change 0 < ∫ y, K y
  rw [integral_pos_iff_support_of_nonneg (fun y => by dsimp [K]; positivity)
    ((newton_profile q).2 x), hK, measure_sdiff_null (measure_singleton x)]
  exact q.continuous.isOpen_support.measure_pos volume (test_support_nonempty hq)

/-- Both the self weight and the exterior timing weight are strictly positive
for compact probes. The singularity on the coincident point has measure zero. -/
theorem linkEnergy_pos_of_compact {p q : Test} (hc : HasCompactSupport ⇑p)
    (hp : p ≠ 0) (hq : q ≠ 0) : 0 < linkEnergy p q := by
  obtain ⟨x, hx⟩ := test_support_nonempty hp
  have hcont : Continuous (fun y => p y ^ 2 * newton q y) :=
    (p.continuous.pow 2).mul (newton_profile q).1
  have hcomp : HasCompactSupport (fun y => p y ^ 2 * newton q y) := by
    simp only [pow_two]
    exact hc.mul_right.mul_right
  exact integral_pos_of_integrable_nonneg_nonzero hcont
    (hcont.integrable_of_hasCompactSupport hcomp)
    (fun y => mul_nonneg (sq_nonneg _) (newton_pos_of_test hq y).le)
    (mul_ne_zero (pow_ne_zero 2 hx) (newton_pos_of_test hq x).ne')

theorem calibration_links_pos {p q f : Test} {e : TT} (h : calibrationData p q f e) :
    0 < linkEnergy p p ∧ 0 < linkEnergy q p :=
  ⟨linkEnergy_pos_of_compact h.1.1 h.1.2.1 h.1.2.1,
    linkEnergy_pos_of_compact h.2.1.1 h.2.1.2.1 h.1.2.1⟩

end QG.Scalar.Laboratory
