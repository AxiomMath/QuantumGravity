import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMixedEvolution
import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular

/-! Fourier realization of the mixed cone position and time derivative. -/

noncomputable section
open MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped InnerProductSpace Matrix Topology

namespace QG.Scalar.Laboratory

open private fourierFactor plane cis_add_arg from QG.Scalar.Measurements.Area.Modular.AreaFlux
open private positionDensity positionDensity_cutoff positionDensity_formula flightPhase
  from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular
open private velocityAngular velocityAngular_continuous from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleVelocity
open private mixedRadial mixedRadial_eq_raised mixedPlaneCoefficient oddQuadrupoleMixedPlane_eq
  from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMixedRadial
open private markedPhase flightFrequency from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMixedEvolution
open private isCompact_momentumAnnulus from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleAnnular
open private oddQuadrupoleHarmonic_contDiffAt from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupolePhysicalWeight
open private oddRadialKernel from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMatchedFlux
open private markFrequency_square_div_four from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupolePlanePairing

set_option maxHeartbeats 600000

private def positionMultiplier (c : Constants) (k : Space3) : ℂ :=
  (Real.sqrt (c.hbar * ‖k‖) / (Real.sqrt 2 * ‖k‖) : ℝ)

private theorem positionDensity_eq_mul (c : Constants) (z : Amp) (i : Component) (k : Space3) :
    positionDensity c z i k = positionMultiplier c k * z k i := by
  unfold positionDensity positionMultiplier toEnergy weightedAmp
  simp only [Pi.smul_apply, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul]
  ring

private def mixedPhysicalCoefficient (c : Constants) (H : Harmonics) (j : Fin 5)
    (z : Amp) (k : Space3) : ℂ :=
  -(Real.sqrt 12 : ℂ) * ((fourierFactor : ℂ) * positionMultiplier c k) *
    (∑ a : Axis, ∑ b : Axis, z k (tt a b) *
      (tensorHarmonic H (oddQuadrupoleMode j) (‖k‖⁻¹ • k) a b : ℂ)) /
      (flightFrequency k * (‖k‖ : ℂ)^2)

private theorem mixedPhysicalCoefficient_continuousOn (c : Constants) (H : Harmonics) (j : Fin 5)
    {z : Amp} (hz : Annular z) {s b : ℝ} (hs : 0 < s) :
    ContinuousOn (mixedPhysicalCoefficient c H j z) (momentumAnnulus s b) := by
  intro k hk
  have hρ : 0 < ‖k‖ := hs.trans_le hk.1
  have hρ' := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hDir : ContinuousAt (fun x : Space3 => ‖x‖⁻¹ • x) k :=
    (continuous_norm.continuousAt.inv₀ hρ.ne').smul continuousAt_id
  have hDir₀ : ‖k‖⁻¹ • k ≠ 0 :=
    smul_ne_zero (inv_ne_zero hρ.ne') (norm_pos_iff.mp hρ)
  have hH (a b : Axis) : ContinuousAt (fun x : Space3 =>
      tensorHarmonic H (oddQuadrupoleMode j) (‖x‖⁻¹ • x) a b) k :=
    ContinuousAt.comp' (f := fun x : Space3 => ‖x‖⁻¹ • x)
      (oddQuadrupoleHarmonic_contDiffAt (n := 0) H j hDir₀ a b).continuousAt hDir
  have hM : ContinuousAt (positionMultiplier c) k := by
    unfold positionMultiplier
    exact Complex.continuous_ofReal.continuousAt.comp
      ((Real.continuous_sqrt.continuousAt.comp (continuous_const.mul continuous_norm).continuousAt).div
        ((continuous_const.mul continuous_norm).continuousAt)
        (mul_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) hρ.ne'))
  have hD : Continuous (fun k : Space3 => flightFrequency k * (‖k‖ : ℂ)^2) := by
    unfold flightFrequency
    fun_prop
  apply ContinuousAt.continuousWithinAt
  apply ((continuousAt_const.mul (continuousAt_const.mul hM)).mul _).div hD.continuousAt
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hρ') (pow_ne_zero 2 hρ'))
  have hEntry (a b : Axis) : ContinuousAt (fun x : Space3 => z x (tt a b) *
      (tensorHarmonic H (oddQuadrupoleMode j) (‖x‖⁻¹ • x) a b : ℂ)) k :=
    ((hz.2.1 (tt a b) 0).continuous.continuousAt).mul
      (Complex.continuous_ofReal.continuousAt.comp (hH a b))
  simp only [Fin.sum_univ_three]
  exact (((hEntry 0 0).add (hEntry 0 1)).add (hEntry 0 2)).add
    (((hEntry 1 0).add (hEntry 1 1)).add (hEntry 1 2)) |>.add
    (((hEntry 2 0).add (hEntry 2 1)).add (hEntry 2 2))

/-- Canonical angular mixed position moment on the sphere at time t and radius r. -/
def oddQuadrupoleMixedPosition (c : Constants) (H : Harmonics) (j : Fin 5)
    (z : Amp) (t r : ℝ) : ℝ :=
  ∫ n : Angle, ∑ a : Axis, ∑ b : Axis, velocityAngular H j a b n.val *
    position (freeFlight t (toEnergy c z)) (tt a b) (r • n.val) ∂solid

private theorem positionDensity_eq_time_plane (c : Constants) {z : Amp} (hz : Annular z)
    (i : Component) (t : ℝ) (x : Space3) :
    position (freeFlight t (toEnergy c z)) i x =
      fourierFactor * (∫ k, cis (-‖k‖ * t) * (plane k x * positionDensity c z i k)).re := by
  rw [positionDensity_formula c hz i (t,x)]
  congr 2
  apply integral_congr_ae
  exact ae_of_all _ fun k => by
    dsimp only
    rw [← mul_assoc, plane, ← cis_add_arg]
    congr 2
    unfold flightPhase
    simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, _root_.smul_apply,
      innerSL_apply_apply, smul_eq_mul]
    change ⟪k,x⟫_ℝ - ‖k‖ * t = _
    ring

private theorem mixedPositionPlane_eq (c : Constants) (H : Harmonics) (j : Fin 5)
    {z : Amp} (hz : Annular z) {k : Space3} (hk : k ≠ 0) (T : ℝ) {r : ℝ} (hr : 0 < r) :
    (fourierFactor : ℂ) *
      (∫ n : Angle, ∑ a : Axis, ∑ b : Axis, (velocityAngular H j a b n.val : ℂ) *
        (markedPhase T k r * (plane k (r • n.val) * positionDensity c z (tt a b) k)) ∂solid) =
      (mixedPhysicalCoefficient c H j z k * markedPhase T k r) * mixedRadial k r := by
  let X : Mat3 := Matrix.of fun a b => (z k (tt a b)).re
  let Y : Mat3 := Matrix.of fun a b => (z k (tt a b)).im
  let D (Z : Mat3) (n : Angle) : ℂ :=
    ((Z *ᵥ n.val.ofLp) ⬝ᵥ (oddCurl (H.atMode (oddQuadrupoleMode j)) n.val).ofLp : ℝ) *
      plane k (r • n.val)
  let P := (fourierFactor : ℂ) * (positionMultiplier c k * markedPhase T k r)
  have hTerm (Z : Mat3) (n : Angle) :
      D Z n = ∑ a : Axis, ∑ b : Axis,
        ((velocityAngular H j a b n.val * Z a b : ℝ) : ℂ) * plane k (r • n.val) := by
    simp only [D, Matrix.mulVec, dotProduct, Finset.sum_mul, Complex.ofReal_sum,
      Complex.ofReal_mul, velocityAngular]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  have hD (Z : Mat3) : Integrable (D Z) solid := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    apply Continuous.congr _ (fun n => (hTerm Z n).symm)
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
    exact (Complex.continuous_ofReal.comp
      (((velocityAngular_continuous H j a b).comp continuous_subtype_val).mul continuous_const)).mul
      (by unfold plane cis; fun_prop)
  have hPoint (n : Angle) :
      (fourierFactor : ℂ) * (∑ a : Axis, ∑ b : Axis, (velocityAngular H j a b n.val : ℂ) *
        (markedPhase T k r * (plane k (r • n.val) * positionDensity c z (tt a b) k))) =
      P * D X n + (Complex.I * P) * D Y n := by
    simp only [hTerm, Finset.mul_sum, ← Finset.sum_add_distrib, Complex.ofReal_mul]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [positionDensity_eq_mul, ← Complex.re_add_im (z k (tt a b))]
    dsimp [X,Y,P]
    ring
  rw [← integral_const_mul]
  simp_rw [hPoint]
  rw [integral_add ((hD X).const_mul _) ((hD Y).const_mul _),
    integral_const_mul, integral_const_mul]
  change P * oddQuadrupoleMixedPlane H j X k r + Complex.I * P * oddQuadrupoleMixedPlane H j Y k r = _
  obtain ⟨⟨hXs,hXt,hXk⟩,⟨hYs,hYt,hYk⟩⟩ := annularTensorParts_screen hz k
  rw [oddQuadrupoleMixedPlane_eq H j X hXs hXt hk hXk hr,
    oddQuadrupoleMixedPlane_eq H j Y hYs hYt hk hYk hr]
  have hSum :
      (∑ a : Axis, ∑ b : Axis, z k (tt a b) *
        (tensorHarmonic H (oddQuadrupoleMode j) (‖k‖⁻¹ • k) a b : ℂ)) =
      (dot3 X (tensorHarmonic H (oddQuadrupoleMode j) (‖k‖⁻¹ • k)) : ℂ) +
        Complex.I * (dot3 Y (tensorHarmonic H (oddQuadrupoleMode j) (‖k‖⁻¹ • k)) : ℂ) := by
    simp only [dot3, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [← Complex.re_add_im (z k (tt a b))]
      dsimp [X,Y]
      ring
  unfold mixedPhysicalCoefficient
  rw [hSum]
  unfold P flightFrequency mixedPlaneCoefficient
  ring

theorem oddQuadrupoleMixedPosition_eq_mixedCone
    (c : Constants) (H : Harmonics) (j : Fin 5) (T : ℝ) {z : Amp} (hz : Annular z)
    {s b : ℝ} (hs : 0 < s) (hSupp : ∀ k ∉ momentumAnnulus s b, z k = 0)
    {r : ℝ} (hr : 0 < r) :
    oddQuadrupoleMixedPosition c H j z (T-r) r =
      mixedConePosition s b T (mixedPhysicalCoefficient c H j z) r := by
  let M := momentumAnnulus s b
  let μ : Measure Space3 := volume.restrict M
  let F (a b : Axis) (k : Space3) (n : Angle) :=
    (velocityAngular H j a b n.val : ℂ) *
      (markedPhase T k r * (plane k (r • n.val) * positionDensity c z (tt a b) k))
  let P (k : Space3) (n : Angle) := ∑ a : Axis, ∑ b : Axis, F a b k n
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  have hM := isCompact_momentumAnnulus s b
  have hFc (a b : Axis) : Continuous (Function.uncurry (F a b)) := by
    have hPlane : Continuous (fun p : Space3 × Angle => plane p.1 (r • p.2.val)) := by
      unfold plane cis
      fun_prop
    have hPhase : Continuous (fun p : Space3 × Angle => markedPhase T p.1 r) := by
      unfold markedPhase cis
      fun_prop
    exact (Complex.continuous_ofReal.comp ((velocityAngular_continuous H j a b).comp
      (continuous_subtype_val.comp continuous_snd))).mul
      (hPhase.mul (hPlane.mul ((positionDensity_cutoff c hz (tt a b)).1.comp continuous_fst)))
  have hPc : Continuous (Function.uncurry P) :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => hFc a b
  have hZero (a b : Axis) (k : Space3) (hk : k ∉ M) (n : Angle) : F a b k n = 0 := by
    simp [F, positionDensity_eq_mul, hSupp k hk]
  have hP : Integrable (Function.uncurry P) (μ.prod solid) := by
    let : IsFiniteMeasure μ := ⟨(Measure.restrict_apply_univ M).trans_lt hM.measure_lt_top⟩
    apply hPc.integrable_of_hasCompactSupport
    refine HasCompactSupport.intro (hM.prod (isCompact_univ : IsCompact (univ : Set Angle))) ?_
    intro p hp
    have hk : p.1 ∉ M := fun h => hp ⟨h,mem_univ _⟩
    simp [Function.uncurry,P,hZero _ _ p.1 hk]
  have hPoint (n : Angle) : (∑ a : Axis, ∑ b : Axis, velocityAngular H j a b n.val *
      position (freeFlight (T-r) (toEnergy c z)) (tt a b) (r • n.val)) =
      fourierFactor * (∫ k, P k n ∂μ).re := by
    have hFi (a b : Axis) : Integrable (fun k => F a b k n) μ :=
      ((hFc a b).comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact hM
    have hSum : (∫ k, P k n ∂μ) = ∑ a : Axis, ∑ b : Axis, ∫ k, F a b k n ∂μ := by
      unfold P
      rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hFi a b))]
      exact Finset.sum_congr rfl fun a _ => integral_finsetSum _ (fun b _ => hFi a b)
    rw [hSum, Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [positionDensity_eq_time_plane c hz,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun k hk => hZero a b k hk n)]
    unfold F
    rw [integral_const_mul, Complex.re_ofReal_mul]
    rw [mul_left_comm]
    rfl
  have hRe : (∫ n : Angle, (∫ k, P k n ∂μ).re ∂solid) =
      (∫ n : Angle, ∫ k, P k n ∂μ ∂solid).re := by
    simpa only [RCLike.re_eq_complex_re, Function.uncurry] using
      (integral_re (𝕜 := ℂ) hP.integral_prod_right)
  unfold oddQuadrupoleMixedPosition mixedConePosition
  simp_rw [hPoint]
  rw [integral_const_mul, hRe, ← integral_integral_swap hP, ← Complex.re_ofReal_mul,
    ← integral_const_mul]
  congr 1
  apply setIntegral_congr_fun hM.measurableSet
  intro k hk
  exact mixedPositionPlane_eq c H j hz (norm_pos_iff.mp (hs.trans_le hk.1)) T hr

/-- The time derivative in the reduced cone equation has the unchanged
normalization and mark of the Fourier trace already identified with the
physical free velocity. -/
theorem mixedConeTime_eq_annularTrace (c : Constants) (H : Harmonics) (j : Fin 5)
    (T : ℝ) (z : Amp) {s b : ℝ} (hs : 0 < s) {r : ℝ} (hr : 0 < r) :
    r^2 / Real.sqrt 12 * mixedConeTime s b T (mixedPhysicalCoefficient c H j z) r =
      oddQuadrupoleAnnularTrace s b (oddQuadrupolePhysicalWeight c H j T z) r := by
  unfold mixedConeTime oddQuadrupoleAnnularTrace
  rw [← Complex.re_ofReal_mul, ← integral_const_mul]
  congr 1
  apply setIntegral_congr_fun (isCompact_momentumAnnulus s b).measurableSet
  intro k hk
  have hρ : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs.trans_le hk.1).ne'
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hS : (Real.sqrt 12 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  let L := flightFrequency k
  have hL : L ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hρ
  have hRaised : markedPhase T k r * scalarQuadrupoleRaisedPlane k r = _ :=
    scalarQuadrupoleRaisedPlane_onCone (norm_pos_iff.mp (hs.trans_le hk.1)) T
  dsimp only
  rw [mixedRadial_eq_raised k hr]
  unfold oddQuadrupolePhysicalWeight oddRadialKernel mixedPhysicalCoefficient
  rw [markFrequency_square_div_four]
  push_cast
  change ((r : ℂ)^2 / Real.sqrt 12) *
      ((-(Real.sqrt 12 : ℂ) * ((fourierFactor : ℂ) * positionMultiplier c k) * _ /
          (L * (‖k‖ : ℂ)^2) * markedPhase T k r) *
        (L * (scalarQuadrupoleRaisedPlane k r / (r : ℂ)^2))) = _
  have he : ∀ B : ℂ, ((r : ℂ)^2 / Real.sqrt 12) *
      ((-(Real.sqrt 12 : ℂ) * ((fourierFactor : ℂ) * positionMultiplier c k) * B /
          (L * (‖k‖ : ℂ)^2) * markedPhase T k r) *
        (L * (scalarQuadrupoleRaisedPlane k r / (r : ℂ)^2))) =
      ((fourierFactor : ℂ) * positionMultiplier c k) * B *
        ((markedPhase T k r * scalarQuadrupoleRaisedPlane k r) / (-(‖k‖ : ℂ)^2)) := by
    intro B
    field_simp [hL,hρ,hr',hS]
  rw [he, hRaised]
  simp only [positionMultiplier, Complex.ofReal_div, Complex.ofReal_mul]
  ring

/-- The radial moment is the actual partial derivative at fixed physical time. -/
theorem oddQuadrupoleMixedPosition_hasDerivAt (c : Constants) (H : Harmonics) (j : Fin 5)
    (t : ℝ) {z : Amp} (hz : Annular z) {s b : ℝ} (hs : 0 < s)
    (hSupp : ∀ k ∉ momentumAnnulus s b, z k = 0) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (oddQuadrupoleMixedPosition c H j z t)
      (mixedConeRadial s b (t+r) (mixedPhysicalCoefficient c H j z) r) r := by
  apply (mixedConePosition_fixedTime_hasDerivAt t
    (mixedPhysicalCoefficient_continuousOn c H j hz hs) hr).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with u hu
  simpa only [add_sub_cancel_right] using
    oddQuadrupoleMixedPosition_eq_mixedCone c H j (t+u) hz hs hSupp hu

/-- Canonical angular mixed velocity moment on the sphere at time t and radius r. -/
def oddQuadrupoleMixedVelocity (c : Constants) (H : Harmonics) (j : Fin 5)
    (z : Amp) (t r : ℝ) : ℝ :=
  ∫ n : Angle, ∑ a : Axis, ∑ b : Axis, velocityAngular H j a b n.val *
    velocity (freeFlight t (toEnergy c z)) (tt a b) (r • n.val) ∂solid

/-- The chain and free wave equations for the actual TT position and velocity
moments with the solid angle measure and the physical time mark. -/
theorem oddQuadrupoleMixedCone_evolution (c : Constants) (H : Harmonics) (j : Fin 5)
    (T : ℝ) {z : Amp} (hz : Annular z) {s b : ℝ} (hs : 0 < s)
    (hSupp : ∀ k ∉ momentumAnnulus s b, z k = 0) {r : ℝ} (hr : 0 < r) :
    let q (u : ℝ) := oddQuadrupoleMixedPosition c H j z (T-u) u
    let qt (u : ℝ) := oddQuadrupoleMixedVelocity c H j z (T-u) u
    let qr (u : ℝ) := deriv (oddQuadrupoleMixedPosition c H j z (T-u)) u
    HasDerivAt q (qr r - qt r) r ∧ DifferentiableAt ℝ qt r ∧
      HasDerivAt qr (-deriv qt r - 4 / r * qr r + 4 / r^2 * q r) r := by
  intro q qt qr
  let A := mixedPhysicalCoefficient c H j z
  have heq : q =ᶠ[𝓝 r] mixedConePosition s b T A := by
    filter_upwards [Ioi_mem_nhds hr] with u hu
    exact oddQuadrupoleMixedPosition_eq_mixedCone c H j T hz hs hSupp hu
  have her : qr =ᶠ[𝓝 r] mixedConeRadial s b T A := by
    filter_upwards [Ioi_mem_nhds hr] with u hu
    simpa only [qr, sub_add_cancel] using
      (oddQuadrupoleMixedPosition_hasDerivAt c H j (T-u) hz hs hSupp hu).deriv
  have het : qt =ᶠ[𝓝 r] mixedConeTime s b T A := by
    filter_upwards [Ioi_mem_nhds hr] with u hu
    apply mul_left_cancel₀ (div_ne_zero (pow_ne_zero 2 hu.ne')
      (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 12)))
    change oddQuadrupoleVelocityMaster c H j T z u = _
    rw [oddQuadrupoleVelocityMaster_eq_annularTrace c H j T hz hs hSupp hu,
      mixedConeTime_eq_annularTrace c H j T z hs hu]
  obtain ⟨h1, h2, h3⟩ := mixedCone_hasDerivAt T
    (mixedPhysicalCoefficient_continuousOn c H j hz hs) hr
  exact ⟨by
      simpa only [her.eq_of_nhds, het.eq_of_nhds] using h1.congr_of_eventuallyEq heq,
    h2.congr_of_eventuallyEq het,
    by
      simpa only [het.deriv_eq, her.eq_of_nhds, heq.eq_of_nhds] using
        h3.congr_of_eventuallyEq her⟩

end QG.Scalar.Laboratory
