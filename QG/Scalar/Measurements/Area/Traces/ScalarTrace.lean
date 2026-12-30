import QG.Scalar.Measurements.Area.Modular.AreaFlux
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Harmonics

/-! Differentiation of an annular scalar trace on the actual flat cone. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

namespace QG.Scalar.Measurements.Area.Cone
open ScalarModel ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Barriers

open private fourierFactor annularScalar annularScalar_cutoff free_scalar_position
  phaseTime phaseTime_continuous from QG.Scalar.Measurements.Area.Modular.AreaFlux

local instance scalarTraceSolid : IsFiniteMeasure solid := by unfold solid; infer_instance

private def raySlope (k : Space3) (n : Angle) : ℝ := ‖k‖ + ⟪k,n.val⟫_ℝ

private def rayPhase (k : Space3) (n : Angle) (r : ℝ) : ℂ :=
  cis (raySlope k n * r)

private def rayDerivative (k : Space3) (n : Angle) (r : ℝ) : ℂ :=
  (1 + Complex.I * (raySlope k n * r : ℝ)) * rayPhase k n r

private theorem rayPhase_factor (T : ℝ) (k : Space3) (n : Angle) (r : ℝ) :
    rayPhase k n r * phaseTime k T = cis ⟪k,r • n.val⟫_ℝ * phaseTime k (T-r) := by
  unfold rayPhase phaseTime cis raySlope
  rw [← Complex.exp_add, ← Complex.exp_add, inner_smul_right]
  push_cast
  congr 1
  ring

private theorem rayPhase_hasDeriv (k : Space3) (n : Angle) (r : ℝ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) * rayPhase k n t) (rayDerivative k n r) r := by
  have h := (hasDerivAt_id' r).ofReal_comp.mul (hasDerivAt_cis (raySlope k n) r)
  apply h.congr_deriv
  unfold rayDerivative rayPhase
  push_cast
  ring

private theorem rayDerivative_bound (k : Space3) (n : Angle) {r R : ℝ} (hR : |r| ≤ R) :
    ‖rayDerivative k n r‖ ≤ 1+2*R*‖k‖ := by
  have hn := mem_sphere_zero_iff_norm.mp n.property
  have hi : |⟪k,n.val⟫_ℝ| ≤ ‖k‖ := by
    simpa only [hn, mul_one] using abs_real_inner_le_norm k n.val
  have hs : |raySlope k n| ≤ 2*‖k‖ := by
    unfold raySlope
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (norm_nonneg k)]; linarith)
  rw [rayDerivative, norm_mul, rayPhase, norm_cis, mul_one]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_one, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
  calc
    _ ≤ 1+(2*‖k‖)*R := add_le_add_right (mul_le_mul hs hR (abs_nonneg _) (by positivity)) _
    _ = _ := by ring

private abbrev momentumAngleMeasure : Measure (Space3 × Angle) :=
  (volume : Measure Space3).prod solid

private theorem integrable_momentumAngle {E : Type*} [NormedAddCommGroup E] {f : Space3 × Angle → E}
    (hf : Continuous f) {b : ℝ} (hb : ∀ p : Space3 × Angle, b < ‖p.1‖ → f p = 0) :
    Integrable f momentumAngleMeasure := by
  change Integrable f ((volume : Measure Space3).prod solid)
  let : IsFiniteMeasureOnCompacts ((volume : Measure Space3).prod solid) :=
    Measure.prod.instIsFiniteMeasureOnCompacts _ _
  apply hf.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro ((isCompact_closedBall (0 : Space3) b).prod isCompact_univ)
  intro p hp
  apply hb
  exact lt_of_not_ge fun h => hp ⟨by simpa using h, mem_univ _⟩

private def scalarRayWeight (c : Constants) (I : Band) (z : Amp) (j : ModeIndex) (p : Space3 × Angle) : ℂ :=
  (modes.atMode j p.2.val : ℂ) * (phaseTime p.1 (2*I.center) * annularScalar c z p.1)

private def scalarRayKernel (c : Constants) (I : Band) (z : Amp) (j : ModeIndex) (r : ℝ)
    (p : Space3 × Angle) : ℂ := ((r : ℂ) * rayPhase p.1 p.2 r) * scalarRayWeight c I z j p

private def scalarRayKernelD (c : Constants) (I : Band) (z : Amp) (j : ModeIndex) (r : ℝ)
    (p : Space3 × Angle) : ℂ := rayDerivative p.1 p.2 r * scalarRayWeight c I z j p

private theorem scalarRayWeight_continuous (c : Constants) (I : Band) {z : Amp} (hz : Annular z)
    (j : ModeIndex) : Continuous (scalarRayWeight c I z j) := by
  have hY : Continuous (modes.atMode j) := (modes.smooth j.degree j.component 0).continuous
  have hPhase := phaseTime_continuous.comp (continuous_fst.prodMk
    (continuous_const : Continuous (fun _ : Space3 × Angle => 2*I.center)))
  exact (Complex.continuous_ofReal.comp (hY.comp (continuous_subtype_val.comp continuous_snd))).mul
    (hPhase.mul ((annularScalar_cutoff c hz).1.comp continuous_fst))

private theorem scalarRayKernel_integrable (c : Constants) (I : Band) {z : Amp} (hz : Annular z)
    (j : ModeIndex) (r : ℝ) : Integrable (scalarRayKernel c I z j r) momentumAngleMeasure := by
  obtain ⟨_, b, _, hb⟩ := annularScalar_cutoff c hz
  refine integrable_momentumAngle (b := b) ?_ ?_
  · unfold scalarRayKernel
    exact (show Continuous (fun p : Space3 × Angle => (r : ℂ) * rayPhase p.1 p.2 r) by
      unfold rayPhase raySlope cis
      fun_prop).mul (scalarRayWeight_continuous c I hz j)
  · exact fun p hp => by simp [scalarRayKernel, scalarRayWeight, hb p.1 hp]

private theorem scalarRayKernel_eq_trace (c : Constants) (I : Band) {z : Amp} (hz : Annular z)
    (j : ModeIndex) (r : ℝ) :
    flatScalarModeTrace c modes I z j r =
      fourierFactor * (∫ p, scalarRayKernel c I z j r p ∂momentumAngleMeasure).re := by
  have hInt := scalarRayKernel_integrable c I hz j r
  let T := 2*I.center
  let V (n : Angle) := modes.atMode j n.val
  have hProjected (n : Angle) :
      r * (position (freeFlight (T-r) (toEnergy c z)) sc (r • n.val) * V n) =
        fourierFactor * (∫ k, scalarRayKernel c I z j r (k,n) ∂volume).re := by
    have hK (k : Space3) : scalarRayKernel c I z j r (k,n) =
        ((r * V n : ℝ) : ℂ) * (cis ⟪k,r • n.val⟫_ℝ *
          (phaseTime k (T-r) * annularScalar c z k)) := by
      unfold scalarRayKernel scalarRayWeight V
      calc
        _ = ((r * modes.atMode j n.val : ℝ) : ℂ) *
            ((rayPhase k n r * phaseTime k T) * annularScalar c z k) := by
          push_cast
          dsimp [T]
          ring
        _ = _ := by rw [rayPhase_factor]; ring
    rw [free_scalar_position c hz, inverseReal]
    simp_rw [hK, integral_const_mul, Complex.re_ofReal_mul]
    unfold fourierFactor
    ring
  rw [flatScalarModeTrace, readScalar, ← integral_const_mul]
  change (∫ n : Angle, r * (position (freeFlight (T-r) (toEnergy c z)) sc (r • n.val) * V n) ∂solid) = _
  simp_rw [hProjected, integral_const_mul]
  have hRe := integral_re (𝕜 := ℂ) (hInt.integral_prod_right)
  simp only [RCLike.re_eq_complex_re] at hRe
  rw [hRe, integral_prod_symm _ hInt]

/-- The physical derivative for any scalar harmonic and independent annular
probe is the differentiated plane wave integrated over momentum and angle. -/
theorem flatScalarTrace_hasDeriv (c : Constants) (I : Band) {z : Amp} (hz : Annular z)
    (j : ModeIndex) (r : ℝ) :
    HasDerivAt (flatScalarModeTrace c modes I z j)
      (fourierFactor * (∫ p, scalarRayKernelD c I z j r p ∂momentumAngleMeasure).re) r := by
  obtain ⟨_, b, _, hb⟩ := annularScalar_cutoff c hz
  let R := |r|+1
  let B (p : Space3 × Angle) := (1+2*R*‖p.1‖) * ‖scalarRayWeight c I z j p‖
  have hB : Integrable B momentumAngleMeasure := by
    refine integrable_momentumAngle (b := b) ?_ ?_
    · unfold B
      exact (by fun_prop : Continuous (fun p : Space3 × Angle => 1+2*R*‖p.1‖)).mul
        (scalarRayWeight_continuous c I hz j).norm
    · exact fun p hp => by simp [B, scalarRayWeight, hb p.1 hp]
  have hD : Continuous (scalarRayKernelD c I z j r) := by
    unfold scalarRayKernelD
    exact (show Continuous (fun p : Space3 × Angle => rayDerivative p.1 p.2 r) by
      unfold rayDerivative rayPhase raySlope cis
      fun_prop).mul (scalarRayWeight_continuous c I hz j)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := momentumAngleMeasure)
    (F := scalarRayKernel c I z j) (F' := scalarRayKernelD c I z j) (bound := B)
    (Metric.ball_mem_nhds r zero_lt_one)
    (Eventually.of_forall fun t => (scalarRayKernel_integrable c I hz j t).aestronglyMeasurable)
    (scalarRayKernel_integrable c I hz j r) hD.aestronglyMeasurable
    ?_ hB (ae_of_all _ fun p t _ =>
      (rayPhase_hasDeriv p.1 p.2 t).mul_const (scalarRayWeight c I z j p))).2
  · rw [show flatScalarModeTrace c modes I z j = _ from
      funext (scalarRayKernel_eq_trace c I hz j)]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r h).const_mul fourierFactor
  · exact ae_of_all _ fun p t ht => by
      have htr : |t-r| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using ht
      have htR : |t| ≤ R := by
        rw [show t = r+(t-r) by ring]
        exact (abs_add_le _ _).trans (add_le_add_right htr.le _)
      rw [scalarRayKernelD, norm_mul]
      exact mul_le_mul_of_nonneg_right (rayDerivative_bound p.1 p.2 htR) (norm_nonneg _)

end QG.Scalar.Measurements.Area.Cone
