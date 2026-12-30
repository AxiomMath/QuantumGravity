import QG.Scalar.Scattering.Collision.Occupation.MarkedRestContinuity
import QG.Scalar.Scattering.Collision.Mixed.MixedTotalAverage
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Product-(L^2) continuity and concentration of the marked rest kernel. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance : IsFiniteMeasure angularPhase := by
  unfold angularPhase
  infer_instance

private abbrev MarkedProductIndex := AngularIndex × MarkedRestIndex
private abbrev markedMeasure := angularPhase.prod markedRestPhase

private def markedScaledEntry (A : CollisionData) (c : Constants) (P : Four)
    (uv : MarkedProductIndex) : ℂ :=
  invariantMass P • markedRestKernel A c P uv.1 uv.2

private theorem measurable_markedScaledEntry (A : CollisionData) (c : Constants) (P : Four) :
    Measurable (markedScaledEntry A c P) := by
  have h : Measurable (Function.uncurry
      (fun Q : Four => fun uv : MarkedProductIndex => markedRestKernel A c Q uv.1 uv.2)) :=
    measurable_markedRestKernel A c
  have hc : Measurable (fun _ : MarkedProductIndex => invariantMass P) := measurable_const
  exact hc.smul (h.of_uncurry_left (x := P))

private theorem memLp_markedScaledEntry (A : CollisionData) (c : Constants) {P : Four}
    (hA : A.Rs ≤ 1/2) (hP : P ∈ futureCone) (hz : c.vertex * invariantMass P < 1) :
    MemLp (markedScaledEntry A c P) 2 markedMeasure := by
  obtain ⟨C, _, b, hB⟩ := exists_markedRestKernel_bound c
  let m := invariantMass P
  let z := c.vertex * m
  let B := m * (3 * (C * m^3 * (1 + Real.log (1/z))^b / (m * z^6)))
  refine (memLp_const B).mono' (measurable_markedScaledEntry A c P).aestronglyMeasurable ?_
  apply ae_of_all
  intro uv
  have h := hB A P hA hP hz uv.1 uv.2
  change ‖m • markedRestKernel A c P uv.1 uv.2‖ ≤ B
  rw [norm_smul, Real.norm_of_nonneg (invariantMass_pos_of_future P hP).le]
  exact mul_le_mul_of_nonneg_left h (invariantMass_pos_of_future P hP).le

/-- The physical kernel in the fixed incoming and outgoing (L^2) product.
Its mass factor is the square root of the triple coarea density. -/
def markedPhysicalKernelLp (A : CollisionData) (c : Constants) (P : Four) :
    Lp ℂ 2 markedMeasure :=
  if h : A.Rs ≤ 1/2 ∧ P ∈ futureCone ∧ c.vertex * invariantMass P < 1 then
    (memLp_markedScaledEntry A c h.1 h.2.1 h.2.2).toLp (markedScaledEntry A c P)
  else 0

theorem coe_markedPhysicalKernelLp (A : CollisionData) (c : Constants) {P : Four}
    (hA : A.Rs ≤ 1/2) (hP : P ∈ futureCone) (hz : c.vertex * invariantMass P < 1) :
    ⇑(markedPhysicalKernelLp A c P) =ᵐ[markedMeasure]
      fun uv => (invariantMass P : ℝ) • markedRestKernel A c P uv.1 uv.2 := by
  rw [markedPhysicalKernelLp, dite_eq_left ⟨hA, hP, hz⟩]
  exact MemLp.coeFn_toLp _

private theorem norm_sq_L2_eq_integral (k : Lp ℂ 2 markedMeasure) :
    ‖k‖ ^ 2 = ∫ z, ‖k z‖ ^ 2 ∂markedMeasure := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) k k)]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change RCLike.re ⟪k z, k z⟫_ℂ = ‖k z‖ ^ 2
    rw [inner_self_eq_norm_sq_to_K]
    change (((‖k z‖ : ℝ) : ℂ) ^ 2).re = ‖k z‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- The marked rest kernel is continuous in the physical product-(L^2)
norm throughout the permitted positive-total range. -/
theorem continuousAt_markedPhysicalKernelLp (A : CollisionData) (c : Constants) {P : Four}
    (hA : A.Rs ≤ 1/2) (hP : P ∈ futureCone) (hz : c.vertex * invariantMass P < 1) :
    ContinuousAt (markedPhysicalKernelLp A c) P := by
  let f := markedScaledEntry A c
  let g := markedPhysicalKernelLp A c
  have hmC : Continuous invariantMass := by unfold invariantMass minkowski; fun_prop
  have hzC : Continuous (fun Q => c.vertex * invariantMass Q) := continuous_const.mul hmC
  have hlocal : ∀ᶠ Q in 𝓝 P, Q ∈ futureCone ∧ c.vertex * invariantMass Q < 1 :=
    (show ∀ᶠ Q in 𝓝 P, Q ∈ futureCone from isOpen_futureCone.mem_nhds hP).and
      (hzC.continuousAt.eventually (Iio_mem_nhds hz))
  obtain ⟨C, _, b, hB⟩ := exists_markedRestKernel_bound c
  let B (Q : Four) :=
    let m := invariantMass Q
    let z := c.vertex * m
    m * (3 * (C * m^3 * (1 + Real.log (1/z))^b / (m * z^6)))
  have hpz : 0 < c.vertex * invariantMass P := mul_pos (vertex_pos c) (invariantMass_pos_of_future P hP)
  have hbC : ContinuousAt B P := by
    have hlog := (continuousAt_const (y := (1 : ℝ))).add
      ((continuousAt_const.div hzC.continuousAt hpz.ne').log (div_ne_zero one_ne_zero hpz.ne'))
    have hd := (hmC.continuousAt (x := P)).mul ((hzC.continuousAt (x := P)).pow 6)
    exact hmC.continuousAt.mul (continuousAt_const.mul
      (((continuousAt_const.mul (hmC.continuousAt.pow 3)).mul (hlog.pow b)).div hd
        (mul_ne_zero (invariantMass_pos_of_future P hP).ne' (pow_ne_zero _ hpz.ne'))))
  have hfB (Q : Four) (hQ : Q ∈ futureCone) (hQz : c.vertex * invariantMass Q < 1)
      (uv : MarkedProductIndex) : ‖f Q uv‖ ≤ B Q := by
    have h := hB A Q hA hQ hQz uv.1 uv.2
    change ‖invariantMass Q • markedRestKernel A c Q uv.1 uv.2‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (invariantMass_pos_of_future Q hQ).le]
    exact mul_le_mul_of_nonneg_left h (invariantMass_pos_of_future Q hQ).le
  have hcoe (Q : Four) (hQ : Q ∈ futureCone) (hQz : c.vertex * invariantMass Q < 1) :
      ⇑(g Q) =ᵐ[markedMeasure] f Q := coe_markedPhysicalKernelLp A c hA hQ hQz
  have heq (Q : Four) (hQ : Q ∈ futureCone) (hQz : c.vertex * invariantMass Q < 1) :
      ‖g Q - g P‖^2 = ∫ uv, ‖f Q uv - f P uv‖^2 ∂markedMeasure := by
    rw [norm_sq_L2_eq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (g Q) (g P), hcoe Q hQ hQz, hcoe P hP hz] with uv hu h₁ h₂
    rw [hu, Pi.sub_apply, h₁, h₂]
  have hsq : Tendsto (fun Q => ∫ uv, ‖f Q uv - f P uv‖^2 ∂markedMeasure) (𝓝 P) (𝓝 0) := by
    rw [← integral_zero (μ := markedMeasure) (G := ℝ)]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (B P + 1 + B P)^2)
    · exact Eventually.of_forall fun Q =>
        (((measurable_markedScaledEntry A c Q).sub (measurable_markedScaledEntry A c P)).norm.pow_const 2).aestronglyMeasurable
    · have hb : ∀ᶠ Q in 𝓝 P, B Q < B P + 1 := hbC.eventually (Iio_mem_nhds (by linarith))
      filter_upwards [hlocal, hb] with Q hQ hBQ
      apply ae_of_all
      intro uv
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      exact (norm_sub_le _ _).trans (add_le_add ((hfB Q hQ.1 hQ.2 uv).trans hBQ.le) (hfB P hP hz uv))
    · exact integrable_const _
    · apply ae_of_all
      intro uv
      have hfc : ContinuousAt (fun Q => f Q uv) P :=
        hmC.continuousAt.smul (continuousAt_markedRestKernel A c uv.1 uv.2 hP)
      have ht := hfc.tendsto.sub (tendsto_const_nhds (x := f P uv))
      simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using ht.norm.pow 2
  have hnorm : Tendsto (fun Q => ‖g Q - g P‖^2) (𝓝 P) (𝓝 0) :=
    hsq.congr' (hlocal.mono fun Q hQ => (heq Q hQ.1 hQ.2).symm)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hnorm

/-- The normalized four-total envelope tends to the actual marked kernel
in Hilbert–Schmidt norm at each permitted positive rest mass. -/
theorem tendsto_markedPhysicalKernelLp_average (A : CollisionData) (c : Constants) {m : ℝ}
    (hA : A.Rs ≤ 1/2) (hm : 0 < m) (hz : c.vertex * m < 1) :
    Tendsto (fun δ => ∫ P in futureCone,
      ((((2 * Real.pi)^4)⁻¹) * restWeight m δ P ^ 2) • markedPhysicalKernelLp A c P)
      (𝓝[>] (0 : ℝ)) (𝓝 (markedPhysicalKernelLp A c (m, 0))) := by
  let P₀ : Four := (m, 0)
  have hP₀ : P₀ ∈ futureCone := by change ‖(0 : Space3)‖ < m; simpa using hm
  have hz₀ : c.vertex * invariantMass P₀ < 1 := by
    change c.vertex * invariantMass (m, 0) < 1
    rwa [invariantMass_rest m hm.le]
  have hc : Continuous (fun P => c.vertex * invariantMass P) := by
    unfold invariantMass minkowski
    fun_prop
  have hl : ∀ᶠ P in 𝓝 P₀, P ∈ futureCone ∧ c.vertex * invariantMass P < 1 :=
    (show ∀ᶠ P in 𝓝 P₀, P ∈ futureCone from isOpen_futureCone.mem_nhds hP₀).and
      (hc.continuousAt.eventually (Iio_mem_nhds hz₀))
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hl
  let r := R / 2
  have hsub : Metric.closedBall P₀ r ⊆ {P | P ∈ futureCone ∧ c.vertex * invariantMass P < 1} :=
    (Metric.closedBall_subset_ball (half_lt_self hR)).trans hball
  have hcont : ContinuousOn (markedPhysicalKernelLp A c) (Metric.closedBall P₀ r) :=
    fun P hP => (continuousAt_markedPhysicalKernelLp A c hA (hsub hP).1 (hsub hP).2).continuousWithinAt
  exact tendsto_restWeight_average hm (continuousAt_markedPhysicalKernelLp A c hA hP₀ hz₀)
    (half_pos hR) ((hcont.integrableOn_compact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall)

end QG.Scalar.Scattering
