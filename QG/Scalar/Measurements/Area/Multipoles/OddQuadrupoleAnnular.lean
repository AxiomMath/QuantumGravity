import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupolePlanePairing

/-! Annular superposition of the fixed-mark odd quadrupole pairing.
The passage to the full ray uses the integral of the cutoff endpoint term. -/

noncomputable section
open Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped Topology

namespace QG.Scalar.Laboratory

open private markFrequency markFrequency_ne_zero rayExp rayIntegral rayMomentOne rayMomentTwo
  markFrequency_rayExp from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleRadial
open private profilePrimitive profilePrimitive_hasDerivAt reciprocalKernelPrimitive
  from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleRadial
open private integral_eq_at_right_of_zero from QG.Scalar.Measurements.Survey.Apparatus.FlatAccess

def momentumAnnulus (s t : ℝ) : Set Space3 := {k | ‖k‖ ∈ Icc s t}

private theorem isCompact_momentumAnnulus (s t : ℝ) :
    IsCompact (momentumAnnulus s t) := by
  have he : momentumAnnulus s t = Metric.closedBall (0 : Space3) t ∩
      {k : Space3 | s ≤ ‖k‖} := by ext k; simp [momentumAnnulus, and_comm]
  rw [he]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)

private theorem continuous_markFrequency : Continuous markFrequency := by
  unfold markFrequency
  fun_prop

private theorem continuous_rayExp : Continuous (fun p : Space3 × ℝ =>
    rayExp (markFrequency p.1) p.2) := by
  unfold rayExp markFrequency
  fun_prop

private theorem continuousOn_rayMomentOne (s t : ℝ) (hs : 0 < s) :
    ContinuousOn (fun p : Space3 × ℝ => rayMomentOne (markFrequency p.1) p.2)
      (momentumAnnulus s t ×ˢ univ) := by
  have hJ := (continuous_markFrequency.comp continuous_fst).continuousOn
    (s := momentumAnnulus s t ×ˢ (univ : Set ℝ))
  have hn (p : Space3 × ℝ) (hp : p ∈ momentumAnnulus s t ×ˢ (univ : Set ℝ)) :
      markFrequency p.1 ≠ 0 := markFrequency_ne_zero (norm_pos_iff.mp (hs.trans_le hp.1.1))
  have hE := continuous_rayExp.continuousOn (s := momentumAnnulus s t ×ˢ univ)
  have hR := (Complex.continuous_ofReal.comp continuous_snd).continuousOn
    (s := momentumAnnulus s t ×ˢ univ)
  unfold rayMomentOne rayIntegral
  exact ((hR.mul hE).sub ((hE.sub continuousOn_const).div hJ hn)).div hJ hn

private theorem continuousOn_rayMomentTwo (s t : ℝ) (hs : 0 < s) :
    ContinuousOn (fun p : Space3 × ℝ => rayMomentTwo (markFrequency p.1) p.2)
      (momentumAnnulus s t ×ˢ univ) := by
  unfold rayMomentTwo
  apply (((((Complex.continuous_ofReal.comp continuous_snd).continuousOn.pow 2).mul
    continuous_rayExp.continuousOn).sub
    (continuousOn_const.mul (continuousOn_rayMomentOne s t hs))).div
    (continuous_markFrequency.comp continuous_fst).continuousOn)
  intro p hp
  exact markFrequency_ne_zero (norm_pos_iff.mp (hs.trans_le hp.1.1))

private theorem continuousOn_raySlope {s t a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    ContinuousOn (fun p : Space3 × ℝ => oddQuadrupoleRaySlope p.1 p.2)
      (momentumAnnulus s t ×ˢ Ici a) := by
  have hsub : momentumAnnulus s t ×ˢ Ici a ⊆ momentumAnnulus s t ×ˢ univ :=
    prod_mono_right (subset_univ _)
  have hR := (Complex.continuous_ofReal.comp continuous_snd).continuousOn
    (s := momentumAnnulus s t ×ˢ Ici a)
  have hn (p : Space3 × ℝ) (hp : p ∈ momentumAnnulus s t ×ˢ Ici a) :
      (p.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha.trans_le hp.2).ne'
  unfold oddQuadrupoleRaySlope
  exact (continuous_rayExp.continuousOn.add
    ((continuousOn_const.mul ((continuousOn_rayMomentOne s t hs).mono hsub)).div (hR.pow 2)
      (fun p hp => pow_ne_zero 2 (hn p hp)))).sub
    ((continuousOn_const.mul ((continuousOn_rayMomentTwo s t hs).mono hsub)).div (hR.pow 3)
      (fun p hp => pow_ne_zero 3 (hn p hp)))

private theorem oddQuadrupoleRaySlope_cutoffFlux {k : Space3} (hk : k ≠ 0)
    {g : ℝ → ℝ} (hg : Continuous g) {a b R : ℝ} (ha : 0 < a) (haR : a < R)
    (hbR : b ≤ R) (h0 : ∀ r ≤ a, g r = 0) (hb : ∀ r ≥ b, g r = 0) :
    (∫ r in a..R, oddQuadrupoleRaySlope k r * (tensorT g r : ℂ)) =
      oddQuadrupolePositiveTransform g k -
        2 * (profilePrimitive g b : ℂ) * reciprocalKernelPrimitive (markFrequency k) R := by
  let J := markFrequency k
  have hP : profilePrimitive g R = profilePrimitive g b :=
    integral_eq_at_right_of_zero hg hb hbR
  have hF : (∫ r in a..R, deriv (scalarQuadrupoleRadialCone J) r * (tensorT g r : ℂ)) =
      (J^2/4) * ∫ r in a..R, oddQuadrupoleRaySlope k r * (tensorT g r : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr ?_
    intro r hr
    rw [uIcc_of_le haR.le] at hr
    dsimp only [J]
    rw [(scalarQuadrupoleRadialCone_hasDerivAt (markFrequency_ne_zero hk)
      (ha.trans_le hr.1)).deriv]
    unfold oddQuadrupoleRaySlope
    ring
  have h := scalarQuadrupoleRadialCone_tensorT_cutoff_flux (markFrequency_ne_zero hk)
    hg ha haR h0
  dsimp only at h
  simp only [markFrequency_rayExp, hP,
    oddQuadrupolePositiveTransform_eq_of_cutoff k (ha.trans haR).le hbR hb] at h
  rw [show markFrequency k = J from rfl, hF] at h
  exact mul_left_cancel₀ (div_ne_zero (pow_ne_zero 2 (markFrequency_ne_zero hk))
    (by norm_num)) h

private def expandedEndpoint (j e u : ℂ) : ℂ :=
  e * (u / j) - (5 * e + 3) * (u / j)^2 + 8 * (e - 1) * (u / j)^3

private theorem reciprocalKernelPrimitive_eq {k : Space3} (hk : k ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    reciprocalKernelPrimitive (markFrequency k) r =
      expandedEndpoint (markFrequency k) (rayExp (markFrequency k) r) (r : ℂ)⁻¹ := by
  unfold expandedEndpoint reciprocalKernelPrimitive rayMomentTwo rayMomentOne rayIntegral
  field_simp [markFrequency_ne_zero hk, Complex.ofReal_ne_zero.mpr hr.ne']
  ring

private theorem measurable_endpoint (r : ℝ) :
    Measurable (fun k => reciprocalKernelPrimitive (markFrequency k) r) := by
  unfold reciprocalKernelPrimitive rayMomentTwo rayMomentOne rayIntegral rayExp markFrequency
  fun_prop

private theorem endpoint_bound {s t : ℝ} (hs : 0 < s) :
    ∃ M : ℝ, ∀ k ∈ momentumAnnulus s t, ∀ r ≥ (1 : ℝ),
      ‖reciprocalKernelPrimitive (markFrequency k) r‖ ≤ M := by
  let B := Metric.closedBall (0 : ℂ) 1
  let f (p : Space3 × (ℂ × ℂ)) := expandedEndpoint (markFrequency p.1) p.2.1 p.2.2
  let S := momentumAnnulus s t ×ˢ (B ×ˢ B)
  have hc : IsCompact S := (isCompact_momentumAnnulus s t).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hU : ContinuousOn (fun p : Space3 × (ℂ × ℂ) => p.2.2 / markFrequency p.1) S :=
    (continuous_snd.comp continuous_snd).continuousOn.div
      (continuous_markFrequency.comp continuous_fst).continuousOn
      (fun p hp => markFrequency_ne_zero (norm_pos_iff.mp (hs.trans_le hp.1.1)))
  have hE := (continuous_fst.comp (continuous_snd : Continuous
    (Prod.snd : Space3 × (ℂ × ℂ) → ℂ × ℂ))).continuousOn (s := S)
  have hf : ContinuousOn f S := by
    unfold f expandedEndpoint
    exact ((hE.mul hU).sub (((continuousOn_const.mul hE).add continuousOn_const).mul (hU.pow 2))).add
      ((continuousOn_const.mul (hE.sub continuousOn_const)).mul (hU.pow 3))
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hf
  refine ⟨M, ?_⟩
  intro k hk r hr
  have hρ : 0 < ‖k‖ := hs.trans_le hk.1
  rw [reciprocalKernelPrimitive_eq (norm_pos_iff.mp hρ) (zero_lt_one.trans_le hr)]
  apply hM (x := (k, rayExp (markFrequency k) r, (r : ℂ)⁻¹))
  refine ⟨hk, ?_, ?_⟩
  · change rayExp (markFrequency k) r ∈ Metric.closedBall (0 : ℂ) 1
    rw [Metric.mem_closedBall, dist_zero_right, markFrequency_rayExp]
    exact (Complex.norm_exp_I_mul_ofReal _).le
  · change (r : ℂ)⁻¹ ∈ Metric.closedBall (0 : ℂ) 1
    rw [Metric.mem_closedBall, dist_zero_right, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hr)]
    exact inv_le_one_of_one_le₀ hr

private theorem integrableOn_endpoint_mul {s t : ℝ} (hs : 0 < s)
    {w : Space3 → ℂ} (hw : IntegrableOn w (momentumAnnulus s t))
    {r : ℝ} (hr : 1 ≤ r) :
    IntegrableOn (fun k => w k * reciprocalKernelPrimitive (markFrequency k) r)
      (momentumAnnulus s t) := by
  obtain ⟨M,hM⟩ := endpoint_bound (t := t) hs
  apply (hw.norm.mul_const (max M 0)).mono'
    (hw.aestronglyMeasurable.mul (measurable_endpoint r).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (isCompact_momentumAnnulus s t).measurableSet] with k hk
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM k hk r hr).trans (le_max_left _ _)) (norm_nonneg _)

private theorem oddQuadrupoleAnnularEndpoint_tendsto {s t : ℝ} (hs : 0 < s)
    {w : Space3 → ℂ} (hw : ContinuousOn w (momentumAnnulus s t)) :
    Tendsto (fun R => ∫ k in momentumAnnulus s t,
      w k * reciprocalKernelPrimitive (markFrequency k) R) atTop (𝓝 0) := by
  let S := momentumAnnulus s t
  let μ := (volume : Measure Space3).restrict S
  have hS := isCompact_momentumAnnulus s t
  let : IsFiniteMeasure μ :=
    ⟨(Measure.restrict_apply_univ S).trans_lt hS.measure_lt_top⟩
  obtain ⟨M,hM⟩ := endpoint_bound (t := t) hs
  have hwI : Integrable w μ := hw.integrableOn_compact hS
  rw [← integral_zero (α := Space3) (μ := μ) (G := ℂ)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun k => ‖w k‖ * max M 0) ?_ ?_ (hwI.norm.mul_const _) ?_
  · exact Eventually.of_forall fun R =>
      hwI.aestronglyMeasurable.mul (measurable_endpoint R).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    filter_upwards [ae_restrict_mem hS.measurableSet] with k hk
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hM k hk R hR).trans (le_max_left _ _)) (norm_nonneg _)
  · exact ae_of_all _ fun k => by
      simpa only [mul_zero] using (reciprocalKernelPrimitive_tendsto_zero k).const_mul (w k)

private theorem annular_cutoff_fubini {s t a R : ℝ} (hs : 0 < s) (ha : 0 < a) (haR : a ≤ R)
    {w : Space3 → ℂ} (hw : ContinuousOn w (momentumAnnulus s t))
    {g : ℝ → ℝ} (hg : Continuous g) :
    let S := momentumAnnulus s t
    IntegrableOn (fun k => w k * ∫ r in a..R,
      oddQuadrupoleRaySlope k r * (tensorT g r : ℂ)) S ∧
    (∫ r in a..R, ((∫ k in S, w k * oddQuadrupoleRaySlope k r) * (tensorT g r : ℂ)).re) =
      (∫ k in S, w k * ∫ r in a..R, oddQuadrupoleRaySlope k r * (tensorT g r : ℂ)).re := by
  let S := momentumAnnulus s t
  let μ := (volume : Measure Space3).restrict S
  let ν := (volume : Measure ℝ).restrict (Ioc a R)
  let F (k : Space3) (r : ℝ) := (w k * oddQuadrupoleRaySlope k r) * (tensorT g r : ℂ)
  have hA : ContinuousOn (tensorT g) (Ici a) := by
    unfold tensorT
    have hP : Continuous (profilePrimitive g) :=
      continuous_iff_continuousAt.mpr fun r => (profilePrimitive_hasDerivAt hg r).continuousAt
    exact hg.continuousOn.sub ((((continuousOn_const.div continuousOn_id
      (fun r hr => (ha.trans_le hr).ne')).mul hP.continuousOn)))
  have hFC : ContinuousOn (Function.uncurry F) (S ×ˢ Icc a R) := by
    refine ((hw.comp continuous_fst.continuousOn (fun p hp => hp.1)).mul
      ((continuousOn_raySlope (t := t) hs ha).mono
        (prod_mono_right fun _ hr => hr.1))).mul ?_
    exact Complex.continuous_ofReal.comp_continuousOn
      (hA.comp continuous_snd.continuousOn (fun p hp => hp.2.1))
  have hF : Integrable (Function.uncurry F) (μ.prod ν) := by
    dsimp only [μ, ν]
    rw [Measure.prod_restrict]
    exact (hFC.integrableOn_compact ((isCompact_momentumAnnulus s t).prod isCompact_Icc)).mono_set
      (prod_mono_right Ioc_subset_Icc_self)
  simp only [intervalIntegral.integral_of_le haR]
  constructor
  · change Integrable (fun k => w k *
      ∫ r, oddQuadrupoleRaySlope k r * (tensorT g r : ℂ) ∂ν) μ
    simpa only [F, Function.uncurry, mul_assoc, integral_const_mul] using hF.integral_prod_left
  change (∫ r, ((∫ k, w k * oddQuadrupoleRaySlope k r ∂μ) * (tensorT g r : ℂ)).re ∂ν) = _
  have hp (r : ℝ) : (∫ k, F k r ∂μ) =
      (∫ k, w k * oddQuadrupoleRaySlope k r ∂μ) * (tensorT g r : ℂ) := by
    simp only [F, integral_mul_const]
  simp_rw [← hp]
  have hRe := integral_re (𝕜 := ℂ) hF.integral_prod_right
  simp only [RCLike.re_eq_complex_re, Function.uncurry] at hRe
  rw [hRe, ← integral_integral_swap hF]
  simp only [F, μ, ν, S, mul_assoc, integral_const_mul]

/-- The fixed-mark annular pairing for the contracted momentum coefficient.
The sole full-ray hypothesis here is integrability of the superposed real
flux. No absolute integrability of individual plane fluxes is required. -/
theorem oddQuadrupoleAnnularPairing {s t : ℝ} (hs : 0 < s)
    {w : Space3 → ℂ} (hw : ContinuousOn w (momentumAnnulus s t))
    {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (ha : 0 < a)
    (h0 : ∀ r ≤ a, g r = 0) (hb : ∀ r ≥ b, g r = 0)
    (hFlux : IntegrableOn (fun r => ((∫ k in momentumAnnulus s t,
      w k * oddQuadrupoleRaySlope k r) * (tensorT g r : ℂ)).re) (Ioi a)) :
    (∫ r in Ioi a, ((∫ k in momentumAnnulus s t, w k *
      oddQuadrupoleRaySlope k r) * (tensorT g r : ℂ)).re) =
      (∫ k in momentumAnnulus s t, w k * oddQuadrupolePositiveTransform g k).re := by
  let S := momentumAnnulus s t
  let J := ∫ k in S, w k * oddQuadrupolePositiveTransform g k
  let B := 2 * (profilePrimitive g b : ℂ)
  let K (k : Space3) (R : ℝ) := reciprocalKernelPrimitive (markFrequency k) R
  have hS := isCompact_momentumAnnulus s t
  have hI (R : ℝ) (hR : 1 ≤ R) : IntegrableOn (fun k => w k * K k R) S :=
    integrableOn_endpoint_mul hs (hw.integrableOn_compact hS) hR
  have hC (R : ℝ) (haR : a < R) (hbR : b ≤ R) (k : Space3) (hk : k ∈ S) :
      w k * (∫ r in a..R, oddQuadrupoleRaySlope k r * (tensorT g r : ℂ)) =
      w k * oddQuadrupolePositiveTransform g k - B * (w k * K k R) := by
    rw [oddQuadrupoleRaySlope_cutoffFlux (norm_pos_iff.mp (hs.trans_le hk.1)) hg ha haR hbR h0 hb]
    dsimp only [B, K]
    ring
  have hJ : IntegrableOn (fun k => w k * oddQuadrupolePositiveTransform g k) S := by
    let R := max a b + 1
    have haR : a < R := lt_of_le_of_lt (le_max_left a b) (lt_add_one _)
    have hbR : b ≤ R := (le_max_right a b).trans (le_add_of_nonneg_right zero_le_one)
    have hR : 1 ≤ R := le_add_of_nonneg_left (ha.le.trans (le_max_left a b))
    have hF := (annular_cutoff_fubini hs ha haR.le hw hg).1
    refine (hF.add ((hI R hR).const_mul B)).congr ?_
    filter_upwards [ae_restrict_mem hS.measurableSet] with k hk
    simp only [Pi.add_apply]
    rw [hC R haR hbR k hk, sub_add_cancel]
  have hL := intervalIntegral_tendsto_integral_Ioi a hFlux tendsto_id
  have hB := ((oddQuadrupoleAnnularEndpoint_tendsto hs hw).const_mul B).const_sub J
  simp only [mul_zero, sub_zero] at hB
  have hR := (Complex.continuous_re.tendsto J).comp hB
  apply tendsto_nhds_unique hL
  refine hR.congr' ?_
  filter_upwards [eventually_gt_atTop (max a b), eventually_ge_atTop (1 : ℝ)] with R hR hR₁
  have haR := (le_max_left a b).trans_lt hR
  have hbR := (le_max_right a b).trans hR.le
  dsimp only [Function.comp_apply, id_eq]
  rw [(annular_cutoff_fubini hs ha haR.le hw hg).2]
  congr 1
  rw [← integral_const_mul, ← integral_sub hJ ((hI R hR₁).const_mul B)]
  symm
  exact setIntegral_congr_fun hS.measurableSet (hC R haR hbR)

def oddQuadrupoleMarkedWeight (H : Harmonics) (j : Fin 5) (Z : Space3 → Mat3)
    (T : ℝ) (m : Space3 → ℂ) (k : Space3) : ℂ :=
  m k * ((dot3 (Z k) (tensorHarmonic H (oddQuadrupoleMode j) (‖k‖⁻¹ • k)) : ℂ) *
    scalarDipoleMarkCharacteristic k (-T))

/-- Apply the annular pairing to the actual canonical angular projection of
transverse-traceless planes at one mark. The momentum weight can be complex. -/
theorem oddQuadrupolePlaneSuperposition_pairing (H : Harmonics) (j : Fin 5) (T : ℝ)
    {s t : ℝ} (hs : 0 < s) {Z : Space3 → Mat3} {m : Space3 → ℂ}
    (hZ : ∀ k ∈ momentumAnnulus s t, (Z k).IsSymm ∧
      (Z k).trace = 0 ∧ Z k *ᵥ k.ofLp = 0)
    (hw : ContinuousOn (oddQuadrupoleMarkedWeight H j Z T m) (momentumAnnulus s t))
    {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (ha : 0 < a)
    (h0 : ∀ r ≤ a, g r = 0) (hb : ∀ r ≥ b, g r = 0)
    (hFlux : IntegrableOn (fun r => ((∫ k in momentumAnnulus s t, m k *
      deriv (oddQuadrupoleFixedMarkPlane H j (Z k) k T) r) *
      (tensorT g r : ℂ)).re) (Ioi a)) :
    (∫ r in Ioi a, ((∫ k in momentumAnnulus s t, m k *
      deriv (oddQuadrupoleFixedMarkPlane H j (Z k) k T) r) * (tensorT g r : ℂ)).re) =
      (∫ k in momentumAnnulus s t, oddQuadrupoleMarkedWeight H j Z T m k *
        oddQuadrupolePositiveTransform g k).re := by
  let S := momentumAnnulus s t
  let w := oddQuadrupoleMarkedWeight H j Z T m
  have hRead (r : ℝ) (hr : r ∈ Ioi a) :
      (∫ k in S, m k * deriv (oddQuadrupoleFixedMarkPlane H j (Z k) k T) r) =
        ∫ k in S, w k * oddQuadrupoleRaySlope k r := by
    refine setIntegral_congr_fun (isCompact_momentumAnnulus s t).measurableSet ?_
    intro k hk
    obtain ⟨hsymm,htr,htrans⟩ := hZ k hk
    have hn := norm_pos_iff.mp (hs.trans_le hk.1)
    dsimp only
    rw [(oddQuadrupoleFixedMarkPlane_hasDerivAt H j (Z k) hsymm htr hn htrans T
      (ha.trans hr)).deriv]
    simp only [w, oddQuadrupoleMarkedWeight, mul_assoc]
  have hEq : EqOn (fun r => ((∫ k in S, m k *
      deriv (oddQuadrupoleFixedMarkPlane H j (Z k) k T) r) * (tensorT g r : ℂ)).re)
      (fun r => ((∫ k in S, w k * oddQuadrupoleRaySlope k r) * (tensorT g r : ℂ)).re)
      (Ioi a) := fun r hr => by
    dsimp only
    rw [hRead r hr]
  rw [setIntegral_congr_fun measurableSet_Ioi hEq]
  exact oddQuadrupoleAnnularPairing hs hw hg ha h0 hb
    (hFlux.congr_fun hEq measurableSet_Ioi)

end QG.Scalar.Laboratory
