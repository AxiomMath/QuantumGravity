import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleAnnular
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Absolute integrability for the compact-annular odd quadrupole flux.
The oscillatory momentum integral is taken before the radial absolute value. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private dipolePolar_complex from QG.Scalar.Measurements.Area.Multipoles.DipoleReconstruction
open private markFrequency markFrequency_ne_zero rayExp rayIntegral rayMomentOne rayMomentTwo
  markFrequency_rayExp from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleRadial
open private isCompact_momentumAnnulus continuous_markFrequency continuous_rayExp
  continuousOn_raySlope from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleAnnular
open private profilePrimitive profilePrimitive_hasDerivAt from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleRadial

local notation "S" => momentumAnnulus

private theorem linear_phase_integral_bound {s t k B C : ℝ} (hk : 0 < k)
    {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    (hB : ∀ ρ ∈ uIcc s t, ‖w ρ‖ ≤ B ∧ ‖deriv w ρ‖ ≤ C) :
    ‖∫ ρ in s..t, w ρ * cis (k*ρ)‖ ≤ (B+B+C*|t-s|)/k := by
  let e (ρ : ℝ) := cis (k*ρ)
  let J : ℂ := Complex.I * (k : ℂ)
  have hJ : J ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk.ne')
  have hE (ρ : ℝ) : HasDerivAt e (J * e ρ) ρ :=
    QG.Scalar.Barriers.hasDerivAt_cis k ρ
  have hEc : Continuous e := continuous_iff_continuousAt.mpr fun ρ => (hE ρ).continuousAt
  have hw₁ : ContDiff ℝ 1 w := hw.of_le (by simp)
  have hwd := hw₁.continuous_deriv_one
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hw.continuous.continuousOn hEc.continuousOn
    (fun ρ _ => (hw.differentiable (by simp) ρ).hasDerivAt)
    (fun ρ _ => hE ρ) (hwd.intervalIntegrable s t)
    ((continuous_const.mul hEc).intervalIntegrable s t)
  have hA : (∫ ρ in s..t, w ρ * (J * e ρ)) = J * ∫ ρ in s..t, w ρ * e ρ := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro ρ _
    ring
  rw [hA] at he
  have he' : (∫ ρ in s..t, w ρ * e ρ) =
      J⁻¹ * (w t * e t - w s * e s - ∫ ρ in s..t, deriv w ρ * e ρ) := by
    rw [← he, ← mul_assoc, inv_mul_cancel₀ hJ, one_mul]
  have hN (ρ : ℝ) : ‖e ρ‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hI : ‖∫ ρ in s..t, deriv w ρ * e ρ‖ ≤ C * |t-s| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun ρ hρ => by
      simpa only [norm_mul, hN, mul_one] using (hB ρ (uIoc_subset_uIcc hρ)).2
  change ‖∫ ρ in s..t, w ρ * e ρ‖ ≤ _
  rw [he', norm_mul, norm_inv]
  have hJn : ‖J‖ = k := by simp [J, Complex.norm_I, Real.norm_eq_abs, abs_of_pos hk]
  rw [hJn, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ hI))
    (inv_nonneg.mpr hk.le)
  refine (norm_sub_le _ _).trans ?_
  simpa only [norm_mul, hN, mul_one] using
    add_le_add (hB t right_mem_uIcc).1 (hB s left_mem_uIcc).1

private theorem momentum_phase_bound {s t : ℝ} (hs : 0 < s) (hst : s < t)
    {w : Space3 → ℂ} (hw : ContDiff ℝ ∞ w) (hSupp : ∀ k ∉ S s t, w k = 0) :
    ∃ C ≥ 0, ∀ r > 0, ‖∫ k in S s t, w k * cis (‖k‖ * (2*r))‖ ≤ C/r := by
  let F (p : Space3 × ℝ) : ℂ := (p.2 : ℂ)^2 * w (p.2 • p.1)
  let D (p : Space3 × ℝ) : ℂ := fderiv ℝ F p (0,1)
  let P (p : Angle × ℝ) : Space3 × ℝ := (p.1.val,p.2)
  let K : Set (Angle × ℝ) := univ ×ˢ Icc s t
  have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
  have hF : ContDiff ℝ ∞ F := by
    apply ((Complex.ofRealCLM.contDiff.comp contDiff_snd).pow 2).mul
    exact hw.comp (contDiff_snd.smul contDiff_fst)
  have hP : Continuous P := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hD : Continuous D := (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (hF.continuous.comp hP).continuousOn
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (hD.comp hP).continuousOn
  let M := max B 0
  let N := max C 0
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  let L := (M + M + N * |t-s|)/2
  have hL : 0 ≤ L := by dsimp [L, M, N]; positivity
  refine ⟨L * solid.real univ, mul_nonneg hL measureReal_nonneg, ?_⟩
  intro r hr
  let e (ρ : ℝ) := cis (2*r*ρ)
  let V (k : Space3) := w k * cis (‖k‖ * (2*r))
  let G (n : Angle) (ρ : ℝ) := F (n.val,ρ) * e ρ
  let μ := (volume : Measure ℝ).restrict (Ioc s t)
  have hV : Integrable V := by
    apply (hw.continuous.mul (by unfold cis; fun_prop)).integrable_of_hasCompactSupport
    exact HasCompactSupport.intro (isCompact_momentumAnnulus s t) fun k hk => by
      change V k = 0
      dsimp only [V]
      rw [hSupp k hk, zero_mul]
  have hG : Integrable (Function.uncurry G) (solid.prod μ) := by
    have hGC : Continuous (Function.uncurry G) := by
      unfold G Function.uncurry e cis
      exact (hF.continuous.comp hP).mul (by fun_prop)
    dsimp only [μ]
    rw [← Measure.restrict_univ (μ := solid), Measure.prod_restrict]
    exact (hGC.continuousOn.integrableOn_compact hK).mono_set (prod_mono_right Ioc_subset_Icc_self)
  have hPolar : (∫ k in S s t, V k) = ∫ n : Angle, (∫ ρ in s..t, G n ρ) ∂solid := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun k hk => by simp only [V, hSupp k hk, zero_mul]), dipolePolar_complex hV]
    have hOuter (ρ : ℝ) (hρ : ρ ∈ Ioi (0 : ℝ)) :
        (ρ : ℂ)^2 * (∫ n : Angle, V (ρ • n.val) ∂solid) = ∫ n : Angle, G n ρ ∂solid := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun n => ?_
      have hn := mem_sphere_zero_iff_norm.mp n.property
      simp only [G, F, e, V, norm_smul, hn, mul_one,
        Real.norm_of_nonneg (show 0 ≤ ρ from hρ.le), mul_assoc]
      congr 3
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hOuter]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (s := Icc s t) (fun _ hρ => hs.trans_le hρ.1) (fun ρ hρ => ?_)]
    · simp only [intervalIntegral.integral_of_le hst.le, integral_Icc_eq_integral_Ioc]
      exact (integral_integral_swap hG).symm
    · have hn (n : Angle) : G n ρ = 0 := by
        have hn := mem_sphere_zero_iff_norm.mp n.property
        have hx : ρ • n.val ∉ S s t := by
          intro h
          apply hρ.2
          change ‖ρ • n.val‖ ∈ Icc s t at h
          rw [norm_smul, hn, mul_one, Real.norm_of_nonneg (show 0 ≤ ρ from hρ.1.le)] at h
          exact h
        simp only [G, F, hSupp _ hx, mul_zero, zero_mul]
      simp [hn]
  have hN (n : Angle) : ‖∫ ρ in s..t, G n ρ‖ ≤ L/r := by
    let W (ρ : ℝ) := F (n.val,ρ)
    have hW : ContDiff ℝ ∞ W := hF.comp (contDiff_const.prodMk contDiff_id)
    have hd (ρ : ℝ) : deriv W ρ = D (n.val,ρ) := by
      have hpair : HasDerivAt (fun ρ : ℝ => (n.val,ρ)) (0,1) ρ :=
        (hasDerivAt_const ρ n.val).prodMk (hasDerivAt_id' ρ)
      exact ((hF.differentiable (by simp) (n.val,ρ)).hasFDerivAt.comp_hasDerivAt ρ hpair).deriv
    have hbound (ρ : ℝ) (hρ : ρ ∈ uIcc s t) : ‖W ρ‖ ≤ M ∧ ‖deriv W ρ‖ ≤ N := by
      rw [uIcc_of_le hst.le] at hρ
      exact ⟨(hB (x := (n,ρ)) ⟨mem_univ _,hρ⟩).trans (le_max_left _ _),
        by rw [hd ρ]; exact (hC (x := (n,ρ)) ⟨mem_univ _,hρ⟩).trans (le_max_left _ _)⟩
    have h := linear_phase_integral_bound (by positivity : 0 < 2*r) hW hbound
    dsimp only [G, e, L]
    exact h.trans_eq (by ring)
  change ‖∫ k in S s t, V k‖ ≤ _
  rw [hPolar]
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ hN)).trans_eq (by ring)

private theorem measurable_slope :
    Measurable (fun p : Space3 × ℝ => oddQuadrupoleRaySlope p.1 p.2) := by
  simp only [oddQuadrupoleRaySlope, rayMomentTwo, rayMomentOne, rayIntegral, rayExp, markFrequency]
  fun_prop

private def slopeRemainder (j e v : ℂ) : ℂ :=
  -6 * e / j + (18 * e + 6) * v / j^2 - 24 * (e - 1) * v^2 / j^3

private theorem slopeRemainder_factor {k : Space3} (hk : k ≠ 0) {r : ℝ} (hr : 0 < r) :
    oddQuadrupoleRaySlope k r - rayExp (markFrequency k) r =
      (r : ℂ)⁻¹ * slopeRemainder (markFrequency k) (rayExp (markFrequency k) r) (r : ℂ)⁻¹ := by
  unfold slopeRemainder oddQuadrupoleRaySlope rayMomentTwo rayMomentOne rayIntegral
  dsimp only
  field_simp [markFrequency_ne_zero hk, Complex.ofReal_ne_zero.mpr hr.ne']
  ring

private theorem slopeRemainder_bound {s t : ℝ} (hs : 0 < s) :
    ∃ M ≥ 0, ∀ k ∈ S s t, ∀ r ≥ (1 : ℝ),
      ‖oddQuadrupoleRaySlope k r - rayExp (markFrequency k) r‖ ≤ M/r := by
  let B := Metric.closedBall (0 : ℂ) 1
  let K := S s t ×ˢ (B ×ˢ B)
  let f (p : Space3 × (ℂ × ℂ)) := slopeRemainder (markFrequency p.1) p.2.1 p.2.2
  have hK : IsCompact K := (isCompact_momentumAnnulus s t).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hJ : ContinuousOn (fun p : Space3 × (ℂ × ℂ) => markFrequency p.1) K :=
    (continuous_markFrequency.comp continuous_fst).continuousOn
  have hJ₀ (p : Space3 × (ℂ × ℂ)) (hp : p ∈ K) : markFrequency p.1 ≠ 0 :=
    markFrequency_ne_zero (norm_pos_iff.mp (hs.trans_le hp.1.1))
  have hE : ContinuousOn (fun p : Space3 × (ℂ × ℂ) => p.2.1) K :=
    (continuous_fst.comp continuous_snd).continuousOn
  have hV : ContinuousOn (fun p : Space3 × (ℂ × ℂ) => p.2.2) K :=
    (continuous_snd.comp continuous_snd).continuousOn
  have hf : ContinuousOn f K := by
    unfold f slopeRemainder
    exact (((continuousOn_const.mul hE).div hJ hJ₀).add
      ((((continuousOn_const.mul hE).add continuousOn_const).mul hV).div (hJ.pow 2)
        (fun p hp => pow_ne_zero 2 (hJ₀ p hp)))).sub
      (((continuousOn_const.mul (hE.sub continuousOn_const)).mul (hV.pow 2)).div (hJ.pow 3)
        (fun p hp => pow_ne_zero 3 (hJ₀ p hp)))
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hf
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro k hk r hr
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hk₀ : k ≠ 0 := norm_pos_iff.mp (hs.trans_le hk.1)
  have hE' : rayExp (markFrequency k) r ∈ B := by
    change rayExp (markFrequency k) r ∈ Metric.closedBall (0 : ℂ) 1
    rw [Metric.mem_closedBall, dist_zero_right, markFrequency_rayExp]
    exact (Complex.norm_exp_I_mul_ofReal _).le
  have hV' : (r : ℂ)⁻¹ ∈ B := by
    change (r : ℂ)⁻¹ ∈ Metric.closedBall (0 : ℂ) 1
    rw [Metric.mem_closedBall, dist_zero_right, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr₀]
    exact inv_le_one_of_one_le₀ hr
  rw [slopeRemainder_factor hk₀ hr₀, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr₀, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left
    ((hM (x := (k,rayExp (markFrequency k) r,(r : ℂ)⁻¹)) ⟨hk,hE',hV'⟩).trans (le_max_left _ _))
    (inv_nonneg.mpr hr₀.le)

private theorem annularSlope_bound {s t : ℝ} (hs : 0 < s) (hst : s < t)
    {w : Space3 → ℂ} (hw : ContDiff ℝ ∞ w) (hSupp : ∀ k ∉ S s t, w k = 0) :
    ∃ C ≥ 0, ∀ r ≥ (1 : ℝ), ‖∫ k in S s t, w k * oddQuadrupoleRaySlope k r‖ ≤ C/r := by
  let μ := (volume : Measure Space3).restrict (S s t)
  have hwI : Integrable w μ := hw.continuous.continuousOn.integrableOn_compact
    (isCompact_momentumAnnulus s t)
  obtain ⟨A,hA,hphase⟩ := momentum_phase_bound hs hst hw hSupp
  obtain ⟨M,hM,hrem⟩ := slopeRemainder_bound (t := t) hs
  let N := ∫ k, ‖w k‖ ∂μ
  have hn : 0 ≤ N := integral_nonneg fun _ => norm_nonneg _
  refine ⟨A + M*N, add_nonneg hA (mul_nonneg hM hn), ?_⟩
  intro r hr
  let E (k : Space3) := w k * rayExp (markFrequency k) r
  let D (k : Space3) := w k * (oddQuadrupoleRaySlope k r - rayExp (markFrequency k) r)
  have hC (k : Space3) : ‖rayExp (markFrequency k) r‖ = 1 := by
    rw [markFrequency_rayExp]
    exact Complex.norm_exp_I_mul_ofReal _
  have hE : Integrable E μ := by
    refine hwI.norm.mono' (hw.continuous.measurable.mul
      (continuous_rayExp.comp (continuous_id.prodMk continuous_const)).measurable
        |>.aestronglyMeasurable) ?_
    exact ae_of_all _ fun k => by simp only [E, norm_mul, hC, mul_one, le_refl]
  have hD (k : Space3) (hk : k ∈ S s t) : ‖D k‖ ≤ M/r * ‖w k‖ := by
    dsimp only [D]
    rw [norm_mul, mul_comm (M/r)]
    exact mul_le_mul_of_nonneg_left (hrem k hk r hr) (norm_nonneg _)
  have hDI : Integrable D μ := by
    have hMeas : Measurable (fun k : Space3 => (k,r)) := measurable_id.prodMk measurable_const
    have hDM : Measurable D := hw.continuous.measurable.mul ((measurable_slope.comp hMeas).sub
      (continuous_rayExp.comp (continuous_id.prodMk continuous_const)).measurable)
    exact (hwI.norm.const_mul (M/r)).mono' hDM.aestronglyMeasurable
      (ae_restrict_mem (isCompact_momentumAnnulus s t).measurableSet |>.mono hD)
  have hSum : (∫ k, w k * oddQuadrupoleRaySlope k r ∂μ) =
      (∫ k, E k ∂μ) + (∫ k, D k ∂μ) := by
    rw [← integral_add hE hDI]
    exact integral_congr_ae (ae_of_all _ fun k => by dsimp [E,D]; ring)
  change ‖∫ k, w k * oddQuadrupoleRaySlope k r ∂μ‖ ≤ _
  rw [hSum]
  have hEbound : ‖∫ k, E k ∂μ‖ ≤ A/r := by
    simpa only [E, μ, markFrequency_rayExp] using hphase r (zero_lt_one.trans_le hr)
  have hDbound : ‖∫ k, D k ∂μ‖ ≤ M/r * N := by
    refine (norm_integral_le_of_norm_le ((hwI.norm).const_mul (M/r))
      (ae_restrict_mem (isCompact_momentumAnnulus s t).measurableSet |>.mono hD)).trans_eq ?_
    exact integral_const_mul _ _
  exact ((norm_add_le _ _).trans (add_le_add hEbound hDbound)).trans_eq (by ring)

/-- Give the full ray integrability premise of the annular pairing for a
smooth momentum coefficient supported in a compact positive annulus. -/
theorem oddQuadrupoleAnnularFlux_integrable {s t : ℝ} (hs : 0 < s) (hst : s < t)
    {w : Space3 → ℂ} (hw : ContDiff ℝ ∞ w) (hSupp : ∀ k ∉ S s t, w k = 0)
    {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (ha : 0 < a)
    (hb : ∀ r ≥ b, g r = 0) :
    IntegrableOn (fun r => ((∫ k in S s t, w k * oddQuadrupoleRaySlope k r) *
      (tensorT g r : ℂ)).re) (Ioi a) := by
  let μ := (volume : Measure Space3).restrict (S s t)
  let R := max a (max b 1)
  have haR : a ≤ R := le_max_left _ _
  have hbR : b ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have h₁R : 1 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  let F (k : Space3) (r : ℝ) := (w k * oddQuadrupoleRaySlope k r) * (tensorT g r : ℂ)
  let f (r : ℝ) := (∫ k, F k r ∂μ).re
  have hf_eq (r : ℝ) : f r = ((∫ k in S s t, w k * oddQuadrupoleRaySlope k r) *
      (tensorT g r : ℂ)).re := by simp only [f, F, μ, integral_mul_const]
  have hP : Continuous (profilePrimitive g) :=
    continuous_iff_continuousAt.mpr fun r => (profilePrimitive_hasDerivAt hg r).continuousAt
  have hT : ContinuousOn (tensorT g) (Ici a) := by
    unfold tensorT
    exact hg.continuousOn.sub ((continuousOn_const.div continuousOn_id
      (fun _ hr => (ha.trans_le hr).ne')).mul hP.continuousOn)
  have hFC : ContinuousOn (Function.uncurry F) (S s t ×ˢ Icc a R) := by
    refine (((hw.continuous.comp continuous_fst).continuousOn).mul
      ((continuousOn_raySlope (t := t) hs ha).mono
        (prod_mono_right fun _ hr => hr.1))).mul ?_
    exact Complex.continuous_ofReal.comp_continuousOn
      (hT.comp continuous_snd.continuousOn (fun _ hp => hp.2.1))
  have hFint : Integrable (Function.uncurry F) (μ.prod ((volume : Measure ℝ).restrict (Ioc a R))) := by
    dsimp only [μ]
    rw [Measure.prod_restrict]
    exact (hFC.integrableOn_compact ((isCompact_momentumAnnulus s t).prod isCompact_Icc)).mono_set
      (prod_mono_right Ioc_subset_Icc_self)
  have hLocal : IntegrableOn f (Ioc a R) :=
    Complex.reCLM.integrable_comp hFint.integral_prod_right
  have hTM : Measurable (tensorT g) := by
    change Measurable (fun r => g r - 2 / r * profilePrimitive g r)
    exact hg.measurable.sub ((measurable_const.div measurable_id).mul hP.measurable)
  have hFM : Measurable (Function.uncurry F) :=
    ((hw.continuous.measurable.comp measurable_fst).mul measurable_slope).mul
      (Complex.continuous_ofReal.measurable.comp (hTM.comp measurable_snd))
  have hMeas : AEStronglyMeasurable f ((volume : Measure ℝ).restrict (Ioi R)) :=
    (Complex.continuous_re.measurable.comp
      (hFM.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable).aestronglyMeasurable
  obtain ⟨C,hC,hTail⟩ := annularSlope_bound hs hst hw hSupp
  let A := |2 * profilePrimitive g b|
  have hMajor : IntegrableOn (fun r : ℝ => (C * A) * r ^ (-2 : ℝ)) (Ioi R) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) (ha.trans_le haR)).const_mul _
  have hOuter : IntegrableOn f (Ioi R) := by
    refine hMajor.mono' hMeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr₁ : 1 ≤ r := h₁R.trans hr.le
    have hr₀ : 0 < r := zero_lt_one.trans_le hr₁
    have hm : |tensorT g r| = A/r := by
      rw [tensorT_exterior hg hb (hbR.trans hr.le)]
      rw [show -(2 / r) * (∫ y in (0 : ℝ)..b, g y) =
        -(2 * profilePrimitive g b / r) by unfold profilePrimitive; ring,
        abs_neg, abs_div, abs_of_pos hr₀]
    rw [hf_eq]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hm]
    calc
      _ ≤ (C/r) * (A/r) :=
        mul_le_mul_of_nonneg_right (hTail r hr₁) (div_nonneg (abs_nonneg _) hr₀.le)
      _ = _ := by
        rw [Real.rpow_neg hr₀.le, Real.rpow_two]
        ring
  rw [← show Ioc a R ∪ Ioi R = Ioi a from Ioc_union_Ioi_eq_Ioi haR]
  simpa only [← hf_eq] using hLocal.union hOuter

end QG.Scalar.Laboratory
