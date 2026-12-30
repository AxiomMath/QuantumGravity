import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.ProjIcc

/-! Volterra evolution with a time-integrable operator majorant. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Interval NNReal Topology

namespace QG.Scalar.Laboratory.PilotVolterra

variable {E : Type*} [NormedAddCommGroup E]
variable {a b : ℝ} (hab : a ≤ b)

def extend (f : C(Icc a b, E)) (s : ℝ) : E :=
  f (projIcc a b hab s)

theorem continuous_extend (f : C(Icc a b, E)) : Continuous (extend hab f) :=
  f.continuous.comp continuous_projIcc

theorem extend_apply (f : C(Icc a b, E)) (s : Icc a b) : extend hab f s = f s := by
  rw [extend, projIcc_of_mem hab s.property]

include hab in
private theorem intervalIntegrable_subinterval {g : ℝ → E}
    (hg : IntervalIntegrable g volume a b) {t : ℝ} (ht : t ∈ Icc a b) :
    IntervalIntegrable g volume a t :=
  hg.mono_set' (uIoc_subset_uIoc_of_uIcc_subset_uIcc
    (uIcc_subset_uIcc_left (uIcc_of_le hab ▸ ht)))

include hab in
private theorem integral_weight {g : ℝ → ℝ} (hg : IntervalIntegrable g volume a b)
    {t : ℝ} (ht : t ∈ Icc a b) :
    (∫ s in a..t, g s * Real.exp (2 * ∫ r in a..s, g r)) =
      (Real.exp (2 * ∫ s in a..t, g s) - 1) / 2 := by
  let G (s : ℝ) := 2 * ∫ r in a..s, g r
  have hg' := intervalIntegrable_subinterval hab hg ht
  have hG : AbsolutelyContinuousOnInterval G a t :=
    (hg'.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).const_mul 2
  have hc := hG.continuousOn
  have hGcmp : IsCompact (G '' uIcc a t) := isCompact_uIcc.image_of_continuousOn hc
  obtain ⟨R, hR⟩ := hGcmp.bddAbove
  have hR' : MapsTo G (uIcc a t) (Iic R) := fun s hs => hR (mem_image_of_mem _ hs)
  have hLip : LipschitzOnWith ⟨Real.exp R, (Real.exp_pos _).le⟩ Real.exp (Iic R) := by
    apply (convex_Iic R).lipschitzOnWith_of_nnnorm_deriv_le
      (fun s _ => (Real.hasDerivAt_exp s).differentiableAt)
    intro s hs
    exact_mod_cast (show ‖deriv Real.exp s‖ ≤ Real.exp R by
      rw [(Real.hasDerivAt_exp s).deriv, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr hs)
  have hAc : AbsolutelyContinuousOnInterval (fun s => Real.exp (G s)) a t :=
    hLip.comp_absolutelyContinuousOnInterval hR' hG
  have he : (∫ s in a..t, deriv (fun s => Real.exp (G s)) s) =
      ∫ s in a..t, 2 * (g s * Real.exp (G s)) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hg'.ae_hasDerivAt_integral] with s hs hmem
    have hd := ((hs (uIoc_subset_uIcc hmem) a left_mem_uIcc).const_mul 2).exp
    convert hd.deriv using 1; ring
  rw [intervalIntegral.integral_const_mul, hAc.integral_deriv_eq_sub] at he
  have hGa : G a = 0 := by simp [G]
  rw [hGa, Real.exp_zero] at he
  change (∫ s in a..t, g s * Real.exp (G s)) = (Real.exp (G t) - 1) / 2
  linarith


variable [NormedSpace ℂ E] [CompleteSpace E]

private def scale (f : C(Icc a b, ℝ)) (v : C(Icc a b, E)) : C(Icc a b, E) :=
  ⟨fun t => f t • v t, f.continuous.smul v.continuous⟩

/-- An integrable bound on the operator norms gives a unique continuous
solution of the Volterra equation on the compact forward interval.
The factor two comes from the exponential weight used for contraction. -/
theorem solve (A : ℝ → E →L[ℂ] E) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b)
    (hA : ∀ᵐ s ∂volume.restrict (Ioc a b), ‖A s‖ ≤ g s)
    (hInt : ∀ f : C(Icc a b, E), IntervalIntegrable (fun s => A s (extend hab f s)) volume a b)
    (v : E) :
    ∃ f : C(Icc a b, E),
      (∀ t : Icc a b, f t = v + ∫ s in a..t, A s (extend hab f s)) ∧
      (∀ t : Icc a b, ‖f t‖ ≤ 2 * Real.exp (2 * ∫ s in a..t, g s) * ‖v‖) ∧
      ∀ k : C(Icc a b, E),
        (∀ t : Icc a b, k t = v + ∫ s in a..t, A s (extend hab k s)) → k = f := by
  let I := Icc a b
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let W (t : ℝ) := Real.exp (2 * ∫ s in a..t, g s)
  have hW : ContinuousOn W I := by
    have h := intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc
    rw [uIcc_of_le hab] at h
    exact (continuousOn_const.mul h).rexp
  let weight : C(I, ℝ) := ⟨fun t => W t, continuousOn_iff_continuous_domRestrict.mp hW⟩
  let inverse : C(I, ℝ) := ⟨fun t => (W t)⁻¹, weight.continuous.inv₀ fun _ => (Real.exp_pos _).ne'⟩
  have hw (t : I) : 0 < W t := Real.exp_pos _
  have hw₁ (t : I) : 1 ≤ W t := by
    change 1 ≤ Real.exp (2 * ∫ s in a..↑t, g s)
    rw [Real.one_le_exp_iff]
    apply mul_nonneg (by norm_num)
    rw [intervalIntegral.integral_of_le t.property.1]
    apply integral_nonneg_of_ae
    exact (hA.filter_mono (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right t.property.2) le_rfl))).mono
      fun s hs => (norm_nonneg (A s)).trans hs
  let V (f : C(I, E)) : C(I, E) := ⟨fun t => ∫ s in a..t, A s (extend hab f s),
    continuousOn_iff_continuous_domRestrict.mp (by
      have h := intervalIntegral.continuousOn_primitive_interval' (hInt f) left_mem_uIcc
      rwa [uIcc_of_le hab] at h)⟩
  let T (f : C(I, E)) : C(I, E) := scale inverse (ContinuousMap.const _ v + V (scale weight f))
  have hsub (f k : C(I, E)) (t : I) :
      T f t - T k t = (W t)⁻¹ • V (scale weight (f - k)) t := by
    change (W t)⁻¹ • (v + V (scale weight f) t) -
      (W t)⁻¹ • (v + V (scale weight k) t) = _
    rw [← smul_sub, add_sub_add_left_eq_sub]
    congr 1
    change (∫ s in a..t, A s (extend hab (scale weight f) s)) -
      (∫ s in a..t, A s (extend hab (scale weight k) s)) = _
    rw [← intervalIntegral.integral_sub
      (intervalIntegrable_subinterval hab (hInt _) t.property)
      (intervalIntegrable_subinterval hab (hInt _) t.property)]
    apply intervalIntegral.integral_congr
    intro s _
    simp [extend, scale, smul_sub]
  have hV (f : C(I, E)) (t : I) : ‖V (scale weight f) t‖ ≤ (W t - 1) / 2 * ‖f‖ := by
    have hGt : IntervalIntegrable (fun s => g s * W s) volume a t :=
      (intervalIntegrable_subinterval hab hg t.property).mul_continuousOn
        (hW.mono (uIcc_of_le t.property.1 ▸ Icc_subset_Icc_right t.property.2))
    have hGt' : Integrable (fun s => g s * W s * ‖f‖) (volume.restrict (Ioc a t)) :=
      hGt.1.mul_const _
    change ‖∫ s in a..t, A s (extend hab (scale weight f) s)‖ ≤ _
    rw [intervalIntegral.integral_of_le t.property.1]
    refine (norm_integral_le_of_norm_le hGt' ?_).trans_eq ?_
    · filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right t.property.2) le_rfl) hA,
        ae_restrict_mem measurableSet_Ioc] with s hs hst
      let r : I := ⟨s, hst.1.le, hst.2.trans t.property.2⟩
      rw [show s = (r : ℝ) from rfl, extend_apply]
      change ‖A s (W s • f r)‖ ≤ g s * W s * ‖f‖
      refine ((A s).le_of_opNorm_le hs _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm r)
        (mul_nonneg ((norm_nonneg (A s)).trans hs) (Real.exp_pos _).le)
    · rw [integral_mul_const, ← intervalIntegral.integral_of_le t.property.1]
      exact congrArg (· * ‖f‖) (integral_weight hab hg t.property)
  have hT : ContractingWith (1/2 : ℝ≥0) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f k => ?_⟩
    simp only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro t
    change ‖T f t - T k t‖ ≤ 1 / 2 * ‖f - k‖
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hw t).le)]
    refine (mul_le_mul_of_nonneg_left (hV (f-k) t) (inv_nonneg.mpr (hw t).le)).trans ?_
    have hWt : (W t)⁻¹ * ((W t - 1) / 2) ≤ 1/2 := by
      rw [← div_eq_inv_mul, div_le_iff₀ (hw t)]
      linarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hWt (norm_nonneg _)
  let u := hT.fixedPoint T
  have hu : Function.IsFixedPt T u := hT.fixedPoint_isFixedPt
  let f := scale weight u
  have hf (t : I) : f t = v + V f t := by
    have he := DFunLike.congr_fun hu.eq t
    change (W t)⁻¹ • (v + V f t) = u t at he
    change W t • u t = _
    rw [← he, smul_smul, mul_inv_cancel₀ (hw t).ne', one_smul]
  have huN : ‖u‖ ≤ 2 * ‖v‖ := by
    have hn : ‖T 0‖ ≤ ‖v‖ := (ContinuousMap.norm_le _ (norm_nonneg v)).2 fun t => by
      change ‖(W t)⁻¹ • (v + V (scale weight 0) t)‖ ≤ ‖v‖
      have hz : V (scale weight 0) t = 0 := by
        change (∫ s in a..t, A s (extend hab (scale weight 0) s)) = 0
        simp [extend, scale]
      rw [hz, add_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hw t).le)]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (hw₁ t))
    have hnorm := hT.toLipschitzWith.dist_le_mul u 0
    rw [hu.eq, dist_eq_norm, dist_zero_right] at hnorm
    have hs : ‖u‖ ≤ ‖u - T 0‖ + ‖T 0‖ := by
      simpa only [sub_add_cancel] using norm_add_le (u - T 0) (T 0)
    norm_num at hnorm
    linarith
  refine ⟨f, hf, ?_, ?_⟩
  · intro t
    change ‖W t • u t‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (hw t).le]
    calc
      _ ≤ W t * ‖u‖ := mul_le_mul_of_nonneg_left (u.norm_coe_le_norm t) (hw t).le
      _ ≤ W t * (2 * ‖v‖) := mul_le_mul_of_nonneg_left huN (hw t).le
      _ = _ := by unfold W; ring
  · intro k hk
    let û := scale inverse k
    have he : scale weight û = k := by
      ext t
      change W t • ((W t)⁻¹ • k t) = k t
      rw [smul_smul, mul_inv_cancel₀ (hw t).ne', one_smul]
    have hfix : Function.IsFixedPt T û := by
      apply ContinuousMap.ext
      intro t
      change (W t)⁻¹ • (v + V (scale weight û) t) = (W t)⁻¹ • k t
      rw [he]
      exact congrArg ((W t)⁻¹ • ·) (hk t).symm
    rw [← he, hT.fixedPoint_unique' hfix hu]


omit [CompleteSpace E] in
/-- Strong measurability on constant columns extends to a strongly
measurable argument, with no operator-norm measurability hypothesis. -/
theorem aestronglyMeasurable_apply {μ : Measure ℝ} (A : ℝ → E →L[ℂ] E)
    (hA : ∀ v, AEStronglyMeasurable (fun s => A s v) μ)
    {f : ℝ → E} (hf : StronglyMeasurable f) :
    AEStronglyMeasurable (fun s => A s (f s)) μ := by
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n s => A s (hf.approx n s))
  · intro n
    let q := hf.approx n
    let S (v : q.range) : Set ℝ := q ⁻¹' {↑v}
    have hU : ⋃ v, S v = Set.univ := by
      apply Set.eq_univ_of_forall
      intro s
      exact Set.mem_iUnion.mpr ⟨⟨q s, q.mem_range_self s⟩, rfl⟩
    rw [← Measure.restrict_univ (μ := μ), ← hU]
    apply AEStronglyMeasurable.iUnion
    intro v
    apply ((hA v).mono_measure Measure.restrict_le_self).congr
    filter_upwards [ae_restrict_mem (q.measurableSet_preimage {↑v})] with s hs
    exact congrArg (A s) hs.symm
  · exact ae_of_all _ fun s => ((A s).continuous.tendsto _).comp (hf.tendsto_approx s)

variable [TopologicalSpace.SeparableSpace E]

/-- The integrable bound and strong measurability on fixed columns give
Bochner integrability along every continuous column on the interval. -/
theorem intervalIntegrable_apply (A : ℝ → E →L[ℂ] E) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b)
    (hA : ∀ᵐ s ∂volume.restrict (Ioc a b), ‖A s‖ ≤ g s)
    (hm : ∀ v, AEStronglyMeasurable (fun s => A s v) (volume.restrict (Ioc a b)))
    (f : C(Icc a b, E)) :
    IntervalIntegrable (fun s => A s (extend hab f s)) volume a b := by
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
  refine (hg.1.mul_const ‖f‖).mono'
    (aestronglyMeasurable_apply A hm (continuous_extend hab f).stronglyMeasurable) ?_
  exact hA.mono fun s hs =>
    ((A s).le_of_opNorm_le hs _).trans (mul_le_mul_of_nonneg_left
      (f.norm_coe_le_norm _) ((norm_nonneg (A s)).trans hs))

end QG.Scalar.Laboratory.PilotVolterra
