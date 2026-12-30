import QG.Scalar.Scattering.Delay.StarCarrier

/-! The exact star-width principal value is skew-adjoint. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

private theorem measurable_radialKernel (ϑ : Cutoff) (w : Option ℝ) :
    Measurable (fun p : ℝ × ℝ => kernel ϑ w p.1 p.2) := by
  have hW : Continuous (fun p : ℝ × ℝ => effectiveWidth w p.1 p.2) := by
    cases w <;> unfold effectiveWidth <;> fun_prop
  exact ((ϑ.smooth 0).continuous.measurable.comp
    ((measurable_fst.sub measurable_snd).div hW.measurable)).div
      (measurable_const.mul (measurable_fst.sub measurable_snd))

private def comparisonKernel (ϑ : Cutoff) (R : ℝ) (x y : ℝ) : ℂ :=
  ((Icc (-R) R).prod (Icc (-R) R)).indicator
    (fun p => ((kernel ϑ none p.1 p.2 - kernel ϑ (some 1) p.1 p.2 : ℝ) : ℂ)) (x,y)

private theorem comparisonKernel_symm (ϑ : Cutoff) (R x y : ℝ) :
    comparisonKernel ϑ R y x = -comparisonKernel ϑ R x y := by
  have hmem : (y,x) ∈ (Icc (-R) R).prod (Icc (-R) R) ↔
      (x,y) ∈ (Icc (-R) R).prod (Icc (-R) R) := and_comm
  unfold comparisonKernel
  by_cases h : (x,y) ∈ (Icc (-R) R).prod (Icc (-R) R)
  · rw [indicator_of_mem (hmem.mpr h), indicator_of_mem h]
    simp only [kernel_skew ϑ _ x y, Complex.ofReal_sub, Complex.ofReal_neg]
    ring
  · rw [indicator_of_notMem (mt hmem.mp h), indicator_of_notMem h, neg_zero]

private theorem comparisonKernel_control (ϑ : Cutoff) (R : ℝ) :
    ∃ D δ : ℝ, 0 ≤ D ∧ 0 < δ ∧
      ∀ x y, ‖comparisonKernel ϑ R x y‖ ≤ D ∧
        (|x - y| < δ → comparisonKernel ϑ R x y = 0) := by
  obtain ⟨M, a, hM, ha, _, hceil, hflat⟩ := radialCutoff_bounds ϑ
  let w := min 1 (Real.exp (-R / 2))
  let δ := a * w
  have hw : 0 < w := lt_min one_pos (Real.exp_pos _)
  have hδ : 0 < δ := mul_pos ha hw
  let D := 2 * (M / (Real.pi * δ))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D, δ, hD, hδ, fun x y => ?_⟩
  by_cases hp : (x,y) ∈ (Icc (-R) R).prod (Icc (-R) R)
  · have hw₁ : w ≤ effectiveWidth (some 1) x y := min_le_left _ _
    have hw₂ : w ≤ effectiveWidth none x y := by
      refine min_le_min le_rfl (Real.exp_le_exp.mpr ?_)
      linarith [hp.1.1, hp.2.1]
    have hzero (hxy : |x - y| < δ) : comparisonKernel ϑ R x y = 0 := by
      have hcut (W : Option ℝ) (hW : w ≤ effectiveWidth W x y) :
          ϑ.value ((x - y) / effectiveWidth W x y) = 1 := by
        apply hflat
        rw [abs_div, abs_of_pos (hw.trans_le hW), div_lt_iff₀ (hw.trans_le hW)]
        exact hxy.trans_le (mul_le_mul_of_nonneg_left hW ha.le)
      simp only [comparisonKernel, indicator_of_mem hp, kernel, hcut _ hw₁, hcut _ hw₂,
        sub_self, Complex.ofReal_zero]
    refine ⟨?_, hzero⟩
    by_cases hxy : |x - y| < δ
    · rw [hzero hxy, norm_zero]
      exact hD
    · have hbound (W : Option ℝ) : |kernel ϑ W x y| ≤ M / (Real.pi * δ) := by
        simp only [kernel, abs_div, abs_mul, abs_of_pos Real.pi_pos]
        exact div_le_div₀ hM (hceil _) (mul_pos Real.pi_pos hδ)
          (mul_le_mul_of_nonneg_left (le_of_not_gt hxy) Real.pi_pos.le)
      rw [comparisonKernel, indicator_of_mem hp, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_sub _ _).trans ((add_le_add (hbound none) (hbound (some 1))).trans_eq (by
        simp only [D, two_mul]))
  · simp [comparisonKernel, indicator_of_notMem hp, hD]

private def comparisonFibreKernel (ϑ : Cutoff) (R : ℝ) : BoundedFibreKernel ℝ where
  value := comparisonKernel ϑ R
  measurable := by
    exact (Complex.continuous_ofReal.measurable.comp
      ((measurable_radialKernel ϑ none).sub (measurable_radialKernel ϑ (some 1)))).indicator
      (measurableSet_Icc.prod measurableSet_Icc)
  bound := (comparisonKernel_control ϑ R).choose
  bound_nonneg := (comparisonKernel_control ϑ R).choose_spec.choose_spec.1
  entry_le x y := ((comparisonKernel_control ϑ R).choose_spec.choose_spec.2.2 x y).1

private theorem operator_skew {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (K : BoundedFibreKernel X)
    (hK : ∀ x y, K.value y x = -conj (K.value x y)) :
    (K.operator μ).adjoint = -K.operator μ := by
  let J : BoundedFibreKernel X :=
    ⟨fun x y => -K.value x y, K.measurable.neg, K.bound, K.bound_nonneg,
      fun x y => by rw [norm_neg]; exact K.entry_le x y⟩
  rw [K.operator_adjoint μ J (fun x y => by change -K.value y x = _; rw [hK, neg_neg])]
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [J.operator_ae_eq μ u, K.operator_ae_eq μ u, Lp.coeFn_neg (K.operator μ u)]
    with x hJ hK hneg
  rw [hJ]
  change J.act μ u x = (-K.operator μ u) x
  rw [hneg]
  change J.act μ u x = -(K.operator μ u x)
  rw [hK]
  unfold BoundedFibreKernel.act
  simp only [J, neg_mul, integral_neg]

private def intervalMeasure (R : ℝ) : Measure ℝ := volume.restrict (Icc (-R) R)

private instance intervalMeasure_finite (R : ℝ) : IsFiniteMeasure (intervalMeasure R) := by
  unfold intervalMeasure
  infer_instance

private def intervalRestrict (R : ℝ) : StarFibre volume →L[ℂ] StarFibre (intervalMeasure R) :=
  starFibreRestrict Measure.restrict_le_self

private theorem intervalRestrict_ae (R : ℝ) (u : StarFibre volume) :
    intervalRestrict R u =ᵐ[intervalMeasure R] u :=
  starFibreRestrict_ae Measure.restrict_le_self u

private theorem restrictStar_sub_fixed (ϑ : Cutoff) (R : ℝ) (u : StarFibre volume)
    (hu : ∀ᵐ x ∂volume, x ∉ Icc (-R) R → u x = 0) :
    intervalRestrict R (starRadialOperator ϑ u - radialFourierOperator ϑ 1 u) =
      (comparisonFibreKernel ϑ R).operator (intervalMeasure R) (intervalRestrict R u) := by
  let μ := intervalMeasure R
  let K := comparisonFibreKernel ϑ R
  let T := starRadialOperator ϑ u
  let F := radialFourierOperator ϑ 1 u
  have hl : μ ≤ volume := Measure.restrict_le_self
  have hw : WidthValid (some 1) := ⟨one_pos, le_rfl⟩
  obtain ⟨D, δ, _, hδ, hδ'⟩ := comparisonKernel_control ϑ R
  apply Lp.ext
  filter_upwards [intervalRestrict_ae R (T - F), (Lp.coeFn_sub T F).filter_mono (ae_mono hl),
    (starRadialOperator_principal_L2 ϑ u).filter_mono (ae_mono hl),
    (radialFourierOperator_principal ϑ hw u).filter_mono (ae_mono hl),
    K.operator_ae_eq μ (intervalRestrict R u),
    (ae_restrict_mem (μ := volume) measurableSet_Icc :
      ∀ᵐ x ∂μ, x ∈ Icc (-R) R)] with x hread hsub hs hf hK hx
  rw [hread, hsub, hK]
  have hlim := hs.sub hf
  apply tendsto_nhds_unique hlim
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with ε hε hεδ
  change K.act μ (intervalRestrict R u) x =
    (∫ y in excision x ε, (kernel ϑ none x y : ℂ) * u y) -
      ∫ y in excision x ε, (kernel ϑ (some 1) x y : ℂ) * u y
  rw [← integral_sub (radialSlice_integrable_L2 ϑ (w := none) trivial u x hε)
    (radialSlice_integrable_L2 ϑ hw u x hε)]
  calc
    _ = ∫ y, comparisonKernel ϑ R x y * u y ∂μ := by
      apply integral_congr_ae
      filter_upwards [intervalRestrict_ae R u] with y hy
      change comparisonKernel ϑ R x y * intervalRestrict R u y = _
      rw [hy]
    _ = ∫ y, comparisonKernel ϑ R x y * u y := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [comparisonKernel, indicator_of_notMem (fun h => hy h.2), zero_mul]
    _ = ∫ y in excision x ε, comparisonKernel ϑ R x y * u y := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      have hxy : |x - y| ≤ ε := le_of_not_gt hy
      rw [(hδ' x y).2 (hxy.trans_lt hεδ), zero_mul]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hu.filter_mono (ae_mono Measure.restrict_le_self)] with y hy
      by_cases hys : y ∈ Icc (-R) R
      · rw [comparisonKernel, indicator_of_mem (show
          (x,y) ∈ (Icc (-R) R).prod (Icc (-R) R) from ⟨hx, hys⟩), Complex.ofReal_sub,
          sub_mul]
      · simp [hy hys]

private theorem inner_intervalRestrict_left (R : ℝ) (u v : StarFibre volume)
    (hu : ∀ᵐ x ∂volume, x ∉ Icc (-R) R → u x = 0) :
    ⟪intervalRestrict R u, intervalRestrict R v⟫_ℂ = ⟪u, v⟫_ℂ := by
  simp only [L2.inner_def]
  calc
    _ = ∫ x, ⟪u x, v x⟫_ℂ ∂intervalMeasure R := by
      apply integral_congr_ae
      filter_upwards [intervalRestrict_ae R u, intervalRestrict_ae R v] with x hu hv
      rw [hu, hv]
    _ = _ := by
      change (∫ x in Icc (-R) R, ⟪u x, v x⟫_ℂ) = _
      rw [← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      filter_upwards [hu] with x hx
      by_cases hs : x ∈ Icc (-R) R
      · rw [indicator_of_mem hs]
      · simp [hs, hx hs]

private theorem inner_intervalRestrict_right (R : ℝ) (u v : StarFibre volume)
    (hv : ∀ᵐ x ∂volume, x ∉ Icc (-R) R → v x = 0) :
    ⟪intervalRestrict R u, intervalRestrict R v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [← inner_conj_symm, inner_intervalRestrict_left R v u hv, inner_conj_symm]

private theorem compactColumn_skew (ϑ : Cutoff) (R : ℝ) (u v : StarFibre volume)
    (hu : ∀ᵐ x ∂volume, x ∉ Icc (-R) R → u x = 0)
    (hv : ∀ᵐ x ∂volume, x ∉ Icc (-R) R → v x = 0) :
    ⟪u, starRadialOperator ϑ v⟫_ℂ = -⟪starRadialOperator ϑ u, v⟫_ℂ := by
  let B := starRadialOperator ϑ - radialFourierOperator ϑ 1
  let K := comparisonFibreKernel ϑ R
  let μ := intervalMeasure R
  have hK : (K.operator μ).adjoint = -K.operator μ := by
    refine operator_skew μ K fun x y => ?_
    change comparisonKernel ϑ R y x = -conj (comparisonKernel ϑ R x y)
    rw [comparisonKernel_symm]
    congr 1
    unfold comparisonKernel
    by_cases h : (x,y) ∈ (Icc (-R) R).prod (Icc (-R) R)
    · rw [indicator_of_mem h, Complex.conj_ofReal]
    · rw [indicator_of_notMem h, map_zero]
  have hB : ⟪u, B v⟫_ℂ = -⟪B u, v⟫_ℂ := by
    rw [← inner_intervalRestrict_left R u (B v) hu, ← inner_intervalRestrict_right R (B u) v hv]
    change ⟪intervalRestrict R u, intervalRestrict R (starRadialOperator ϑ v -
      radialFourierOperator ϑ 1 v)⟫_ℂ = -⟪intervalRestrict R (starRadialOperator ϑ u -
        radialFourierOperator ϑ 1 u), intervalRestrict R v⟫_ℂ
    rw [restrictStar_sub_fixed ϑ R v hv, restrictStar_sub_fixed ϑ R u hu,
      ← ContinuousLinearMap.adjoint_inner_left, hK, neg_apply, inner_neg_left]
  have hF := ContinuousLinearMap.adjoint_inner_left (radialFourierOperator ϑ 1) v u
  rw [radialFourierOperator_adjoint, neg_apply, inner_neg_left] at hF
  change ⟪u, starRadialOperator ϑ v - radialFourierOperator ϑ 1 v⟫_ℂ =
    -⟪starRadialOperator ϑ u - radialFourierOperator ϑ 1 u, v⟫_ℂ at hB
  simp only [inner_sub_right, inner_sub_left] at hB
  linear_combination hB - hF

/-- The real symmetric-width cutoff gives the true negative adjoint on (L²). -/
theorem starRadialOperator_adjoint (ϑ : Cutoff) :
    (starRadialOperator ϑ).adjoint = -starRadialOperator ϑ := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  let T := starRadialOperator ϑ
  let S : Set (StarFibre volume) :=
    {u | ∃ R : ℝ, ∀ᵐ x ∂volume, x ∉ Icc (-R) R → u x = 0}
  have hd : Dense S := by
    refine (Lp.dense_hasCompactSupport_contDiff (E := ℝ) (F := ℂ)
      (μ := (volume : Measure ℝ)) (p := 2) ENNReal.ofNat_ne_top).mono ?_
    rintro u ⟨f, hf, hc, _⟩
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨R, hf.mono fun x hx hn => hx.trans ?_⟩
    by_contra hne
    apply hn
    have hm := hR (subset_closure hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hm
    exact hm
  have hcore : ∀ u ∈ S, ∀ v ∈ S, ⟪(-T) u, v⟫_ℂ = ⟪u, T v⟫_ℂ := by
    rintro u ⟨R, hR⟩ v ⟨Q, hQ⟩
    rw [neg_apply, inner_neg_left]
    refine (compactColumn_skew ϑ (max R Q) u v ?_ ?_).symm
    · exact hR.mono fun _ h hn => h fun hs => hn
        ⟨(neg_le_neg (le_max_left R Q)).trans hs.1, hs.2.trans (le_max_left R Q)⟩
    · exact hQ.mono fun _ h hn => h fun hs => hn
        ⟨(neg_le_neg (le_max_right R Q)).trans hs.1, hs.2.trans (le_max_right R Q)⟩
  have hv (u : StarFibre volume) (hu : u ∈ S) (v : StarFibre volume) :
      ⟪(-T) u, v⟫_ℂ = ⟪u, T v⟫_ℂ := by
    have hc : IsClosed {v | ⟪(-T) u, v⟫_ℂ = ⟪u, T v⟫_ℂ} :=
      isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner T.continuous)
    exact closure_minimal (fun a ha => hcore u hu a ha) hc (hd v)
  intro u v
  have hc : IsClosed {u | ⟪(-T) u, v⟫_ℂ = ⟪u, T v⟫_ℂ} :=
    isClosed_eq ((-T).continuous.inner continuous_const) (continuous_id.inner continuous_const)
  exact closure_minimal (fun a ha => hv a ha v) hc (hd u)

end QG.Scalar.Scattering
