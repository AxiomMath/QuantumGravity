import QG.Scalar.Scattering.SoftLimits.Marks.FieldDilation

/-! Slow dilations and oscillatory cancellation on a fixed shell ball. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel

open private cis_integral_tendsto from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSplitPairPhase

/-- Approximate phase covariance under each positive slow dilation forces the
unweighted integral to vanish when the limiting phase is nonzero almost everywhere. -/
theorem softMark_slow_dilation {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasureSpace H] [BorelSpace H]
    [Measure.IsAddHaarMeasure (volume : Measure H)] (T : ℕ → ℝ) (hT : Tendsto T atTop atTop)
    (φ : H → ℝ) (hm : Measurable φ) (hφ : ∀ᵐ x ∂volume, φ x ≠ 0)
    (f : ℕ → H → ℂ) (hf : ∀ᶠ j in atTop, Measurable (f j)) {C R : ℝ}
    (hb : ∀ᶠ j in atTop, ∀ x, ‖f j x‖ ≤ C ∧ (R < ‖x‖ → f j x = 0))
    (hd : ∀ b : ℝ, 0 < b → ∀ᵐ x ∂volume,
      Tendsto (fun j => f j ((1 + b / T j) • x) - cis (b * φ x) * f j x) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, f j x) atTop (𝓝 0) := by
  let S := Metric.closedBall (0 : H) R
  let B := S.indicator (fun _ => C)
  let K := ∫ x, B x
  let I (j : ℕ) := ∫ x, f j x
  let F (b : ℝ) (j : ℕ) (x : H) := cis (b * φ x) * f j x
  have hC : 0 ≤ C := by
    obtain ⟨j, hj⟩ := hb.exists
    exact (norm_nonneg (f j 0)).trans (hj 0).1
  have hB : Integrable B volume :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  have hB₀ (x : H) : 0 ≤ B x := by
    by_cases hx : x ∈ S <;> simp [B, hx, hC]
  have hb' : ∀ᶠ j in atTop, ∀ x, ‖f j x‖ ≤ B x := by
    filter_upwards [hb] with j hj x
    by_cases hx : x ∈ S
    · simpa only [B, indicator_of_mem hx] using (hj x).1
    · have hx' : R < ‖x‖ := lt_of_not_ge (by
        simpa only [S, Metric.mem_closedBall, dist_zero_right] using hx)
      simp only [B, indicator_of_notMem hx, (hj x).2 hx', norm_zero, le_refl]
  have hc : Measurable cis := by
    have : Continuous cis := by unfold cis; fun_prop
    exact this.measurable
  have hcis (u : ℝ) : ‖cis u‖ = 1 := Complex.norm_exp_I_mul_ofReal u
  have hFI (j : ℕ) (hj : Measurable (f j)) (b : ℝ) : Measurable (F b j) :=
    (hc.comp (measurable_const.mul hm)).mul hj
  have hFn (j : ℕ) (b : ℝ) (x : H) : ‖F b j x‖ = ‖f j x‖ := by
    simp only [F, norm_mul, hcis, one_mul]
  have hInt {g : H → ℂ} (hg : Measurable g) (hgB : ∀ x, ‖g x‖ ≤ B x) :
      Integrable g volume ∧ ‖∫ x, g x‖ ≤ K := by
    have hi := hB.mono' hg.aestronglyMeasurable (.of_forall hgB)
    exact ⟨hi, (norm_integral_le_integral_norm g).trans (integral_mono hi.norm hB hgB)⟩

  have hfixed (b : ℝ) (hb₀ : 0 < b) :
      Tendsto (fun j => I j - ∫ x, F b j x) atTop (𝓝 0) := by
    let a (j : ℕ) := 1 + b / T j
    let N := Module.finrank ℝ H
    let D (j : ℕ) (x : H) := f j (a j • x) - F b j x
    let J (j : ℕ) := ∫ x, f j (a j • x)
    have ha : Tendsto a atTop (𝓝 1) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := b)).div_atTop hT)
    have hpow : Tendsto (fun j => a j ^ N) atTop (𝓝 1) := by
      simpa only [one_pow] using ha.pow N
    have ha₁ : ∀ᶠ j in atTop, 1 ≤ a j := by
      filter_upwards [hT.eventually (eventually_ge_atTop (0 : ℝ))] with j hj
      exact le_add_of_nonneg_right (div_nonneg hb₀.le hj)
    have hDilB : ∀ᶠ j in atTop, ∀ x, ‖f j (a j • x)‖ ≤ B x := by
      filter_upwards [hb, ha₁] with j hj hj₁ x
      by_cases hx : x ∈ S
      · simpa only [B, indicator_of_mem hx] using (hj (a j • x)).1
      · have hx' : R < ‖x‖ := lt_of_not_ge (by
          simpa only [S, Metric.mem_closedBall, dist_zero_right] using hx)
        have hnorm : ‖x‖ ≤ ‖a j • x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hj₁)]
          exact le_mul_of_one_le_left (norm_nonneg x) hj₁
        simp only [B, indicator_of_notMem hx, (hj _).2 (hx'.trans_le hnorm), norm_zero, le_refl]
    have hDilM : ∀ᶠ j in atTop, Measurable (fun x => f j (a j • x)) :=
      hf.mono fun j hj => hj.comp (measurable_id.const_smul (a j))
    have hD : Tendsto (fun j => ∫ x, D j x) atTop (𝓝 0) := by
      rw [← integral_zero H ℂ]
      refine tendsto_integral_filter_of_dominated_convergence (fun x => B x + B x) ?_ ?_
        (hB.add hB) (hd b hb₀)
      · filter_upwards [hf, hDilM] with j hj hDj
        exact (hDj.sub (hFI j hj b)).aestronglyMeasurable
      · filter_upwards [hb', hDilB] with j hj hDj
        exact .of_forall fun x => (norm_sub_le _ _).trans
          (add_le_add (hDj x) ((hFn j b x).symm ▸ hj x))
    have hErr : Tendsto (fun j => (a j ^ N - 1) • J j) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun j => ‖a j ^ N - 1‖ * K) ?_ ?_
      · filter_upwards [hDilM, hDilB] with j hmj hBj
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hInt hmj hBj).2 (norm_nonneg _)
      · have h := (hpow.sub (tendsto_const_nhds (x := (1 : ℝ)))).norm.mul_const K
        simpa only [sub_self, norm_zero, zero_mul] using h
    have hSum : Tendsto (fun j => (∫ x, D j x) + (a j ^ N - 1) • J j) atTop (𝓝 0) := by
      simpa only [zero_add] using hD.add hErr
    refine hSum.congr' ?_
    filter_upwards [hf, hb', hDilM, hDilB, ha₁] with j hjm hjb hdjm hdjb ha
    have hscale : a j ^ N • J j = I j := by
      change a j ^ N • (∫ x, f j (a j • x)) = ∫ x, f j x
      rw [Measure.integral_comp_smul_of_nonneg volume (f j) (a j) (hR := zero_le_one.trans ha),
        smul_smul,mul_inv_cancel₀ (pow_ne_zero N (zero_lt_one.trans_le ha).ne'),one_smul]
    have hsub : (∫ x, D j x) = J j - ∫ x, F b j x := by
      exact integral_sub (hInt hdjm hdjb).1
        (hInt (hFI j hjm b) (fun x => (hFn j b x).symm ▸ hjb x)).1
    rw [hsub, sub_smul, one_smul, ← hscale]
    abel

  let A := Ioo (1 : ℝ) 2
  let ν := volume.restrict A
  have hA : MeasurableSet A := measurableSet_Ioo
  let : IsFiniteMeasure ν := ⟨by
    rw [show ν univ = volume A by simp [ν]]
    exact measure_Ioo_lt_top⟩
  have hν : ν.real univ = 1 := by
    rw [measureReal_def, show ν univ = volume A by simp [ν], Real.volume_Ioo]
    norm_num
  let G (U : ℝ) (j : ℕ) (p : ℝ × H) := F (U * p.1) j p.2
  let Avg (U : ℝ) (j : ℕ) := ∫ r, (∫ x : H, G U j (r,x)) ∂ν
  let P (U : ℝ) (p : H × ℝ) := cis (U * p.2 * φ p.1)
  let Osc (U : ℝ) (x : H) := ∫ r, P U (x,r) ∂ν
  have hGm (U : ℝ) (j : ℕ) (hj : Measurable (f j)) : Measurable (G U j) :=
    (hc.comp ((measurable_const.mul measurable_fst).mul (hm.comp measurable_snd))).mul
      (hj.comp measurable_snd)
  have hPm (U : ℝ) : Measurable (P U) :=
    hc.comp ((measurable_const.mul measurable_snd).mul (hm.comp measurable_fst))
  have hOscm (U : ℝ) : Measurable (Osc U) :=
    ((hPm U).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hOscB (U : ℝ) (x : H) : ‖Osc U x‖ ≤ 1 := calc
    _ ≤ ∫ r, ‖P U (x,r)‖ ∂ν := norm_integral_le_integral_norm _
    _ = 1 := by simp only [P, hcis, integral_const, hν, smul_eq_mul, mul_one]

  have hAvg (U : ℝ) (hU : 0 < U) :
      Tendsto (fun j => I j - Avg U j) atTop (𝓝 0) := by
    let E (j : ℕ) (r : ℝ) := I j - ∫ x, G U j (r,x)
    have he : ∀ᵐ r ∂ν, Tendsto (fun j => E j r) atTop (𝓝 0) := by
      filter_upwards [ae_restrict_mem hA] with r hr
      exact hfixed (U * r) (mul_pos hU (zero_lt_one.trans hr.1))
    have hEm : ∀ᶠ j in atTop, Measurable (E j) := by
      filter_upwards [hf] with j hj
      exact measurable_const.sub ((hGm U j hj).stronglyMeasurable.integral_prod_right').measurable
    have hEb : ∀ᶠ j in atTop, ∀ r, ‖E j r‖ ≤ K + K := by
      filter_upwards [hf, hb'] with j hjm hjb r
      exact (norm_sub_le _ _).trans (add_le_add (hInt hjm hjb).2
        (hInt (hFI j hjm (U * r)) (fun x => (hFn j (U * r) x).symm ▸ hjb x)).2)
    have hElim : Tendsto (fun j => ∫ r, E j r ∂ν) atTop (𝓝 0) := by
      rw [← integral_zero ℝ ℂ (μ := ν)]
      exact tendsto_integral_filter_of_dominated_convergence (fun _ => K + K)
        (hEm.mono fun _ hj => hj.aestronglyMeasurable)
        (hEb.mono fun _ hj => .of_forall hj) (integrable_const _) he
    refine hElim.congr' ?_
    filter_upwards [hEm, hEb] with j hjm hjb
    have hEi : Integrable (E j) ν :=
      (integrable_const (K + K)).mono' hjm.aestronglyMeasurable (.of_forall hjb)
    have hInner : Integrable (fun r => ∫ x, G U j (r,x)) ν := by
      refine ((integrable_const (I j)).sub hEi).congr (.of_forall fun r => ?_)
      change I j - (I j - ∫ x, G U j (r,x)) = _
      exact sub_sub_cancel _ _
    rw [show E j = (fun r => I j - ∫ x, G U j (r,x)) from rfl,
      integral_sub (integrable_const _) hInner, integral_const, hν, one_smul]

  let Major (U : ℝ) (x : H) := B x * ‖Osc U x‖
  have hMajorM (U : ℝ) : AEStronglyMeasurable (Major U) volume :=
    hB.aestronglyMeasurable.mul (hOscm U).norm.aestronglyMeasurable
  have hMajorB (U : ℝ) (x : H) : ‖Major U x‖ ≤ B x := by
    change ‖B x * ‖Osc U x‖‖ ≤ B x
    rw [Real.norm_of_nonneg (mul_nonneg (hB₀ x) (norm_nonneg _))]
    exact mul_le_of_le_one_right (hB₀ x) (hOscB U x)
  have hMajor (U : ℝ) : ∀ᶠ j in atTop, ‖Avg U j‖ ≤ ∫ x, Major U x := by
    filter_upwards [hf, hb'] with j hjm hjb
    have hGi : Integrable (G U j) (ν.prod volume) :=
      (hB.comp_snd ν).mono' (hGm U j hjm).aestronglyMeasurable
        (.of_forall fun p => (hFn j (U * p.1) p.2).symm ▸ hjb p.2)
    have hprod : Avg U j = ∫ x, Osc U x * f j x := by
      unfold Avg
      rw [← integral_prod _ hGi, integral_prod_symm _ hGi]
      apply integral_congr_ae
      exact .of_forall fun x => integral_mul_const (f j x) (fun r => P U (x,r))
    have hprodB (x : H) : ‖Osc U x * f j x‖ ≤ Major U x := by
      change ‖Osc U x * f j x‖ ≤ B x * ‖Osc U x‖
      rw [norm_mul, mul_comm (B x)]
      exact mul_le_mul_of_nonneg_left (hjb x) (norm_nonneg _)
    rw [hprod]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (.of_forall fun _ => norm_nonneg _) ?_ (.of_forall hprodB))
    exact hB.mono' (hMajorM U) (.of_forall (hMajorB U))

  have hOscLim : ∀ᵐ x ∂volume, Tendsto (fun U => Osc U x) atTop (𝓝 0) := by
    filter_upwards [hφ] with x hx
    have hfreq : Tendsto (fun U : ℝ => -(U * φ x)) atTop (cocompact ℝ) := by
      rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
      change Tendsto (fun U : ℝ => ‖-(U * φ x)‖) atTop atTop
      simp only [norm_neg, norm_mul]
      have hnorm : Tendsto (fun U : ℝ => ‖U‖) atTop atTop :=
        tendsto_norm_cocompact_atTop.comp (tendsto_id.mono_right atTop_le_cocompact)
      exact hnorm.atTop_mul_const (norm_pos_iff.mpr hx)
    refine ((cis_integral_tendsto (A.indicator (fun _ => (1 : ℂ)))).comp hfreq).congr fun U => ?_
    change (∫ r, cis (-(-(U * φ x) * r)) * A.indicator (fun _ => (1 : ℂ)) r) =
      ∫ r in A, P U (x,r)
    rw [← integral_indicator hA]
    apply integral_congr_ae
    exact .of_forall fun r => by
      by_cases hr : r ∈ A
      · simp only [indicator_of_mem hr, mul_one, P, neg_mul, neg_neg]
        rw [mul_right_comm U (φ x) r]
      · simp only [indicator_of_notMem hr, mul_zero]
  have hMajorLim : Tendsto (fun U => ∫ x, Major U x) atTop (𝓝 0) := by
    rw [← integral_zero (H) ℝ]
    refine tendsto_integral_filter_of_dominated_convergence B (.of_forall hMajorM)
      (.of_forall fun U => .of_forall (hMajorB U)) hB ?_
    filter_upwards [hOscLim] with x hx
    simpa only [norm_zero, mul_zero] using hx.norm.const_mul (B x)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨U, hU, hUε⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and
      (Metric.tendsto_nhds.1 hMajorLim (ε / 2) (half_pos hε))).exists
  filter_upwards [Metric.tendsto_nhds.1 (hAvg U hU) (ε / 2) (half_pos hε), hMajor U]
    with j hj hbound
  rw [dist_zero_right] at hUε hj ⊢
  have hsum : ‖I j‖ ≤ ‖I j - Avg U j‖ + ‖Avg U j‖ := by
    simpa only [sub_add_cancel] using norm_add_le (I j - Avg U j) (Avg U j)
  have hUε' : (∫ x, Major U x) < ε / 2 :=
    (le_abs_self _).trans_lt (by simpa only [Real.norm_eq_abs] using hUε)
  exact hsum.trans_lt (by linarith)

end QG.Scalar.Scattering
