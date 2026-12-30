import QG.Scalar.Scattering.Radial.RadialProductFree
import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornPhase

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel

private local instance : IsFiniteMeasure phaseTwo :=
  ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩

private abbrev momentFinite_μ := (volume : Measure Space3).prod phaseTwo
private abbrev momentFinite_ν := momentFinite_μ.prod (volume : Measure ℝ)
private abbrev momentFinite_base := (volume : Measure Space3).prod (volume : Measure ℝ)

private def momentFinite_swap : ((Space3 × Angle) × ℝ) ≃ᵐ (Space3 × ℝ) × Angle :=
  MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl Space3).prodCongr MeasurableEquiv.prodComm).trans
      MeasurableEquiv.prodAssoc.symm)

private theorem momentFinite_preserving :
    MeasurePreserving momentFinite_swap momentFinite_ν (momentFinite_base.prod phaseTwo) :=
  ((measurePreserving_prodAssoc (volume : Measure Space3) (volume : Measure ℝ) phaseTwo).symm
    MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id (volume : Measure Space3)).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc (volume : Measure Space3) phaseTwo (volume : Measure ℝ)))

private theorem momentFinite_int_lift {a : Space3 × ℝ → ℝ} (ha : Integrable a momentFinite_base) :
    Integrable (fun z => a (momentFinite_swap z).1) momentFinite_ν ∧
      (∫ z, a (momentFinite_swap z).1 ∂momentFinite_ν) =
        phaseTwo.real univ * ∫ p, a p ∂momentFinite_base := by
  have h := ha.comp_fst phaseTwo
  refine ⟨momentFinite_preserving.integrable_comp_of_integrable h, ?_⟩
  change (∫ z, (a ∘ Prod.fst) (momentFinite_swap z) ∂momentFinite_ν) = _
  rw [momentFinite_preserving.integral_comp' (a ∘ Prod.fst)]
  change (∫ y, a y.1 ∂momentFinite_base.prod phaseTwo) = _
  rw [integral_prod _ h]
  simp only [integral_const, smul_eq_mul, integral_const_mul]

private theorem momentFinite_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  exact integral_congr_ae (ae_of_all _ fun x => (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm)

private theorem momentFinite_integrable {u a : Angle → ℂ}
    (hu : MemLp u 2 phaseTwo) (ha : Measurable a) {C : ℝ} (hb : ∀ θ, ‖a θ‖ ≤ C) :
    Integrable (fun θ => a θ * u θ) phaseTwo := by
  refine ((hu.integrable (by norm_num)).norm.const_mul C).mono'
    (ha.aestronglyMeasurable.mul hu.aestronglyMeasurable) (ae_of_all _ fun θ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb θ) (norm_nonneg _)

private theorem momentFinite_sq_bound {u a : Angle → ℂ}
    (hu : MemLp u 2 phaseTwo) (ha : Measurable a) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ θ, ‖a θ‖ ≤ C) :
    ‖∫ θ, a θ * u θ ∂phaseTwo‖ ^ 2 ≤
      C ^ 2 * phaseTwo.real univ * (∫ θ, ‖u θ‖ ^ 2 ∂phaseTwo) := by
  have hi := momentFinite_integrable hu ha hb
  have hmajor := (hu.integrable (by norm_num)).norm.const_mul C
  have hnorm : ‖∫ θ, a θ * u θ ∂phaseTwo‖ ≤ C * ∫ θ, ‖u θ‖ ∂phaseTwo := by
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono hi.norm hmajor fun θ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb θ) (norm_nonneg _)
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hone : MemLp (fun _ : Angle => (1 : ℝ)) 2 phaseTwo := memLp_const _
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (μ := phaseTwo) (f := fun _ : Angle => (1 : ℝ)) (g := fun θ => ‖u θ‖)
    (ae_of_all _ fun _ => zero_le_one) (ae_of_all _ fun _ => norm_nonneg _)
    (htwo.symm ▸ hone) (htwo.symm ▸ hu.norm)
  have hCS : (∫ θ, ‖u θ‖ ∂phaseTwo) ≤
      Real.sqrt (phaseTwo.real univ) * Real.sqrt (∫ θ, ‖u θ‖ ^ 2 ∂phaseTwo) := by
    simpa only [one_mul, Real.sqrt_eq_rpow, Real.rpow_two, one_pow, integral_const,
      smul_eq_mul, mul_one] using hHolder
  have hSquared := pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans
    (mul_le_mul_of_nonneg_left hCS hC)) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), ← mul_assoc] at hSquared
  exact hSquared

theorem softMoment_finite
    {f : ℕ → RadialProductL2 ((volume : Measure Space3).prod phaseTwo)}
    {M : ℝ} (hf : ∀ n, ‖f n‖ ≤ M)
    (hm : ∀ g : Angle → ℂ, Measurable g → (∃ C : ℝ, ∀ θ, ‖g θ‖ ≤ C) →
      Tendsto (fun n =>
        ∫ z, ‖∫ θ, g θ * f n ((z.1, θ), z.2) ∂phaseTwo‖ ^ 2 ∂((volume : Measure Space3).prod (volume : Measure ℝ))) atTop (𝓝 0))
    {W : (Space3 × Angle) × ℝ → Angle → ℂ} (hW : Measurable (Function.uncurry W))
    (hnet : ∀ ε > (0 : ℝ), ∃ G : Finset (Angle → ℂ),
      (∀ g ∈ G, Measurable g ∧ ∃ C : ℝ, ∀ θ, ‖g θ‖ ≤ C) ∧
      ∀ z, ∃ g ∈ G, ∀ θ, ‖W z θ - g θ‖ ≤ ε) :
    ∃ r : ℕ → RadialProductL2 ((volume : Measure Space3).prod phaseTwo),
      (∀ n, ∀ᵐ z ∂(((volume : Measure Space3).prod phaseTwo).prod (volume : Measure ℝ)),
        r n z = ∫ θ, W z θ * f n ((z.1.1, θ), z.2) ∂phaseTwo) ∧
      Tendsto r atTop (𝓝 0) := by
  let m := phaseTwo.real univ
  have hm₀ : 0 ≤ m := by positivity
  let U (n : ℕ) (p : (Space3 × ℝ) × Angle) := f n (momentFinite_swap.symm p)
  let E (n : ℕ) (p : Space3 × ℝ) := ∫ θ, ‖U n (p, θ)‖ ^ 2 ∂phaseTwo
  let Φ (n : ℕ) (g : Angle → ℂ) (p : Space3 × ℝ) :=
    ∫ θ, g θ * U n (p, θ) ∂phaseTwo
  let R (n : ℕ) (z : (Space3 × Angle) × ℝ) :=
    ∫ θ, W z θ * U n ((momentFinite_swap z).1, θ) ∂phaseTwo
  have hU (n : ℕ) : MemLp (U n) 2 (momentFinite_base.prod phaseTwo) :=
    (Lp.memLp (f n)).comp_measurePreserving (momentFinite_preserving.symm momentFinite_swap)
  have hUsq (n : ℕ) :
      Integrable (fun p => ‖U n p‖ ^ 2) (momentFinite_base.prod phaseTwo) :=
    (hU n).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hE (n : ℕ) : Integrable (E n) momentFinite_base := (hUsq n).integral_prod_left
  have hEnorm (n : ℕ) : (∫ p, E n p ∂momentFinite_base) = ‖f n‖ ^ 2 := by
    dsimp only [E]
    rw [← integral_prod _ (hUsq n)]
    change (∫ p, (fun z => ‖f n z‖ ^ 2) (momentFinite_swap.symm p)
      ∂momentFinite_base.prod phaseTwo) = _
    exact ((momentFinite_preserving.symm momentFinite_swap).integral_comp'
      (fun z => ‖f n z‖ ^ 2)).trans (momentFinite_norm_sq (f n)).symm
  have hRow (n : ℕ) :
      ∀ᵐ p ∂momentFinite_base, MemLp (fun θ => U n (p, θ)) 2 phaseTwo := by
    filter_upwards [(hU n).aestronglyMeasurable.prodMk_left, (hUsq n).prod_right_ae]
      with p hmeas hint
    exact (memLp_two_iff_integrable_sq_norm hmeas).mpr hint
  have hMeasΦ (n : ℕ) {g : Angle → ℂ} (hg : Measurable g) :
      StronglyMeasurable (Φ n g) := by
    apply StronglyMeasurable.integral_prod_right
    exact ((hg.comp measurable_snd).mul
      ((Lp.stronglyMeasurable (f n)).measurable.comp momentFinite_swap.symm.measurable)).stronglyMeasurable
  have hΦ (n : ℕ) {g : Angle → ℂ} (hg : Measurable g)
      (hgB : ∃ C : ℝ, ∀ θ, ‖g θ‖ ≤ C) :
      Integrable (fun p => ‖Φ n g p‖ ^ 2) momentFinite_base := by
    obtain ⟨C, hC⟩ := hgB
    refine ((hE n).const_mul (max C 0 ^ 2 * m)).mono'
      ((hMeasΦ n hg).norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [hRow n] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact momentFinite_sq_bound hp hg (le_max_right _ _) (fun θ => (hC θ).trans (le_max_left _ _))
  have hMeasR (n : ℕ) : StronglyMeasurable (R n) := by
    apply StronglyMeasurable.integral_prod_right
    exact (hW.mul ((Lp.stronglyMeasurable (f n)).measurable.comp
      (show Measurable (fun p : ((Space3 × Angle) × ℝ) × Angle =>
        ((p.1.1.1, p.2), p.1.2)) by fun_prop))).stronglyMeasurable
  let D (G : Finset (Angle → ℂ)) (ε : ℝ) (n : ℕ) (p : Space3 × ℝ) :=
    2 * (∑ g ∈ G, ‖Φ n g p‖ ^ 2) + 2 * ε ^ 2 * m * E n p
  have hDom {ε : ℝ} (hε : 0 < ε) {G : Finset (Angle → ℂ)}
      (hG : ∀ g ∈ G, Measurable g ∧ ∃ C : ℝ, ∀ θ, ‖g θ‖ ≤ C)
      (hCover : ∀ z, ∃ g ∈ G, ∀ θ, ‖W z θ - g θ‖ ≤ ε) (n : ℕ) :
      Integrable (D G ε n) momentFinite_base ∧
        ∀ᵐ z ∂momentFinite_ν, ‖R n z‖ ^ 2 ≤ D G ε n (momentFinite_swap z).1 := by
    refine ⟨((integrable_finsetSum G fun g hg => hΦ n (hG g hg).1 (hG g hg).2).const_mul 2).add
      ((hE n).const_mul (2 * ε ^ 2 * m)), ?_⟩
    have hRow' := (momentFinite_preserving.quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst.ae (hRow n)))
    filter_upwards [hRow'] with z hz
    obtain ⟨g, hg, hClose⟩ := hCover z
    obtain ⟨hgm, C, hC⟩ := hG g hg
    have hWz : Measurable (W z) := hW.comp (measurable_const.prodMk measurable_id)
    have hWb θ : ‖W z θ‖ ≤ ε + C := by
      calc
        ‖W z θ‖ = ‖(W z θ - g θ) + g θ‖ := by rw [sub_add_cancel]
        _ ≤ ‖W z θ - g θ‖ + ‖g θ‖ := norm_add_le _ _
        _ ≤ ε + C := add_le_add (hClose θ) (hC θ)
    have hiW := momentFinite_integrable hz hWz hWb
    have hig := momentFinite_integrable hz hgm hC
    have hdif : ‖R n z - Φ n g (momentFinite_swap z).1‖ ^ 2 ≤
        ε ^ 2 * m * E n (momentFinite_swap z).1 := by
      dsimp only [R, Φ]
      rw [← integral_sub hiW hig]
      simp_rw [← sub_mul]
      exact momentFinite_sq_bound hz (hWz.sub hgm) hε.le hClose
    have htri : ‖R n z‖ ≤ ‖R n z - Φ n g (momentFinite_swap z).1‖ +
        ‖Φ n g (momentFinite_swap z).1‖ := by
      simpa only [sub_add_cancel] using
        norm_add_le (R n z - Φ n g (momentFinite_swap z).1) (Φ n g (momentFinite_swap z).1)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsum : ‖Φ n g (momentFinite_swap z).1‖ ^ 2 ≤
        ∑ k ∈ G, ‖Φ n k (momentFinite_swap z).1‖ ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg ‖Φ n k (momentFinite_swap z).1‖) hg
    dsimp only [D]
    nlinarith only [hsq, hsum, hdif, sq_nonneg
      (‖R n z - Φ n g (momentFinite_swap z).1‖ - ‖Φ n g (momentFinite_swap z).1‖)]
  have hR (n : ℕ) : MemLp (R n) 2 momentFinite_ν := by
    obtain ⟨G, hG, hCover⟩ := hnet 1 one_pos
    obtain ⟨hi, hb⟩ := hDom one_pos hG hCover n
    apply (memLp_two_iff_integrable_sq_norm (hMeasR n).aestronglyMeasurable).mpr
    refine ((momentFinite_int_lift hi).1).mono' ((hMeasR n).norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [hb] with z hz
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hz
  let r (n : ℕ) := (hR n).toLp (R n)
  have hr (n : ℕ) : ⇑(r n) =ᵐ[momentFinite_ν] R n := (hR n).coeFn_toLp
  refine ⟨r, fun n => hr n, ?_⟩
  have hIntegrated {ε : ℝ} (hε : 0 < ε) {G : Finset (Angle → ℂ)}
      (hG : ∀ g ∈ G, Measurable g ∧ ∃ C : ℝ, ∀ θ, ‖g θ‖ ≤ C)
      (hCover : ∀ z, ∃ g ∈ G, ∀ θ, ‖W z θ - g θ‖ ≤ ε) (n : ℕ) :
      ‖r n‖ ^ 2 ≤ 2 * m * (∑ g ∈ G, ∫ p, ‖Φ n g p‖ ^ 2 ∂momentFinite_base) +
        2 * ε ^ 2 * m * (m * M ^ 2) := by
    obtain ⟨hi, hb⟩ := hDom hε hG hCover n
    have hsum : Integrable (fun p => ∑ g ∈ G, ‖Φ n g p‖ ^ 2) momentFinite_base :=
      integrable_finsetSum G fun g hg => hΦ n (hG g hg).1 (hG g hg).2
    have hnr : ‖r n‖ ^ 2 = ∫ z, ‖R n z‖ ^ 2 ∂momentFinite_ν := by
      rw [momentFinite_norm_sq]
      exact integral_congr_ae ((hr n).mono fun _ hz => congrArg (fun x : ℂ => ‖x‖ ^ 2) hz)
    rw [hnr]
    calc
      _ ≤ ∫ z, D G ε n (momentFinite_swap z).1 ∂momentFinite_ν :=
        integral_mono_ae ((hR n).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
          (momentFinite_int_lift hi).1 hb
      _ = 2 * m * (∑ g ∈ G, ∫ p, ‖Φ n g p‖ ^ 2 ∂momentFinite_base) +
          2 * ε ^ 2 * m * (m * ‖f n‖ ^ 2) := by
        rw [(momentFinite_int_lift hi).2]
        dsimp only [D]
        rw [integral_add (hsum.const_mul 2) ((hE n).const_mul (2 * ε ^ 2 * m)),
          integral_const_mul, integral_const_mul,
          integral_finsetSum G (fun g hg => hΦ n (hG g hg).1 (hG g hg).2), hEnorm]
        ring
      _ ≤ _ := by
        gcongr
        exact hf n
  apply Metric.tendsto_nhds.mpr
  intro η hη
  have hsmall : ∃ ε > (0 : ℝ), 2 * ε ^ 2 * m * (m * M ^ 2) < η ^ 2 / 2 := by
    have hc : Continuous (fun x : ℝ => 2 * x ^ 2 * m * (m * M ^ 2)) := by fun_prop
    have hlim : Tendsto (fun x : ℝ => 2 * x ^ 2 * m * (m * M ^ 2)) (𝓝 0) (𝓝 0) := by
      have ht : Tendsto (fun x : ℝ => 2 * x ^ 2 * m * (m * M ^ 2)) (𝓝 0)
          (𝓝 (2 * (0 : ℝ) ^ 2 * m * (m * M ^ 2))) := hc.continuousAt
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul] using ht
    obtain ⟨d, hd, hsub⟩ :=
      Metric.mem_nhds_iff.mp (hlim.eventually_lt_const (show 0 < η ^ 2 / 2 by positivity))
    refine ⟨d / 2, half_pos hd, hsub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hd)]
    exact half_lt_self hd
  obtain ⟨ε, hε, hsmall⟩ := hsmall
  obtain ⟨G, hG, hCover⟩ := hnet ε hε
  have hlim : Tendsto (fun n => 2 * m * (∑ g ∈ G, ∫ p, ‖Φ n g p‖ ^ 2 ∂momentFinite_base))
      atTop (𝓝 0) := by
    have hs := tendsto_finsetSum G (fun g hg =>
      (show Tendsto (fun n => ∫ p, ‖Φ n g p‖ ^ 2 ∂momentFinite_base) atTop (𝓝 0) from
        hm g (hG g hg).1 (hG g hg).2))
    simpa only [Finset.sum_const_zero, mul_zero] using hs.const_mul (2 * m)
  filter_upwards [hlim.eventually_lt_const (show 0 < η ^ 2 / 2 by positivity)] with n hn
  rw [dist_zero_right]
  by_contra! hbad
  have hsq := pow_le_pow_left₀ hη.le hbad 2
  linarith only [hsq, hIntegrated hε hG hCover n, hn, hsmall]

end QG.Scalar.Scattering
