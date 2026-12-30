import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornCosineLaw
import QG.Scalar.Scattering.PhaseSpace.PairBoostScreen
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Angular Fourier decay on the rest sphere and on an exact boosted two-body fibre. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate FourierTransform InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel

open private poleCosine poleCosine_measurable cosineDensity poleCosine_push
  from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornCosineLaw

private local instance : IsFiniteMeasure phaseTwo := ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩
private local instance : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

private theorem clusterSphere_cis_add (s t : ℝ) : cis (s + t) = cis s * cis t := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem clusterSphere_cis_norm (s : ℝ) : ‖cis s‖ = 1 := by
  rw [cis, mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem clusterSphere_cis_continuous : Continuous cis := by
  unfold cis
  fun_prop

private def clusterSphere_integral (f : Angle → ℂ) (w : Space3) : ℂ :=
  ∫ a : Angle, f a * cis ⟪w, a.val⟫_ℝ ∂phaseTwo

private theorem clusterSphere_integrable {f : Angle → ℂ} (hf : Integrable f phaseTwo)
    (w : Space3) : Integrable (fun a : Angle => f a * cis ⟪w, a.val⟫_ℝ) phaseTwo := by
  have h : Continuous (fun a : Angle => cis ⟪w, a.val⟫_ℝ) :=
    clusterSphere_cis_continuous.comp (by fun_prop)
  exact hf.mono (hf.aestronglyMeasurable.mul h.aestronglyMeasurable)
    (.of_forall fun a => by rw [norm_mul, clusterSphere_cis_norm, mul_one])

private theorem clusterSphere_constant_eq (w : Space3) (hw : w ≠ 0) :
    (∫ a : Angle, cis ⟪w, a.val⟫_ℝ ∂phaseTwo) =
      (ENNReal.ofReal (1 / (16 * Real.pi))).toReal •
        ∫ t in Ioo (-1 : ℝ) 1, cis (‖w‖ * t) := by
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  let u : Angle := ⟨‖w‖⁻¹ • w, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)), inv_mul_cancel₀ hn]⟩
  have hu : ‖w‖ • u.val = w := by
    change ‖w‖ • (‖w‖⁻¹ • w) = w
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hc : Continuous (fun t : ℝ => cis (‖w‖ * t)) :=
    clusterSphere_cis_continuous.comp (continuous_const.mul continuous_id)
  have h := integral_map (μ := phaseTwo) (poleCosine_measurable u).aemeasurable
    (f := fun t : ℝ => cis (‖w‖ * t)) hc.aestronglyMeasurable
  rw [poleCosine_push, cosineDensity, integral_smul_measure] at h
  refine (integral_congr_ae (.of_forall fun a => ?_)).trans h.symm
  change cis ⟪w, a.val⟫_ℝ = cis (‖w‖ * ⟪u.val, a.val⟫_ℝ)
  exact congrArg cis ((congrArg (fun z : Space3 => ⟪z, a.val⟫_ℝ) hu.symm).trans
    (real_inner_smul_left _ _ _))

private theorem clusterSphere_constant (v : ℕ → Space3)
    (hv : Tendsto (fun m => ‖v m‖) atTop atTop) :
    Tendsto (fun m => ∫ a : Angle, cis ⟪v m, a.val⟫_ℝ ∂phaseTwo) atTop (𝓝 0) := by
  let b : ℝ := (2 * Real.pi)⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  let F (m : ℕ) : ℝ := -(b * ‖v m‖)
  have hF : Tendsto F atTop (cocompact ℝ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simpa only [F, norm_neg, Real.norm_of_nonneg (mul_nonneg hb.le (norm_nonneg _))]
      using Tendsto.const_mul_atTop hb hv
  let χ := (Ioo (-1 : ℝ) 1).indicator (fun _ => (1 : ℂ))
  have hRL := (Real.tendsto_integral_exp_smul_cocompact χ).comp hF
  have hr : ∀ (m : ℕ),
      (∫ t : ℝ, 𝐞 (-(t * F m)) • χ t) = ∫ t in Ioo (-1 : ℝ) 1, cis (‖v m‖ * t) := by
    intro m
    rw [← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    refine .of_forall fun t => ?_
    by_cases ht : t ∈ Ioo (-1 : ℝ) 1
    · simp only [χ, indicator_of_mem ht, Circle.smul_def, Real.fourierChar_apply, cis]
      have hs : 2 * Real.pi * -(t * F m) = ‖v m‖ * t := by
        dsimp [F, b]
        field_simp [Real.pi_ne_zero]
      rw [hs, mul_comm Complex.I, smul_eq_mul, mul_one]
    · simp [χ, ht]
  have hRestrict : Tendsto (fun m => ∫ t in Ioo (-1 : ℝ) 1, cis (‖v m‖ * t))
      atTop (𝓝 0) :=
    hRL.congr hr
  refine (by simpa only [smul_zero] using
    hRestrict.const_smul (ENNReal.ofReal (1 / (16 * Real.pi))).toReal :
      Tendsto (fun m => (ENNReal.ofReal (1 / (16 * Real.pi))).toReal •
        ∫ t in Ioo (-1 : ℝ) 1, cis (‖v m‖ * t)) atTop (𝓝 0)).congr' ?_
  filter_upwards [tendsto_atTop.1 hv (1 : ℝ)] with m hm
  exact (clusterSphere_constant_eq (v m) (norm_pos_iff.mp (zero_lt_one.trans_le hm))).symm

private def clusterSphere_character (w : Space3) : C(Angle, ℂ) :=
  ⟨fun a => cis ⟪w, a.val⟫_ℝ, clusterSphere_cis_continuous.comp (by fun_prop)⟩

private theorem clusterSphere_character_add (v w : Space3) :
    clusterSphere_character (v+w) = clusterSphere_character v * clusterSphere_character w := by
  ext a
  exact (congrArg cis (inner_add_left v w a.val)).trans (clusterSphere_cis_add _ _)

private theorem clusterSphere_character_neg (w : Space3) :
    clusterSphere_character (-w) = star (clusterSphere_character w) := by
  ext a
  change cis ⟪-w, a.val⟫_ℝ = conj (cis ⟪w, a.val⟫_ℝ)
  simp only [inner_neg_left, cis, Complex.ofReal_neg, mul_neg, ← Complex.exp_conj,
    map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

private def clusterSphere_characters : Submonoid C(Angle, ℂ) where
  carrier := range clusterSphere_character
  one_mem' := ⟨0, by ext a; simp [clusterSphere_character, cis]⟩
  mul_mem' := by
    rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
    exact ⟨v+w, clusterSphere_character_add v w⟩

private def clusterSphere_algebra : StarSubalgebra ℂ C(Angle, ℂ) :=
  StarAlgebra.adjoin ℂ (range clusterSphere_character)

private theorem clusterSphere_span (g : C(Angle, ℂ)) (hg : g ∈ clusterSphere_algebra) :
    g ∈ Submodule.span ℂ (range clusterSphere_character) := by
  change g ∈ clusterSphere_algebra.toSubalgebra.toSubmodule at hg
  unfold clusterSphere_algebra at hg
  rw [StarAlgebra.adjoin_eq_span] at hg
  apply Submodule.span_mono _ hg
  change ↑(Submonoid.closure (range clusterSphere_character ∪ star (range clusterSphere_character))) ⊆
    (clusterSphere_characters : Set C(Angle, ℂ))
  apply Submonoid.closure_le.mpr
  rintro g (hg | hg)
  · exact hg
  · change star g ∈ range clusterSphere_character at hg
    obtain ⟨v, hv⟩ := hg
    exact ⟨-v, by rw [clusterSphere_character_neg, hv, star_star]⟩

private theorem clusterSphere_algebra_dense : Dense (clusterSphere_algebra : Set C(Angle, ℂ)) := by
  have hsep : clusterSphere_algebra.SeparatesPoints := by
    intro a d had
    have hne : a.val - d.val ≠ 0 := sub_ne_zero.mpr fun he => had (Subtype.ext he)
    let k := (Real.pi / ‖a.val - d.val‖^2) • (a.val - d.val)
    have hk : ⟪k, a.val⟫_ℝ = ⟪k, d.val⟫_ℝ + Real.pi := by
      have h : ⟪k, a.val - d.val⟫_ℝ = Real.pi := by
        dsimp only [k]
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
          div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hne))]
      rw [inner_sub_right] at h
      linarith only [h]
    refine ⟨clusterSphere_character k, ⟨clusterSphere_character k,
      StarAlgebra.subset_adjoin _ _ ⟨k, rfl⟩, rfl⟩, ?_⟩
    change cis ⟪k, a.val⟫_ℝ ≠ cis ⟪k, d.val⟫_ℝ
    rw [hk, clusterSphere_cis_add, show cis Real.pi = -1 by
      rw [cis, mul_comm, Complex.exp_pi_mul_I], mul_neg_one]
    exact fun he => Complex.exp_ne_zero _ (CharZero.neg_eq_self_iff.mp he)
  have h := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    clusterSphere_algebra hsep
  exact dense_iff_closure_eq.mpr
    (congrArg (fun A : StarSubalgebra ℂ C(Angle, ℂ) => (A : Set C(Angle, ℂ))) h)

private theorem clusterSphere_continuous_integrable (g : C(Angle, ℂ)) :
    Integrable g phaseTwo :=
  g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem clusterSphere_span_tendsto (v : ℕ → Space3)
    (hv : Tendsto (fun m => ‖v m‖) atTop atTop) {g : C(Angle, ℂ)}
    (hg : g ∈ Submodule.span ℂ (range clusterSphere_character)) :
    Tendsto (fun m => clusterSphere_integral g (v m)) atTop (𝓝 0) := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
      obtain ⟨w, rfl⟩ := hg
      have hs : Tendsto (fun m => ‖w + v m‖) atTop atTop := by
        refine tendsto_atTop.2 fun r => ?_
        filter_upwards [tendsto_atTop.1 hv (r + ‖w‖)] with m hm
        have htri := norm_sub_le (w + v m) w
        rw [add_sub_cancel_left] at htri
        linarith only [hm, htri]
      refine (clusterSphere_constant (fun m => w + v m) hs).congr fun m => ?_
      apply integral_congr_ae
      exact .of_forall fun a => DFunLike.congr_fun (clusterSphere_character_add w (v m)) a
  | zero => simp [clusterSphere_integral]
  | add g h _ _ hg hh =>
      have ha (w : Space3) : clusterSphere_integral (g+h) w =
          clusterSphere_integral g w + clusterSphere_integral h w := by
        change (∫ a : Angle, (g a + h a) * cis ⟪w, a.val⟫_ℝ ∂phaseTwo) = _
        simp only [add_mul]
        exact integral_add (clusterSphere_integrable (clusterSphere_continuous_integrable g) w)
          (clusterSphere_integrable (clusterSphere_continuous_integrable h) w)
      have h := hg.add hh
      rw [add_zero] at h
      exact h.congr fun m => (ha (v m)).symm
  | smul b g _ hg =>
      have ha (w : Space3) : clusterSphere_integral (b • g) w = b * clusterSphere_integral g w := by
        change (∫ a : Angle, (b * g a) * cis ⟪w, a.val⟫_ℝ ∂phaseTwo) = _
        simp only [mul_assoc, integral_const_mul, clusterSphere_integral]
      have h := hg.const_mul b
      rw [mul_zero] at h
      exact h.congr fun m => (ha (v m)).symm

private theorem clusterSphere_error {f g : Angle → ℂ} (hf : Integrable f phaseTwo)
    (hg : Integrable g phaseTwo) (w : Space3) :
    ‖clusterSphere_integral f w - clusterSphere_integral g w‖ ≤
      ∫ a, ‖f a - g a‖ ∂phaseTwo := by
  unfold clusterSphere_integral
  rw [← integral_sub (clusterSphere_integrable hf w) (clusterSphere_integrable hg w)]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  exact .of_forall fun a => by
    dsimp only
    rw [← sub_mul, norm_mul, clusterSphere_cis_norm, mul_one]

/-- Angular Fourier decay for every integrable density against the normalized two-body phase measure. -/
theorem clusterSphere_tendsto (f : Angle → ℂ) (hf : Integrable f phaseTwo)
    (v : ℕ → Space3) (hv : Tendsto (fun m => ‖v m‖) atTop atTop) :
    Tendsto (fun m => ∫ a : Angle, f a * cis ⟪v m, a.val⟫_ℝ ∂phaseTwo) atTop (𝓝 0) := by
  change Tendsto (fun m => clusterSphere_integral f (v m)) atTop (𝓝 0)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨g, _, hfg, hgc, hgi⟩ := hf.exists_hasCompactSupport_integral_sub_le
    (show 0 < ε/3 by positivity)
  let G : C(Angle, ℂ) := ⟨g, hgc⟩
  let M := phaseTwo.real univ
  let δ := (ε/3) / (M+1)
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨q, hq, hqG⟩ := Metric.mem_closure_iff.mp (clusterSphere_algebra_dense G) δ hδ
  have hqi := clusterSphere_continuous_integrable q
  have hgq : (∫ a, ‖g a - q a‖ ∂phaseTwo) ≤ ε/3 := by
    have hdist (a : Angle) : ‖g a - q a‖ ≤ δ := by
      rw [← dist_eq_norm]
      exact (ContinuousMap.dist_apply_le_dist a).trans hqG.le
    calc
      _ ≤ δ * M := by
        have h := integral_mono (hgi.sub hqi).norm (integrable_const δ) hdist
        simpa only [Pi.sub_apply, integral_const, smul_eq_mul, mul_comm M δ, M] using h
      _ ≤ δ * (M+1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = ε/3 := div_mul_cancel₀ _ (by positivity)
  have hqLim := clusterSphere_span_tendsto v hv (clusterSphere_span q hq)
  filter_upwards [Metric.tendsto_nhds.1 hqLim (ε/3) (by positivity)] with m hm
  rw [dist_zero_right] at hm ⊢
  have h₁ := (clusterSphere_error hf hgi (v m)).trans hfg
  have h₂ := (clusterSphere_error hgi hqi (v m)).trans hgq
  calc
    _ ≤ ‖clusterSphere_integral f (v m) - clusterSphere_integral g (v m)‖ +
        ‖clusterSphere_integral g (v m)‖ := norm_le_norm_sub_add _ _
    _ ≤ ‖clusterSphere_integral f (v m) - clusterSphere_integral g (v m)‖ +
        (‖clusterSphere_integral g (v m) - clusterSphere_integral q (v m)‖ +
        ‖clusterSphere_integral q (v m)‖) := add_le_add_right (norm_le_norm_sub_add _ _) _
    _ < ε := by linarith only [h₁, h₂, hm]

/-- At a fixed timelike total, spacelike separation gives decay on the boosted two-body fibre. -/
theorem clusterPair_tendsto (P : Four) (hP : P ∈ futureCone) (f : Angle → ℂ)
    (hf : Integrable f phaseTwo) (y : ℕ → Four)
    (hy : Tendsto (fun m => minkowski (y m) (y m)) atTop atTop) :
    Tendsto (fun m => ∫ a : Angle, f a *
      cis (minkowski (y m) (nullVec (boostedRestPair P a 0))) ∂phaseTwo) atTop (𝓝 0) := by
  let L := pairBoost P hP
  let z (m : ℕ) := L.L.symm (y m)
  let r := invariantMass P / 2
  have hr : 0 < r := half_pos (invariantMass_pos_of_future P hP)
  have hnorm (m : ℕ) : minkowski (y m) (y m) ≤ ‖(z m).2‖^2 := by
    have h := L.metric (z m) (z m)
    change minkowski (L.L (L.L.symm (y m))) (L.L (L.L.symm (y m))) =
      minkowski (z m) (z m) at h
    rw [L.L.apply_symm_apply] at h
    rw [h, minkowski, real_inner_self_eq_norm_sq]
    nlinarith only [sq_nonneg (z m).1]
  have hz : Tendsto (fun m => ‖(z m).2‖) atTop atTop := by
    refine tendsto_atTop.2 fun K => ?_
    filter_upwards [tendsto_atTop.1 hy ((max K 0)^2)] with m hm
    exact (le_max_left K 0).trans ((sq_le_sq₀ (le_max_right K 0) (norm_nonneg _)).mp
      (hm.trans (hnorm m)))
  let v (m : ℕ) : Space3 := r • (z m).2
  have hv : Tendsto (fun m => ‖v m‖) atTop atTop := by
    simpa only [v, norm_smul, Real.norm_of_nonneg hr.le] using Tendsto.const_mul_atTop hr hz
  have hphase (m : ℕ) (a : Angle) :
      minkowski (y m) (nullVec (boostedRestPair P a 0)) =
      ⟪v m, a.val⟫_ℝ + (-(z m).1 * r) := by
    have hk : nullVec (boostedRestPair P a 0) = L.L (nullVec (opposite (invariantMass P) a.val 0)) :=
      Prod.ext (boostTo_null_energy P hP _).symm rfl
    have h := L.metric (z m) (nullVec (opposite (invariantMass P) a.val 0))
    rw [← hk, show L.L (z m) = y m from L.L.apply_symm_apply _] at h
    rw [h]
    have ha : ‖a.val‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using a.property
    change -(z m).1 * ‖r • a.val‖ + ⟪(z m).2, r • a.val⟫_ℝ =
      ⟪r • (z m).2, a.val⟫_ℝ + (-(z m).1 * r)
    rw [norm_smul, Real.norm_of_nonneg hr.le, ha, mul_one, real_inner_smul_right, real_inner_smul_left,
      add_comm]
  have hIntegral (m : ℕ) :
      (∫ a : Angle, f a * cis (minkowski (y m) (nullVec (boostedRestPair P a 0))) ∂phaseTwo) =
        clusterSphere_integral f (v m) * cis (-(z m).1 * r) := by
    rw [clusterSphere_integral, ← integral_mul_const]
    exact integral_congr_ae (.of_forall fun a => by
      dsimp only
      rw [hphase, clusterSphere_cis_add, mul_assoc])
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.1 (clusterSphere_tendsto f hf v hv) ε hε] with m hm
  change dist (clusterSphere_integral f (v m)) 0 < ε at hm
  rw [dist_zero_right] at hm
  simpa only [dist_zero_right, hIntegral, norm_mul, clusterSphere_cis_norm, mul_one] using hm

end QG.Scalar.Scattering
