import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSplitPairPhase
import Mathlib.MeasureTheory.Group.Prod

/-! Decay of a Cartesian norm phase uniformly in the spatial character. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel
open private fibrePhase_measurable fibrePhase_norm from
  QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreDispersion

local notation "vol3" => (volume : Measure Space3)
local notation "volPair" => (Measure.prod vol3 vol3)

/-- The input coordinates are the difference and the shifted first momentum. -/
private def fieldLocalChart (a : Space3) : Space3 × Space3 ≃ᵐ Space3 × Space3 where
  toFun p := (p.2 - a, p.2 - a - p.1)
  invFun q := (q.1 - q.2, q.1 + a)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
  measurable_toFun := by
    change Measurable (fun p : Space3 × Space3 => (p.2 - a, p.2 - a - p.1))
    fun_prop
  measurable_invFun := by
    change Measurable (fun q : Space3 × Space3 => (q.1 - q.2, q.1 + a))
    fun_prop

private theorem fieldLocalChart_preserving (a : Space3) :
    MeasurePreserving (fieldLocalChart a) volPair volPair := by
  have h : MeasurePreserving (fun z : Space3 × Space3 => (z.1 - a, z.1 - a - z.2))
      volPair volPair :=
    (measurePreserving_sub_right vol3 a).skew_product (g := fun x P => x - a - P)
      (by fun_prop) (.of_forall fun x => (Measure.measurePreserving_sub_left vol3 (x - a)).map_eq)
  exact h.comp Measure.measurePreserving_swap

private theorem fieldLocal_cis_sub (x y : ℝ) :
    cis x * conj (cis y) = cis (x - y) := by
  rw [cis, cis, cis, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_sub]
  ring

private theorem fieldLocal_cis_add (x y : ℝ) :
    cis (x + y) = cis x * cis y := by
  rw [cis, cis, cis, ← Complex.exp_add]
  simp only [Complex.ofReal_add, mul_add]

private theorem fieldLocal_conj_integrable {u : Space3 → ℂ} (hu : Integrable u) :
    Integrable (fun x => conj (u x)) :=
  hu.mono (Complex.continuous_conj.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (.of_forall fun x => (Complex.norm_conj (u x)).le)

private theorem fieldLocalDecay_measurable {f : Space3 → ℂ}
    (hm : Measurable f) (hf : Integrable f) (a : Space3) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in cocompact ℝ, ∀ b : Space3,
      ‖∫ q, cis (-t * ‖q + a‖ + ⟪q,b⟫_ℝ) * f q‖ ≤ ε := by
  let e := fieldLocalChart a
  have he := fieldLocalChart_preserving a
  let A (p : Space3 × Space3) := f (e p).1 * conj (f (e p).2)
  have hmA : Measurable A :=
    (hm.comp e.measurable.fst).mul (Complex.continuous_conj.measurable.comp
      (hm.comp e.measurable.snd))
  have hA : Integrable A volPair := he.integrable_comp_of_integrable
    (hf.mul_prod (fieldLocal_conj_integrable hf))
  let G (t : ℝ) (p : Space3 × Space3) :=
    cis (-(t * (‖p.2‖ - ‖p.1 - p.2‖))) * A p
  have hmG (t : ℝ) : Measurable (G t) := (fibrePhase_measurable (by fun_prop)).mul hmA
  let J (t : ℝ) (P : Space3) := ∫ x, G t (P,x)
  have hmJ (t : ℝ) : Measurable (J t) :=
    (hmG t).stronglyMeasurable.integral_prod_right'.measurable
  have hDom (t : ℝ) (P : Space3) : ‖J t P‖ ≤ ∫ x, ‖A (P,x)‖ := by
    simpa only [J, G, norm_mul, fibrePhase_norm, one_mul] using
      (norm_integral_le_integral_norm (fun x => G t (P,x)))
  have hLim : Tendsto (fun t => ∫ P, ‖J t P‖) (cocompact ℝ) (𝓝 0) := by
    let : (cocompact ℝ).IsCountablyGenerated := by
      rw [cocompact_eq_atBot_atTop]
      infer_instance
    have hne : ∀ᵐ P : Space3 ∂vol3, P ≠ 0 := by
      rw [ae_iff]
      simp
    rw [← integral_zero Space3 ℝ (μ := vol3)]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun P => ∫ x, ‖A (P,x)‖) (.of_forall fun t => (hmJ t).norm.aestronglyMeasurable)
      (.of_forall fun t => .of_forall fun P => by rw [norm_norm]; exact hDom t P)
      hA.integral_norm_prod_left ?_
    filter_upwards [hA.prod_right_ae, hne] with P hP hP₀
    have hmP : Measurable (fun x => A (P,x)) :=
      hmA.comp (measurable_const.prodMk measurable_id)
    simpa only [J, G, norm_zero] using
      (tendsto_cartesianPair_difference_oscillation hP₀ hmP hP).norm
  have hSmall : ∀ᶠ t in cocompact ℝ, (∫ P, ‖J t P‖) < ε^2 :=
    hLim.eventually (gt_mem_nhds (sq_pos_of_pos hε))
  filter_upwards [hSmall] with t ht b
  let φ (q : Space3) := -t * ‖q + a‖ + ⟪q,b⟫_ℝ
  let U (q : Space3) := cis (φ q) * f q
  have hU : Integrable U := hf.mono
    ((fibrePhase_measurable (by unfold φ; fun_prop)).mul hm).aestronglyMeasurable
    (.of_forall fun _ => by simp only [U, norm_mul, fibrePhase_norm, one_mul, le_refl])
  let B (q : Space3 × Space3) := U q.1 * conj (U q.2)
  have hB : Integrable (B ∘ e) volPair := he.integrable_comp_of_integrable
    (hU.mul_prod (fieldLocal_conj_integrable hU))
  have hFactor (P x : Space3) : B (e (P,x)) = cis ⟪P,b⟫_ℝ * G t (P,x) := by
    have hφ : φ (e (P,x)).1 - φ (e (P,x)).2 =
        ⟪P,b⟫_ℝ + -(t * (‖x‖ - ‖P - x‖)) := by
      change (-t * ‖x - a + a‖ + ⟪x - a,b⟫_ℝ) -
        (-t * ‖x - a - P + a‖ + ⟪x - a - P,b⟫_ℝ) = _
      rw [sub_add_cancel, show x - a - P + a = -(P - x) by abel, norm_neg]
      simp only [inner_sub_left]
      ring
    calc
      _ = (cis (φ (e (P,x)).1) * conj (cis (φ (e (P,x)).2))) * A (P,x) := by
        simp only [B, U, A, map_mul]
        ring
      _ = _ := by
        rw [fieldLocal_cis_sub, hφ, fieldLocal_cis_add]
        exact mul_assoc _ _ _
  have hSquare : ((‖∫ q, U q‖^2 : ℝ) : ℂ) = ∫ P, cis ⟪P,b⟫_ℝ * J t P := calc
    _ = ∫ q, B q ∂volPair := by
      dsimp only [B]
      rw [integral_prod_mul U (fun q => conj (U q)), integral_conj, Complex.mul_conj']
      norm_cast
    _ = ∫ p, B (e p) ∂volPair := (he.integral_comp' B).symm
    _ = ∫ P, ∫ x, B (e (P,x)) := integral_prod (B ∘ e) hB
    _ = _ := by simp only [hFactor, J, integral_const_mul]
  apply (sq_le_sq₀ (norm_nonneg _) hε.le).1
  change ‖∫ q, U q‖^2 ≤ ε^2
  calc
    _ = ‖((‖∫ q, U q‖^2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    _ = ‖∫ P, cis ⟪P,b⟫_ℝ * J t P‖ := by rw [hSquare]
    _ ≤ ∫ P, ‖J t P‖ := by
      simpa only [norm_mul, fibrePhase_norm, one_mul] using
        (norm_integral_le_integral_norm (fun P => cis ⟪P,b⟫_ℝ * J t P))
    _ ≤ ε^2 := ht.le

/-- At both time ends, the norm phase decays against any integrable coefficient
uniformly over all spatial characters. -/
theorem fieldLocalDecay_uniform {f : Space3 → ℂ} (hf : Integrable f) (a : Space3) :
    ∀ ε > (0 : ℝ), ∀ᶠ t in cocompact ℝ, ∀ b : Space3,
      ‖∫ q, cis (-t * ‖q + a‖ + ⟪q,b⟫_ℝ) * f q‖ ≤ ε := by
  let F := hf.aestronglyMeasurable.mk f
  have hF : f =ᵐ[vol3] F := hf.aestronglyMeasurable.ae_eq_mk
  intro ε hε
  filter_upwards [fieldLocalDecay_measurable hf.aestronglyMeasurable.measurable_mk
    (hf.congr hF) a hε] with t ht b
  have hEq : (∫ q, cis (-t * ‖q + a‖ + ⟪q,b⟫_ℝ) * f q) =
      ∫ q, cis (-t * ‖q + a‖ + ⟪q,b⟫_ℝ) * F q :=
    integral_congr_ae (hF.mono fun q hq => congrArg (cis (-t * ‖q + a‖ + ⟪q,b⟫_ℝ) * ·) hq)
  rw [hEq]
  exact ht b

/-- The spatial character may vary with time arbitrarily. -/
theorem fieldLocalDecay {f : Space3 → ℂ} (hf : Integrable f) (a : Space3) (b : ℝ → Space3) :
    Tendsto (fun t : ℝ => ∫ q, cis (-t * ‖q + a‖ + ⟪q,b t⟫_ℝ) * f q)
      (cocompact ℝ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [fieldLocalDecay_uniform hf a (ε / 2) (half_pos hε)] with t ht
  rw [dist_zero_right]
  exact (ht (b t)).trans_lt (half_lt_self hε)

end QG.Scalar.Scattering
