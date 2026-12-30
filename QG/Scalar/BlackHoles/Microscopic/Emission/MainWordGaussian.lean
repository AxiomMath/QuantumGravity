import QG.Scalar.BlackHoles.Microscopic.Emission.MainWordTemperature

/-! Relative Gaussian averaging of a positive main-list word. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical Topology ENNReal

namespace QG.Scalar.Microscopic.MainWordGaussian

open MainWordTemperature
open private exp_pair_sub_two_le from QG.Scalar.BlackHoles.Microscopic.Residence.MainMassDrift

/-- Quadratic bound for the relative change after reflecting around the nominal temperature. -/
def relativeQuadratic (S H radius : ℝ) : ℝ := Real.exp (S * radius) * (H + S ^ 2 / 2)

private theorem linear_remainder_le {f : ℝ → ℝ} {a b c u H : ℝ}
    (h₁ : ∀ v ∈ Icc a b, DifferentiableAt ℝ f v)
    (h₂ : ∀ v ∈ Icc a b, DifferentiableAt ℝ (deriv f) v)
    (hH : ∀ v ∈ Icc a b, |deriv (deriv f) v| ≤ H)
    (hc : c ∈ Icc a b) (hu : u ∈ Icc a b) :
    |f u - f c - deriv f c * (u - c)| ≤ H * (u - c) ^ 2 := by
  let g (v : ℝ) := f v - f c - deriv f c * (v - c)
  have hI : uIcc c u ⊆ Icc a b := uIcc_subset_Icc hc hu
  have hD (v : ℝ) (hv : v ∈ uIcc c u) : HasDerivAt g (deriv f v - deriv f c) v := by
    simpa only [g, id_eq, mul_one] using ((h₁ v (hI hv)).hasDerivAt.sub_const (f c)).fun_sub
      (((hasDerivAt_id v).sub_const c).const_mul (deriv f c))
  have hH₀ : 0 ≤ H := (abs_nonneg _).trans (hH c hc)
  have hdiff (v : ℝ) (hv : v ∈ uIcc c u) : ‖deriv g v‖ ≤ H * |u - c| := by
    rw [(hD v hv).deriv, Real.norm_eq_abs]
    have h := Convex.norm_image_sub_le_of_norm_deriv_le h₂
      (fun y hy => by rw [Real.norm_eq_abs]; exact hH y hy) (convex_Icc a b) hc (hI hv)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hv) hH₀)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (fun v hv => (hD v hv).differentiableAt)
    hdiff (convex_uIcc c u) left_mem_uIcc right_mem_uIcc
  have hgc : g c = 0 := by simp [g]
  rw [hgc, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  simpa only [g, mul_assoc, ← pow_two, sq_abs] using h

private theorem exp_sub_abs_le {x y B : ℝ} (hx : x ≤ B) (hy : y ≤ B) :
    |Real.exp x - Real.exp y| ≤ Real.exp B * |x - y| := by
  have hbound (v : ℝ) (hv : v ∈ Iic B) : ‖deriv Real.exp v‖ ≤ Real.exp B := by
    rw [(Real.hasDerivAt_exp v).deriv, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr hv
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.exp) (s := Iic B)
    (fun v _ => (Real.hasDerivAt_exp v).differentiableAt) hbound (convex_Iic B) hy hx
  simpa only [Real.norm_eq_abs] using h

/-- The paired relative likelihood has no linear temperature term. Its quadratic
remainder pays the exponential variation of the log likelihood on the window. -/
theorem relative_reflection_quadratic {f : ℝ → ℝ} {c radius S H u : ℝ} (hr : 0 ≤ radius)
    (hpos : ∀ v ∈ Icc (c - radius) (c + radius), 0 < f v)
    (h₁ : ∀ v ∈ Icc (c - radius) (c + radius), DifferentiableAt ℝ (fun w => Real.log (f w)) v)
    (h₂ : ∀ v ∈ Icc (c - radius) (c + radius), DifferentiableAt ℝ (deriv (fun w => Real.log (f w))) v)
    (hS : ∀ v ∈ Icc (c - radius) (c + radius), |deriv (fun w => Real.log (f w)) v| ≤ S)
    (hH : ∀ v ∈ Icc (c - radius) (c + radius), |deriv (deriv (fun w => Real.log (f w))) v| ≤ H)
    (hu : u ∈ Icc (c - radius) (c + radius)) :
    |(f u / f c + f (2 * c - u) / f c) / 2 - 1| ≤ relativeQuadratic S H radius * (u - c) ^ 2 := by
  let ℓ (v : ℝ) := Real.log (f v)
  let R := 2 * c - u
  let A := ℓ u - ℓ c
  let B := ℓ R - ℓ c
  let z := deriv ℓ c * (u - c)
  let P := Real.exp (S * radius)
  have hc : c ∈ Icc (c - radius) (c + radius) :=
    ⟨sub_le_self _ hr, le_add_of_nonneg_right hr⟩
  have hv : R ∈ Icc (c - radius) (c + radius) :=
    ⟨by dsimp only [R]; linarith only [hu.2], by dsimp only [R]; linarith only [hu.1]⟩
  have hS₀ : 0 ≤ S := (abs_nonneg _).trans (hS c hc)
  have hdev (v : ℝ) (hw : v ∈ Icc (c - radius) (c + radius)) : |v - c| ≤ radius :=
    abs_le.mpr ⟨by linarith only [hw.1], by linarith only [hw.2]⟩
  have hvariation (v : ℝ) (hw : v ∈ Icc (c - radius) (c + radius)) : |ℓ v - ℓ c| ≤ S * radius := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le h₁
      (fun y hy => by rw [Real.norm_eq_abs]; exact hS y hy) (convex_Icc _ _) hc hw
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hdev v hw) hS₀)
  have hz : |z| ≤ S * radius := by
    rw [show z = deriv ℓ c * (u - c) from rfl, abs_mul]
    exact mul_le_mul (hS c hc) (hdev u hu) (abs_nonneg _) hS₀
  have hzsq : z ^ 2 ≤ S ^ 2 * (u - c) ^ 2 := by
    dsimp only [z]
    rw [mul_pow, ← sq_abs (deriv ℓ c)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hS c hc) _) (sq_nonneg _)
  have hm : R - c = -(u - c) := by dsimp only [R]; ring
  have hA : |A - z| ≤ H * (u - c) ^ 2 := linear_remainder_le h₁ h₂ hH hc hu
  have hB : |B - -z| ≤ H * (u - c) ^ 2 := by
    have ht := linear_remainder_le h₁ h₂ hH hc hv
    change |ℓ R - ℓ c - deriv ℓ c * (R - c)| ≤ H * (R - c) ^ 2 at ht
    rw [hm, mul_neg, neg_sq] at ht
    exact ht
  have hEa : |Real.exp A - Real.exp z| ≤ P * (H * (u - c) ^ 2) :=
    (exp_sub_abs_le ((le_abs_self _).trans (hvariation u hu)) ((le_abs_self _).trans hz)).trans
      (mul_le_mul_of_nonneg_left hA (Real.exp_nonneg _))
  have hEb : |Real.exp B - Real.exp (-z)| ≤ P * (H * (u - c) ^ 2) :=
    (exp_sub_abs_le ((le_abs_self _).trans (hvariation R hv)) ((neg_le_abs _).trans hz)).trans
      (mul_le_mul_of_nonneg_left hB (Real.exp_nonneg _))
  have hpair₀ : 0 ≤ Real.exp z + Real.exp (-z) - 2 := by
    linarith only [Real.add_one_le_exp z, Real.add_one_le_exp (-z)]
  have hpair : |Real.exp z + Real.exp (-z) - 2| ≤ (S ^ 2 * (u - c) ^ 2) * P := by
    rw [abs_of_nonneg hpair₀]
    exact (exp_pair_sub_two_le z).trans
      (mul_le_mul hzsq (Real.exp_le_exp.mpr hz) (Real.exp_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hratio (v : ℝ) (hw : v ∈ Icc (c - radius) (c + radius)) :
      f v / f c = Real.exp (ℓ v - ℓ c) := by
    simp only [ℓ, Real.exp_sub, Real.exp_log (hpos v hw), Real.exp_log (hpos c hc)]
  change |(f u / f c + f R / f c) / 2 - 1| ≤ _
  rw [hratio u hu, hratio R hv]
  change |(Real.exp A + Real.exp B) / 2 - 1| ≤ _
  rw [show (Real.exp A + Real.exp B) / 2 - 1 =
    ((Real.exp A - Real.exp z) + (Real.exp B - Real.exp (-z)) +
      (Real.exp z + Real.exp (-z) - 2)) / 2 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsum := (abs_add_le (Real.exp A - Real.exp z + (Real.exp B - Real.exp (-z)))
    (Real.exp z + Real.exp (-z) - 2)).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hEa hEb)) hpair)
  exact (div_le_div_of_nonneg_right hsum (by norm_num)).trans_eq (by
    dsimp only [relativeQuadratic, P]
    ring)


/-- Mean of the native cavity Gaussian in the unscaled temperature variable. -/
def nativeCenter (rate E : ℝ) : ℝ := 2 * rate * E

/-- A symmetric open window of unscaled temperature radius `W`. -/
def nativeWindow (rate E W : ℝ) : Set ℝ :=
  Ioo (nativeCenter rate E - W) (nativeCenter rate E + W)

private theorem native_reflect_preserving (rate E : ℝ) :
    MeasurePreserving (fun u => 2 * nativeCenter rate E - u)
      (cavityGaussianLaw rate E) (cavityGaussianLaw rate E) := by
  refine ⟨by fun_prop, ?_⟩
  let c := nativeCenter rate E
  let variance := Real.toNNReal (2 * rate)
  change (gaussianReal c variance).map (2 * c - ·) = gaussianReal c variance
  rw [gaussianReal_map_const_sub, show 2 * c - c = c by ring]

private theorem integral_native_reflect {rate E : ℝ} {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ u, f (2 * nativeCenter rate E - u) ∂cavityGaussianLaw rate E) =
      ∫ u, f u ∂cavityGaussianLaw rate E := by
  have h := native_reflect_preserving rate E
  rw [← integral_map h.measurable.aemeasurable hf.aestronglyMeasurable, h.map_eq]

private theorem reflect_mem_nativeWindow_iff {rate E W u : ℝ} :
    2 * nativeCenter rate E - u ∈ nativeWindow rate E W ↔ u ∈ nativeWindow rate E W := by
  change (_ < _ ∧ _ < _) ↔ (_ < _ ∧ _ < _)
  constructor <;> intro h <;> exact ⟨by linarith only [h.2], by linarith only [h.1]⟩

/-- The centered linear term integrates to zero on the symmetric native window. -/
theorem native_window_linear_zero (rate E W : ℝ) :
    (∫ u in nativeWindow rate E W, (u - nativeCenter rate E) ∂cavityGaussianLaw rate E) = 0 := by
  let c := nativeCenter rate E
  let J := nativeWindow rate E W
  let F := J.indicator (fun u => u - c)
  have hJ : MeasurableSet J := measurableSet_Ioo
  have hFm : Measurable F := (measurable_id.sub measurable_const).indicator hJ
  have hodd (u : ℝ) : F (2 * c - u) = -F u := by
    by_cases hu : u ∈ J
    · have hv : 2 * c - u ∈ J := reflect_mem_nativeWindow_iff.mpr hu
      simp only [F, indicator_of_mem hv, indicator_of_mem hu]
      ring
    · have hv : 2 * c - u ∉ J := fun h => hu (reflect_mem_nativeWindow_iff.mp h)
      simp only [F, indicator_of_notMem hv, indicator_of_notMem hu, neg_zero]
  have h := integral_native_reflect (rate := rate) (E := E) hFm
  change (∫ u, F (2 * c - u) ∂cavityGaussianLaw rate E) = _ at h
  simp_rw [hodd, integral_neg] at h
  rw [← integral_indicator hJ]
  change (∫ u, F u ∂cavityGaussianLaw rate E) = 0
  linarith only [h]

/-- Both tails outside an arbitrary symmetric window of native temperature. -/
theorem native_window_tail {rate E W : ℝ} (hr : 0 < rate) (hW : 0 ≤ W) :
    (cavityGaussianLaw rate E).real (nativeWindow rate E W)ᶜ ≤
      2 * Real.exp (-(W ^ 2 / (4 * rate))) := by
  let c := nativeCenter rate E
  let μ := cavityGaussianLaw rate E
  let variance := Real.toNNReal (2 * rate)
  let t := W / (2 * rate)
  have hmodel : μ = gaussianReal c variance := rfl
  have ht : 0 ≤ t := div_nonneg hW (by positivity)
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (gaussianReal c variance))
  have hlo := measure_le_le_exp_mul_mgf (X := fun u : ℝ => u) (μ := μ) (t := -t) (c - W)
    (neg_nonpos.mpr ht) (integrable_exp_mul_gaussianReal (μ := c) (v := variance) (-t))
  have hhi := measure_ge_le_exp_mul_mgf (X := fun u : ℝ => u) (μ := μ) (t := t) (c + W)
    ht (integrable_exp_mul_gaussianReal (μ := c) (v := variance) t)
  change μ.real (Iic (c - W)) ≤ _ at hlo
  change μ.real (Ici (c + W)) ≤ _ at hhi
  have hvar : (variance : ℝ) = 2 * rate := Real.coe_toNNReal _ (by positivity)
  rw [hmodel, mgf_fun_id_gaussianReal, hvar, ← Real.exp_add] at hlo hhi
  have hloexp : -(-t) * (c - W) + (c * (-t) + 2 * rate * (-t) ^ 2 / 2) =
      -(W ^ 2 / (4 * rate)) := by
    dsimp only [t]
    field_simp [hr.ne']
    ring
  have hhiexp : -t * (c + W) + (c * t + 2 * rate * t ^ 2 / 2) =
      -(W ^ 2 / (4 * rate)) := by
    dsimp only [t]
    field_simp [hr.ne']
    ring
  rw [hloexp] at hlo
  rw [hhiexp] at hhi
  change μ.real (Iic (c - W)) ≤ _ at hlo
  change μ.real (Ici (c + W)) ≤ _ at hhi
  change μ.real (Ioo (c - W) (c + W))ᶜ ≤ _
  rw [show (Ioo (c - W) (c + W))ᶜ = Iic (c - W) ∪ Ici (c + W) by
    ext y
    simp only [mem_compl_iff, mem_Ioo, mem_union, mem_Iic, mem_Ici, not_and_or, not_lt]]
  exact (measureReal_union_le _ _).trans ((add_le_add hlo hhi).trans_eq (by ring))

private theorem native_average_bound {rate E W C B : ℝ} (hr : 0 < rate)
    (hB : 0 ≤ B) {f : ℝ → ℝ} (hf : Measurable f)
    (hcap : ∀ u, f u ∈ Icc (0 : ℝ) C)
    (hcentral : ∀ u ∈ nativeWindow rate E W,
      |(f u + f (2 * nativeCenter rate E - u)) / 2 - 1| ≤ B * (u - nativeCenter rate E) ^ 2) :
    |(∫ u, f u ∂cavityGaussianLaw rate E) - 1| ≤
      B * (2 * rate) + (C + 1) * (cavityGaussianLaw rate E).real (nativeWindow rate E W)ᶜ := by
  let μ := cavityGaussianLaw rate E
  let c := nativeCenter rate E
  let variance := Real.toNNReal (2 * rate)
  let J := nativeWindow rate E W
  let reflect (u : ℝ) := 2 * c - u
  let avg (u : ℝ) := (f u + f (reflect u)) / 2
  let g (u : ℝ) := avg u - 1
  let tail := Jᶜ.indicator (fun _ : ℝ => C + 1)
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (gaussianReal c variance))
  have hfI : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (hcap u).1]; exact (hcap u).2)
  have hR : Integrable (fun u => f (reflect u)) μ :=
    (native_reflect_preserving rate E).integrable_comp_of_integrable hfI
  have havg : Integrable avg μ := (hfI.add hR).div_const 2
  have hg : Integrable g μ := havg.sub (integrable_const _)
  have hgint : (∫ u, g u ∂μ) = (∫ u, f u ∂μ) - 1 := by
    unfold g avg
    rw [integral_sub havg (integrable_const _), integral_div, integral_add hfI hR,
      show (∫ u, f (reflect u) ∂μ) = ∫ u, f u ∂μ from integral_native_reflect hf, integral_const]
    simp
  have hvar : (∫ u, (u - c) ^ 2 ∂μ) = 2 * rate := by
    change (∫ u, (u - c) ^ 2 ∂gaussianReal c variance) = _
    have h := variance_fun_id_gaussianReal (μ := c) (v := variance)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
    exact h.trans (Real.coe_toNNReal _ (by positivity))
  have hsq : Integrable (fun u => (u - c) ^ 2) μ := by
    by_contra hn
    rw [integral_undef hn] at hvar
    linarith only [hvar, hr]
  have hJ : MeasurableSet J := measurableSet_Ioo
  have htail : Integrable tail μ := (integrable_const _).indicator hJ.compl
  have hmajor (u : ℝ) : |g u| ≤ B * (u - c) ^ 2 + tail u := by
    by_cases hu : u ∈ J
    · rw [show tail u = 0 from indicator_of_notMem (show u ∉ Jᶜ from not_not_intro hu) _, add_zero]
      exact hcentral u hu
    · rw [show tail u = C + 1 from indicator_of_mem (show u ∈ Jᶜ from hu) _]
      have havg₀ : 0 ≤ avg u := by dsimp only [avg]; linarith [(hcap u).1, (hcap (reflect u)).1]
      have havg₁ : avg u ≤ C := by dsimp only [avg]; linarith [(hcap u).2, (hcap (reflect u)).2]
      have habs : |g u| ≤ C + 1 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg havg₀, abs_one]
        exact add_le_add havg₁ le_rfl
      exact habs.trans (le_add_of_nonneg_left (mul_nonneg hB (sq_nonneg _)))
  rw [← hgint]
  refine abs_integral_le_integral_abs.trans ((integral_mono hg.abs ((hsq.const_mul B).add htail) hmajor).trans_eq ?_)
  have hout : (∫ u, tail u ∂μ) = (C + 1) * μ.real Jᶜ := by
    rw [show tail = Jᶜ.indicator (fun _ : ℝ => C + 1) from rfl,
      integral_indicator hJ.compl, setIntegral_const, smul_eq_mul, mul_comm]
  change (∫ u, B * (u - c) ^ 2 + tail u ∂μ) = _
  rw [integral_add (hsq.const_mul B) htail, integral_const_mul, hvar, hout]


/-- Closed dimensionless interval corresponding to the native open Gaussian window. -/
def dimensionlessWindow (rate E W M : ℝ) : Set ℝ :=
  Icc (nativeCenter rate E / M - W / M) (nativeCenter rate E / M + W / M)

private theorem dimensionlessCenter_mem {rate E W M : ℝ} (hM : 0 < M) (hW : 0 ≤ W) :
    nativeCenter rate E / M ∈ dimensionlessWindow rate E W M := by
  have h := div_nonneg hW hM.le
  exact ⟨sub_le_self _ h, le_add_of_nonneg_right h⟩

/-- Relative averaging under the native Gaussian. Only the central interval
uses logarithms. The tail coefficient retains the nominal word probability. -/
theorem relative_gaussian_average {rate E W M S H : ℝ} (hr : 0 < rate) (hW : 0 ≤ W) (hM : 0 < M)
    {f : ℝ → ℝ} (hf : Measurable f) (hcap : ∀ v, f v ∈ Icc (0 : ℝ) 1)
    (hpos : ∀ v ∈ dimensionlessWindow rate E W M, 0 < f v)
    (h₁ : ∀ v ∈ dimensionlessWindow rate E W M, DifferentiableAt ℝ (fun w => Real.log (f w)) v)
    (h₂ : ∀ v ∈ dimensionlessWindow rate E W M, DifferentiableAt ℝ (deriv (fun w => Real.log (f w))) v)
    (hS : ∀ v ∈ dimensionlessWindow rate E W M, |deriv (fun w => Real.log (f w)) v| ≤ S)
    (hH : ∀ v ∈ dimensionlessWindow rate E W M, |deriv (deriv (fun w => Real.log (f w))) v| ≤ H) :
    let nominal := f (nativeCenter rate E / M)
    |(∫ u, f (u / M) ∂cavityGaussianLaw rate E) / nominal - 1| ≤
      relativeQuadratic S H (W / M) * (2 * rate / M ^ 2) +
        (1 / nominal + 1) * (2 * Real.exp (-(W ^ 2 / (4 * rate)))) := by
  let c := nativeCenter rate E
  let nominal := f (c / M)
  let F (u : ℝ) := f (u / M) / nominal
  let B := relativeQuadratic S H (W / M) / M ^ 2
  have hc := dimensionlessCenter_mem (rate := rate) (E := E) hM hW
  have hq : 0 < nominal := hpos _ hc
  have hH₀ : 0 ≤ H := (abs_nonneg _).trans (hH _ hc)
  have hB : 0 ≤ B := by unfold B relativeQuadratic; positivity
  have hF : Measurable F := (hf.comp (measurable_id.div_const M)).div_const nominal
  have hFcap (u : ℝ) : F u ∈ Icc (0 : ℝ) (1 / nominal) :=
    ⟨div_nonneg (hcap _).1 hq.le, div_le_div_of_nonneg_right (hcap _).2 hq.le⟩
  have hcentral (u : ℝ) (hu : u ∈ nativeWindow rate E W) :
      |(F u + F (2 * c - u)) / 2 - 1| ≤ B * (u - c) ^ 2 := by
    have hu' : u / M ∈ dimensionlessWindow rate E W M := by
      have hlo := div_le_div_of_nonneg_right hu.1.le hM.le
      have hhi := div_le_div_of_nonneg_right hu.2.le hM.le
      rw [sub_div] at hlo
      rw [add_div] at hhi
      exact ⟨hlo, hhi⟩
    have h := relative_reflection_quadratic (div_nonneg hW hM.le) hpos h₁ h₂ hS hH hu'
    have hreflect : 2 * (c / M) - u / M = (2 * c - u) / M := by rw [sub_div, mul_div_assoc]
    change |(f (u / M) / nominal + f (2 * (c / M) - u / M) / nominal) / 2 - 1| ≤
      relativeQuadratic S H (W / M) * (u / M - c / M) ^ 2 at h
    rw [hreflect, ← sub_div, div_pow] at h
    exact h.trans_eq (by dsimp only [B]; ring)
  have h := native_average_bound hr hB hF hFcap hcentral
  change |(∫ u, f (u / M) / nominal ∂cavityGaussianLaw rate E) - 1| ≤ _ at h
  rw [integral_div] at h
  change |(∫ u, f (u / M) ∂cavityGaussianLaw rate E) / nominal - 1| ≤ _
  calc
    _ ≤ B * (2 * rate) + (1 / nominal + 1) * (cavityGaussianLaw rate E).real (nativeWindow rate E W)ᶜ := h
    _ ≤ B * (2 * rate) + (1 / nominal + 1) * (2 * Real.exp (-(W ^ 2 / (4 * rate)))) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (native_window_tail hr hW) (by positivity))
    _ = _ := by dsimp only [B]; ring

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

open private main_index_pos spacing_pos from QG.Scalar.BlackHoles.Microscopic.Emission.MainWordTemperature

/-- The unscaled Gaussian's nominal dimensionless temperature at source `m`. -/
def nominalTemperature (d : Mesh s) (m : ℕ) : ℝ :=
  nativeCenter d.rate (IdleLaw.mass s m) / s.2.1

private theorem mainLikelihood_div (g : Gates F d) (hM : 0 < s.2.1) (m : ℕ)
    (α : IdleLaw.Word) (u : ℝ) : mainLikelihood g m α (u / s.2.1) = conditional g m u α := by
  rw [mainLikelihood, ← mul_div_assoc, mul_div_cancel_left₀ u hM.ne']

/-- Relative Gaussian correction to the original conditional main-list word law. -/
theorem gaussianWordMass_relative_le_of_bounds (g : Gates F d) (hM : 0 < s.2.1)
    (hL : 0 < length₂ s) {m : ℕ} (hm : main d m) {α : IdleLaw.Word} {W βlo S H : ℝ}
    (hW : 0 ≤ W) (hβlo : 0 < βlo) (hwindow : βlo ≤ nominalTemperature d m - W / s.2.1)
    (hpositive : 0 < mainLikelihood g m α (nominalTemperature d m))
    (hS : ∀ v ∈ dimensionlessWindow d.rate (IdleLaw.mass s m) W s.2.1,
      |deriv (fun w => Real.log (mainLikelihood g m α w)) v| ≤ S)
    (hH : ∀ v ∈ dimensionlessWindow d.rate (IdleLaw.mass s m) W s.2.1,
      |deriv (deriv (fun w => Real.log (mainLikelihood g m α w))) v| ≤ H) :
    let q := mainLikelihood g m α (nominalTemperature d m)
    |gaussianWordMass g m α / q - 1| ≤
      relativeQuadratic S H (W / s.2.1) * (2 * d.rate / s.2.1 ^ 2) +
        (1 / q + 1) * (2 * Real.exp (-(W ^ 2 / (4 * d.rate)))) := by
  have hs := spacing_pos hM hL
  have hm₀ := main_index_pos hM hm
  have hβ : 0 < nominalTemperature d m := hβlo.trans_le
    (hwindow.trans (sub_le_self _ (div_nonneg hW hM.le)))
  have hw := (mainLikelihood_pos_iff g hM hL hm hβ).mp hpositive
  have hTemp (v : ℝ) (hv : v ∈ dimensionlessWindow d.rate (IdleLaw.mass s m) W s.2.1) : 0 < v :=
    hβlo.trans_le (hwindow.trans hv.1)
  have hp (v : ℝ) (hv : v ∈ dimensionlessWindow d.rate (IdleLaw.mass s m) W s.2.1) :
      0 < mainLikelihood g m α v :=
    (mainLikelihood_pos_iff g hM hL hm (hTemp v hv)).mpr hw
  have hMeas : Measurable (mainLikelihood g m α) :=
    (conditional_measurable g m α).comp (measurable_const.mul measurable_id)
  have hcap (v : ℝ) : mainLikelihood g m α v ∈ Icc (0 : ℝ) 1 := by
    have hn := conditional_nonneg g hs hm₀ (s.2.1 * v) α
    have h := ENNReal.le_tsum (f := fun w => ENNReal.ofReal (conditional g m (s.2.1 * v) w)) α
    rw [conditional_ofReal_tsum_one g hs hm₀] at h
    exact ⟨hn, by simpa only [mainLikelihood, ENNReal.toReal_one, ENNReal.toReal_ofReal hn] using
      ENNReal.toReal_mono ENNReal.one_ne_top h⟩
  have h := relative_gaussian_average d.allowed.2.2.2.2.1.1 hW hM hMeas hcap hp
    (fun v hv => (hasDerivAt_logLikelihood g hM hL hm (hTemp v hv) (hp v hv)).differentiableAt)
    (fun v hv => (hasDerivAt_deriv_logLikelihood g hM hL hm (hTemp v hv) (hp v hv)).differentiableAt)
    hS hH
  dsimp only at h
  simp_rw [mainLikelihood_div g hM] at h
  dsimp only [nominalTemperature, gaussianWordMass]
  simp_rw [mainLikelihood_div g hM]
  exact h

/-- The relative Gaussian estimate on the clipped main-list word class, with the
explicit derivative constants and the native Gaussian variance and tail. -/
theorem gaussianWordMass_relative_le_of_cutoffs (g : Gates F d) (hM : 0 < s.2.1)
    (hL : 1 ≤ length₂ s) {m : ℕ} (hm : main d m) {α : IdleLaw.Word} {W βlo klo khi K C : ℝ}
    (hW : 0 ≤ W) (hβlo : 0 < βlo) (hwindow : βlo ≤ nominalTemperature d m - W / s.2.1)
    (hklo : 0 < klo) (hlow : klo ≤ d.low) (hhigh : d.high ≤ khi) (hK : (d.list.card : ℝ) ≤ K)
    (hC : (wordCount d α : ℝ) ≤ C * length₂ s)
    (hpositive : 0 < mainLikelihood g m α (nominalTemperature d m)) :
    let q := mainLikelihood g m α (nominalTemperature d m)
    let budget := (2 * (K * (khi / (2 * Real.pi) + 1)) + C) * length₂ s
    let S := scoreCap βlo klo khi * budget
    let H := curvatureCap βlo klo khi * budget
    |gaussianWordMass g m α / q - 1| ≤
      relativeQuadratic S H (W / s.2.1) * (2 * d.rate / s.2.1 ^ 2) +
        (1 / q + 1) * (2 * Real.exp (-(W ^ 2 / (4 * d.rate)))) := by
  have hL₀ := zero_lt_one.trans_le hL
  have hβ : 0 < nominalTemperature d m := hβlo.trans_le
    (hwindow.trans (sub_le_self _ (div_nonneg hW hM.le)))
  have hw := (mainLikelihood_pos_iff g hM hL₀ hm hβ).mp hpositive
  have hbounds (v : ℝ) (hv : v ∈ dimensionlessWindow d.rate (IdleLaw.mass s m) W s.2.1) := by
    have hvl := hwindow.trans hv.1
    exact log_derivative_bounds_length₂ g hM hL hm hβlo hklo hvl hlow hhigh hK hC
      ((mainLikelihood_pos_iff g hM hL₀ hm (hβlo.trans_le hvl)).mpr hw)
  exact gaussianWordMass_relative_le_of_bounds g hM hL₀ hm hW hβlo hwindow hpositive
    (fun v hv => (hbounds v hv).1) (fun v hv => (hbounds v hv).2)

/-- Add the price of the rounded-to-Gaussian trace separately. The positive word
floor is a supplied lower bound on the nominal likelihood. -/
theorem transition_relative_le_of_trace (g : Gates F d) {m : ℕ} {α : IdleLaw.Word}
    {δ floor gaussianError : ℝ} (hδ : 0 ≤ δ) (htrace : traceLaw g m δ) (hfloor : 0 < floor)
    (hword : floor ≤ mainLikelihood g m α (nominalTemperature d m))
    (hgaussian : |gaussianWordMass g m α / mainLikelihood g m α (nominalTemperature d m) - 1| ≤ gaussianError) :
    |transition g m α / mainLikelihood g m α (nominalTemperature d m) - 1| ≤
      gaussianError + 2 * δ / floor := by
  let q := mainLikelihood g m α (nominalTemperature d m)
  have hq := hfloor.trans_le hword
  unfold traceLaw at htrace
  simp_rw [← gaussianWordMass_eq_canonical] at htrace
  have ht := (ENNReal.le_tsum (f := fun w => ENNReal.ofReal |transition g m w - gaussianWordMass g m w|) α).trans htrace
  have ht' := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2 * δ)).mp ht
  have hp : |transition g m α / q - gaussianWordMass g m α / q| ≤ 2 * δ / floor := by
    rw [← sub_div, abs_div, abs_of_pos hq]
    exact div_le_div₀ (by positivity) ht' hfloor hword
  change |transition g m α / q - 1| ≤ _
  exact (abs_sub_le _ (gaussianWordMass g m α / q) _).trans ((add_le_add hp hgaussian).trans_eq (add_comm _ _))

end QG.Scalar.Microscopic.MainWordGaussian
