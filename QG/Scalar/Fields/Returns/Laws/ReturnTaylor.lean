import QG.Scalar.Fields.Returns.Laws.ScaledHistory
import QG.Scalar.Geometry.Dirichlet.PhaseRiesz
import Mathlib.Analysis.Calculus.Taylor

/-! The common quadratic amplitude in all weighted energy coordinates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff ENNReal

namespace QG.Scalar.Fields
open ScalarModel Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

private theorem bracket_ge_one (k : Space3) : 1 ≤ bracket k := by
  unfold bracket
  exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

private theorem bracket_pow_pos (m : ℕ) (k : Space3) : 0 < bracket k ^ m :=
  pow_pos (zero_lt_one.trans_le (bracket_ge_one k)) m

private theorem coordinates_rep {m : ℕ} {y : Amp} (hy : X m y) :
    (fun k i => coordinates m y i k) =ᵐ[volume] xWeight m y := by
  have h (i : Component) : ⇑(coordinates m y i) =ᵐ[volume] fun k => xWeight m y k i := by
    rw [coordinates, dite_eq_left (hy.1 i)]
    exact (hy.1 i).coeFn_toLp
  exact (ae_all_iff.mpr h).mono fun k hk => funext hk

private theorem X_of_weight_ae {m : ℕ} {y : Amp} {p : Phase}
    (h : xWeight m y =ᵐ[volume] fun k i => p i k)
    (hs : ∀ᵐ k ∂volume, Screen k (xWeight m y k)) : X m y :=
  ⟨fun i => (Lp.memLp (p i)).ae_eq (h.symm.fun_comp fun z => z i), hs⟩

private theorem coordinates_eq_of_weight_ae {m : ℕ} {y : Amp} {p : Phase}
    (hy : X m y) (h : xWeight m y =ᵐ[volume] fun k i => p i k) : coordinates m y = p := by
  funext i
  exact Lp.ext (((coordinates_rep hy).trans h).fun_comp fun z => z i)

private theorem coordinates_mem_freeSpace {y : Amp} (hy : SmoothEnergy y) (m : ℕ) :
    coordinates m y ∈ freeSpace := by
  let z := weightedAmp y (fun k => bracket k ^ m * (bracket k ^ 2)⁻¹)
  have he (n : ℕ) : xWeight n z = weightedAmp y (fun k =>
      bracket k ^ (n + m) * (bracket k ^ 2)⁻¹) := by
    funext k
    simp only [xWeight, z, weightedAmp, smul_smul, pow_add, mul_assoc]
  have hz : SmoothEnergy z := by
    intro n
    rw [X, he]
    apply (weighted_amplitude_of_X (hy (n + m)) (B := 1) (by unfold bracket; fun_prop) ?_).1
    intro k
    have hpos := bracket_pow_pos 2 k
    rw [abs_mul, abs_of_nonneg (bracket_pow_pos (n + m) k).le,
      abs_of_nonneg (inv_nonneg.mpr hpos.le), one_mul]
    exact mul_le_of_le_one_right (bracket_pow_pos (n + m) k).le
      (inv_le_one_of_one_le₀ (one_le_pow₀ (bracket_ge_one k)))
  have he' : xWeight 2 z = xWeight m y := by
    rw [he]
    funext k
    change (bracket k ^ (2 + m) * (bracket k ^ 2)⁻¹) • y k = bracket k ^ m • y k
    rw [pow_add, mul_comm (bracket k ^ 2), mul_assoc, mul_inv_cancel₀ (bracket_pow_pos 2 k).ne', mul_one]
  have hc : coordinates 2 z = coordinates m y := by
    apply coordinates_eq_of_weight_ae (hz 2)
    rw [he']
    exact (coordinates_rep (hy m)).symm
  rw [← hc]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨z, hz, rfl⟩)

private theorem inv_weight_measurable (m : ℕ) :
    Measurable (fun k : Space3 => (bracket k ^ m)⁻¹) := by unfold bracket; fun_prop

private def invWeightLp (m : ℕ) : Lp ℝ ∞ (volume : Measure Space3) :=
  let w := fun k : Space3 => (bracket k ^ m)⁻¹
  (memLp_top_of_bound (inv_weight_measurable m).aestronglyMeasurable 1
    (.of_forall fun k => by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (bracket_pow_pos m k).le)]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (bracket_ge_one k)))).toLp w

private def unweightCoordinates (m : ℕ) : Phase →L[ℝ] Phase :=
  let M := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).holderL volume ∞ 2 2 (invWeightLp m)
  ContinuousLinearMap.pi (fun i : Component => M ∘L ContinuousLinearMap.proj i)

private theorem unweight_ae (m : ℕ) (p : Phase) :
    (fun k i => unweightCoordinates m p i k) =ᵐ[volume]
      fun k i => (bracket k ^ m)⁻¹ • p i k := by
  have hw : ⇑(invWeightLp m) =ᵐ[volume] fun k => (bracket k ^ m)⁻¹ :=
    by unfold invWeightLp; exact MemLp.coeFn_toLp _
  have h (i : Component) : ⇑(unweightCoordinates m p i) =ᵐ[volume]
      fun k => (bracket k ^ m)⁻¹ • p i k :=
    ((ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).coeFn_holder (invWeightLp m) (p i)).trans
      (hw.mono fun k hk => by simp only [ContinuousLinearMap.lsmul_apply, hk])
  exact (ae_all_iff.mpr h).mono fun k hk => funext hk

private theorem unweight_injective (m : ℕ) : Function.Injective (unweightCoordinates m) := by
  intro p q hpq
  funext i
  apply Lp.ext
  filter_upwards [unweight_ae m p, unweight_ae m q] with k hp hq
  have he := congrFun (hp.symm.trans ((congrArg (fun v : Phase => fun i => v i k) hpq).trans hq)) i
  exact smul_right_injective ℂ (inv_ne_zero (bracket_pow_pos m k).ne') he

private theorem unweight_coordinates {m : ℕ} {y : Amp} (hy : X m y) (hy₀ : X 0 y) :
    unweightCoordinates m (coordinates m y) = coordinates 0 y := by
  funext i
  apply Lp.ext
  filter_upwards [unweight_ae m (coordinates m y), coordinates_rep hy, coordinates_rep hy₀]
    with k h ha hb
  rw [congrFun h i, congrFun ha i, congrFun hb i]
  simp only [xWeight, weightedAmp, Pi.smul_apply, smul_smul, inv_mul_cancel₀ (bracket_pow_pos m k).ne',
    pow_zero, one_smul]

private theorem taylor_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiffAt ℝ 3 f 0) (h₀ : f 0 = 0) (h₁ : deriv f 0 = 0) :
    ∃ δ > 0, ∃ B ≥ 0, ∀ b ∈ Icc 0 δ,
      ‖f b - b ^ 2 • ((2 : ℝ)⁻¹ • iteratedDeriv 2 f 0)‖ ≤ B * b ^ 3 := by
  obtain ⟨U, hU, hUf⟩ := hf.contDiffOn (m := 3) le_rfl (by norm_num)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
  let δ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hs : Icc 0 δ ⊆ Metric.ball (0 : ℝ) r := by
    intro b hb
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hb.1]
    exact hb.2.trans_lt (by dsimp [δ]; linarith)
  have hc : ContDiffOn ℝ 3 f (Icc 0 δ) := hUf.mono (hs.trans hsub)
  obtain ⟨B, hB⟩ := exists_taylor_mean_remainder_bound (n := 2) hδ.le hc
  refine ⟨δ, hδ, max B 0, le_max_right _ _, fun b hb => ?_⟩
  have hq (n : ℕ) (hn : (n : ℕ∞ω) ≤ 3) :
      iteratedDerivWithin n f (Icc 0 δ) 0 = iteratedDeriv n f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hδ) (hf.of_le hn) ⟨le_rfl, hδ.le⟩
  have hp : taylorWithinEval f 2 (Icc 0 δ) 0 b = b ^ 2 • ((2 : ℝ)⁻¹ • iteratedDeriv 2 f 0) := by
    rw [taylorWithinEval_succ f 1, taylorWithinEval_succ f 0, taylor_within_zero_eval,
      hq 1 (by norm_num), hq 2 (by norm_num), iteratedDeriv_one, h₀, h₁, smul_zero, add_zero, sub_zero]
    rw [smul_smul]
    norm_num [mul_comm]
  exact (by simpa only [hp, sub_zero] using hB b hb : ‖f b - b ^ 2 •
    ((2 : ℝ)⁻¹ • iteratedDeriv 2 f 0)‖ ≤ B * b ^ 3).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hb.1 _))

theorem taylor_quadratic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiffAt ℝ 3 f 0) (h₀ : f 0 = 0) (h₁ : deriv f 0 = 0) :
    ∃ B ≥ 0, ∀ᶠ b in 𝓝 (0 : ℝ),
      ‖f b - b ^ 2 • ((2 : ℝ)⁻¹ • iteratedDeriv 2 f 0)‖ ≤ B * |b| ^ 3 := by
  obtain ⟨δ, hδ, B, hB, hpos⟩ := taylor_nonneg hf h₀ h₁
  let g (b : ℝ) := f (-b)
  have hg : ContDiffAt ℝ 3 g 0 := by
    have hf' : ContDiffAt ℝ 3 f (-(0 : ℝ)) := by simpa only [neg_zero] using hf
    exact hf'.comp 0 contDiffAt_id.neg
  have hg₁ : deriv g 0 = 0 := by
    rw [← iteratedDeriv_one, iteratedDeriv_comp_neg]
    simp [iteratedDeriv_one, h₁]
  obtain ⟨ε, hε, C, hC, hneg⟩ := taylor_nonneg hg (by simpa only [g, neg_zero] using h₀) hg₁
  refine ⟨max B C, hB.trans (le_max_left _ _), ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ hε)] with b hb
  have hb' : |b| < min δ ε := by
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hb
  by_cases hs : 0 ≤ b
  · rw [abs_of_nonneg hs] at hb' ⊢
    exact (hpos b ⟨hs, hb'.le.trans (min_le_left _ _)⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hs _))
  · have hn : 0 ≤ -b := neg_nonneg.mpr (le_of_not_ge hs)
    have hbε : -b ≤ ε := by
      rw [abs_of_nonpos (le_of_not_ge hs)] at hb'
      exact hb'.le.trans (min_le_right _ _)
    have hh := hneg (-b) ⟨hn, hbε⟩
    simp only [g, neg_neg, neg_sq, iteratedDeriv_comp_neg, neg_zero] at hh
    norm_num at hh
    rw [abs_of_nonpos (le_of_not_ge hs)]
    simpa only [one_div] using hh.trans
      (mul_le_mul_of_nonneg_right (le_max_right B C) (pow_nonneg hn 3))

theorem quadratic_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {p : E} {B : ℝ}
    (h : ∀ᶠ b in 𝓝 (0 : ℝ), ‖f b - b ^ 2 • p‖ ≤ B * |b| ^ 3) :
    Tendsto (fun b : ℝ => (b ^ 2)⁻¹ • f b) (𝓝[≠] 0) (𝓝 p) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have habs : Tendsto (fun b : ℝ => B * |b|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa only [abs_zero, mul_zero] using
      ((continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).const_mul B
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ habs
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with b hb hn
  have hne : b ≠ 0 := hn
  have he : (b ^ 2)⁻¹ • (f b - b ^ 2 • p) = (b ^ 2)⁻¹ • f b - p := by
    rw [smul_sub, inv_smul_smul₀ (pow_ne_zero 2 hne)]
  rw [dist_eq_norm, ← he]
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_pow]
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by field_simp [abs_ne_zero.mpr hne])

/-- With vanishing first endpoint derivative in the unweighted coordinates,
one smooth energy amplitude gives the quadratic term at every weight. -/
theorem scaled_history_return_taylor {c : Constants} {C : Chart c}
    (e : Canonical.Evolution C) (d : History)
    (h₁ : deriv (fun b : ℝ => coordinates 0 (Canonical.follow e (scaled b d))) 0 = 0) :
    ∃ rE : Amp, SmoothEnergy rE ∧
      (∀ m, coordinates m rE = (2 : ℝ)⁻¹ • iteratedDeriv 2
        (fun b : ℝ => coordinates m (Canonical.follow e (scaled b d))) 0) ∧
      ∀ m, ∃ B ≥ 0, ∀ᶠ b in 𝓝 (0 : ℝ),
        let u := Canonical.follow e (scaled b d) - b ^ 2 • rE
        Canonical.Regular e (scaled b d) ∧ X m u ∧ xNorm m u ≤ B * |b| ^ 3 := by
  obtain ⟨ε, hε, hreg, hf, hzero⟩ := scaled_history_smooth e d
  let U := Metric.ball (0 : ℝ) ε
  let y (b : ℝ) := Canonical.follow e (scaled b d)
  let F (m : ℕ) (b : ℝ) := coordinates m (y b)
  let Q (m : ℕ) := (2 : ℝ)⁻¹ • iteratedDeriv 2 (F m) 0
  have hU := Metric.ball_mem_nhds (0 : ℝ) hε
  have hU₀ : 0 ∈ U := Metric.mem_ball_self hε
  have hC (m : ℕ) : ContDiffAt ℝ 3 (F m) 0 :=
    ((hf.2 m _ hU₀).contDiffAt hU).of_le (by simp)
  have hF₀ (m : ℕ) : F m 0 = 0 :=
    (Canonical.SmallBranch.coordinates_congr (hf.1 0 hU₀ m) (x_zero m) hzero).trans (coordinates_zero m)
  have hcompat (m : ℕ) : (fun b => unweightCoordinates m (F m b)) =ᶠ[𝓝 0] F 0 :=
    (eventually_mem_set.mpr hU).mono fun b hb => unweight_coordinates (hf.1 b hb m) (hf.1 b hb 0)
  have hF₁ (m : ℕ) : deriv (F m) 0 = 0 := by
    apply unweight_injective m
    rw [map_zero]
    have hd := (unweightCoordinates m).hasFDerivAt.comp_hasDerivAt 0
      ((hC m).differentiableAt (by norm_num)).hasDerivAt
    rw [← hd.deriv]
    exact (hcompat m).deriv_eq.trans h₁
  choose B hB hrem using fun m => taylor_quadratic (hC m) (hF₀ m) (hF₁ m)
  have hQ (m : ℕ) := quadratic_tendsto (p := Q m) (hrem m)
  have hlink (m : ℕ) : unweightCoordinates m (Q m) = Q 0 := by
    apply tendsto_nhds_unique _ (hQ 0)
    refine ((unweightCoordinates m).continuous.continuousAt.tendsto.comp (hQ m)).congr' ?_
    filter_upwards [(hcompat m).filter_mono nhdsWithin_le_nhds] with b hb
    change unweightCoordinates m ((b ^ 2)⁻¹ • F m b) = (b ^ 2)⁻¹ • F 0 b
    rw [map_smul, hb]
  have hscreen (m : ℕ) : ∀ᵐ k ∂volume, Screen k (fun i => Q m i k) := by
    have hmem : Q m ∈ freeSpace := by
      apply freeSpace_closed.mem_of_tendsto (hQ m)
      filter_upwards [(eventually_mem_set.mpr hU).filter_mono nhdsWithin_le_nhds] with b hb
      exact freeSpace.smul_mem _ (coordinates_mem_freeSpace (hf.1 b hb) m)
    obtain ⟨v, hv, he⟩ := freeSpace_realize hmem
    rw [← he]
    filter_upwards [coordinates_rep hv, hv.2] with k hk hs
    rwa [hk]
  let rE : Amp := fun k i => Q 0 i k
  have hcoeff (m : ℕ) : xWeight m rE =ᵐ[volume] fun k i => Q m i k := by
    filter_upwards [unweight_ae m (Q m)] with k hk
    rw [hlink m] at hk
    change (bracket k ^ m) • (fun i => Q 0 i k) = _
    change (fun i => Q 0 i k) = (bracket k ^ m)⁻¹ • (fun i => Q m i k) at hk
    rw [hk, smul_inv_smul₀ (bracket_pow_pos m k).ne']
  have hrE (m : ℕ) : X m rE := by
    apply X_of_weight_ae (hcoeff m)
    filter_upwards [hcoeff m, hscreen m] with k hk hs
    rwa [hk]
  have hcoord (m : ℕ) : coordinates m rE = Q m := coordinates_eq_of_weight_ae (hrE m) (hcoeff m)
  refine ⟨rE, hrE, hcoord, fun m => ?_⟩
  let D := Real.sqrt (Fintype.card Component)
  refine ⟨D * B m, mul_nonneg (Real.sqrt_nonneg _) (hB m), ?_⟩
  filter_upwards [eventually_mem_set.mpr hU, hrem m] with b hb hbound
  have hx := x_sub (hf.1 b hb m) (x_smul (b ^ 2) (hrE m))
  refine ⟨hreg b hb, hx, (xNorm_le_coordinates hx).trans ?_⟩
  rw [coordinates_sub (hf.1 b hb m) (x_smul (b ^ 2) (hrE m)), coordinates_smul _ (hrE m),
    hcoord m]
  exact (mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg _)).trans_eq (by ring)

end QG.Scalar.Fields
