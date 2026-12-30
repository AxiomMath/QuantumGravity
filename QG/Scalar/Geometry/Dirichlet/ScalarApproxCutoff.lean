import QG.Scalar.Geometry.Dirichlet.AuxSobolev
import QG.Geometry.Constraints.CutoffApproximation

/-! Cutoff approximation in the homogeneous strong scalar norm. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry

private theorem spatial_sub {f g : Function3} (hf : ∀ m : ℕ, ContDiff ℝ m f)
    (hg : ∀ m : ℕ, ContDiff ℝ m g) (a : List Axis) :
    spatialDerivative (f - g) a = spatialDerivative f a - spatialDerivative g a := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    change partialD (spatialDerivative (f - g) a) i = _
    rw [ih]
    funext x
    have hF := (spatial_smooth hf a 1).differentiable one_ne_zero x
    have hG := (spatial_smooth hg a 1).differentiable one_ne_zero x
    change fderiv ℝ (spatialDerivative f a - spatialDerivative g a) x (axis i) = _
    rw [fderiv_sub hF hG]
    rfl

private def cutoffDefect (n : ℕ) : Function3 := 1 - (sobolevCutoff n : Function3)

private theorem cutoffDefect_smooth (n m : ℕ) : ContDiff ℝ m (cutoffDefect n) :=
  contDiff_const.sub (sobolevCutoff n).contDiff

private theorem cutoffDefect_dilate (n : ℕ) :
    cutoffDefect n = fun x => cutoffDefect 0 ((sobolevRadius n)⁻¹ • x) := by
  funext x
  simp only [cutoffDefect, Pi.sub_apply, Pi.one_apply, congrFun (sobolevCutoff_dilate n) x]

private theorem cutoffDefect_derivative_compact (n : ℕ) (b : List Axis) (hb : b ≠ []) :
    HasCompactSupport (spatialDerivative (cutoffDefect n) b) := by
  induction b with
  | nil => exact False.elim (hb rfl)
  | cons i b ih =>
    change HasCompactSupport (partialD (spatialDerivative (cutoffDefect n) b) i)
    cases b with
    | nil =>
      change HasCompactSupport (partialD (cutoffDefect n) i)
      have he : partialD (cutoffDefect n) i = -partialD (sobolevCutoff n) i := by
        funext x
        change fderiv ℝ (fun y => 1 - sobolevCutoff n y) x (axis i) = _
        rw [fderiv_const_sub]
        rfl
      rw [he]
      exact ((sobolevCutoff n).hasCompactSupport.fderiv_apply ℝ (axis i)).neg
    | cons j b => exact (ih (by simp)).fderiv_apply ℝ (axis i)

private theorem cutoffDefect_derivative_zero {n : ℕ} {x : Space3}
    (hx : x ∈ ball 0 (sobolevRadius n)) (b : List Axis) :
    spatialDerivative (cutoffDefect n) b x = 0 := by
  have he : cutoffDefect n =ᶠ[𝓝 x] 0 := by
    filter_upwards [(sobolevCutoff n).eventuallyEq_one_of_mem_ball hx] with y hy
    simp [cutoffDefect, show sobolevCutoff n y = 1 from hy]
  simpa only [spatialDerivative_zero, Pi.zero_apply] using (spatial_congr_nhds he b).eq_of_nhds

private theorem inv_sobolevRadius_bounds (n : ℕ) : 0 ≤ (sobolevRadius n)⁻¹ ∧
    (sobolevRadius n)⁻¹ ≤ 1 := by
  refine ⟨inv_nonneg.mpr (sobolevRadius_pos n).le, inv_le_one_of_one_le₀ ?_⟩
  unfold sobolevRadius
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem cutoffDefect_derivative_uniform (b : List Axis) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) x, ‖spatialDerivative (cutoffDefect n) b x‖ ≤ C := by
  by_cases hb : b = []
  · subst b
    refine ⟨1, zero_le_one, fun n x => ?_⟩
    change ‖1 - sobolevCutoff n x‖ ≤ 1
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (sobolevCutoff n).le_one)]
    exact sub_le_self _ ((sobolevCutoff n).nonneg' x)
  · obtain ⟨C, hC⟩ := (cutoffDefect_derivative_compact 0 b hb).exists_bound_of_continuous
      (spatial_smooth (cutoffDefect_smooth 0) b 0).continuous
    refine ⟨C, (norm_nonneg _).trans (hC 0), fun n x => ?_⟩
    obtain ⟨hr₀, hr₁⟩ := inv_sobolevRadius_bounds n
    rw [cutoffDefect_dilate n, spatial_dilate, norm_mul, Real.norm_of_nonneg (pow_nonneg hr₀ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr₀ hr₁)).trans (hC _)

private theorem cutoffDefect_derivative_l3 (b : List Axis) (hb : b ≠ []) (n : ℕ) :
    lpNorm (spatialDerivative (cutoffDefect n) b) 3 volume ≤
      lpNorm (spatialDerivative (cutoffDefect 0) b) 3 volume := by
  let R := sobolevRadius n
  let D := spatialDerivative (cutoffDefect 0) b
  let g : Function3 := fun x => R⁻¹ * D (R⁻¹ • x)
  have hR : 0 < R := sobolevRadius_pos n
  have hS : Continuous (fun x : Space3 => R⁻¹ • x) := continuous_const_smul (T := Space3) R⁻¹
  have hgcont : Continuous g := (continuous_const.mul
    ((spatial_smooth (cutoffDefect_smooth 0) b 0).continuous.comp hS))
  have hgcompact : HasCompactSupport g := by
    change HasCompactSupport ((fun _ : Space3 => R⁻¹) * fun x => D (R⁻¹ • x))
    exact ((cutoffDefect_derivative_compact 0 b hb).comp_smul (inv_ne_zero hR.ne')).mul_left
  have hg : MemLp g 3 volume := hgcont.memLp_of_hasCompactSupport hgcompact
  have hDcont : Continuous D := (spatial_smooth (cutoffDefect_smooth 0) b 0).continuous
  have hle : lpNorm (spatialDerivative (cutoffDefect n) b) 3 volume ≤ lpNorm g 3 volume := by
    rw [← lpNorm_norm hg.aestronglyMeasurable 3]
    apply lpNorm_mono_real hg.norm
    intro x
    obtain ⟨hr₀, hr₁⟩ : 0 ≤ R⁻¹ ∧ R⁻¹ ≤ 1 := inv_sobolevRadius_bounds n
    have hb₁ : 1 ≤ b.length := Nat.one_le_iff_ne_zero.mpr (by simpa using hb)
    rw [cutoffDefect_dilate n, spatial_dilate]
    change ‖R⁻¹ ^ b.length * D (R⁻¹ • x)‖ ≤ ‖R⁻¹ * D (R⁻¹ • x)‖
    simp only [norm_mul, Real.norm_of_nonneg hr₀, Real.norm_of_nonneg (pow_nonneg hr₀ _)]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one hr₀ hr₁ hb₁).trans_eq (pow_one _))
      (norm_nonneg _)
  refine hle.trans_eq ?_
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hgcont.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hDcont.aestronglyMeasurable]
  simp only [g, ENNReal.toReal_ofNat, Real.rpow_ofNat, norm_mul,
    Real.norm_of_nonneg (inv_nonneg.mpr hR.le), mul_pow, integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun x => ‖D x‖ ^ (3 : ℕ))
    hR.le, finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ hR.ne', one_pow, one_mul]

private theorem sobolevTail_l2_tendsto {f : Function3} (hf : MemLp f 2 volume) :
    Tendsto (fun n => lpNorm (sobolevTail n f) 2 volume) atTop (𝓝 0) := by
  let F : Function3 := fun x => ‖f x‖ ^ (2 : ℕ)
  have hF : Integrable F := by
    simpa only [F, ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      hf.integrable_norm_rpow (by norm_num) (by norm_num)
  have he (n : ℕ) : (fun x => ‖sobolevTail n f x‖ ^ (2 : ℕ)) =
      (ball 0 (sobolevRadius n))ᶜ.indicator F := by
    funext x
    by_cases hx : x ∈ (ball (0 : Space3) (sobolevRadius n))ᶜ <;> simp [sobolevTail, F, hx]
  have hball : Tendsto (fun n => ∫ x in ball 0 (sobolevRadius n), F x) atTop (𝓝 (∫ x, F x)) :=
    (ball_integral_limit hF).comp sobolevRadius_tendsto
  have htail : Tendsto (fun n => ∫ x, ‖sobolevTail n f x‖ ^ (2 : ℕ)) atTop (𝓝 0) := by
    simp_rw [he, integral_indicator measurableSet_ball.compl, setIntegral_compl measurableSet_ball hF]
    simpa only [sub_self] using (tendsto_const_nhds (x := ∫ x, F x)).sub hball
  have hp := (Real.continuousAt_rpow_const 0 (2 : ℝ)⁻¹ (Or.inr (by norm_num))).tendsto.comp htail
  have hl (n : ℕ) := lpNorm_eq_integral_norm_rpow_toReal (p := 2) (by norm_num) (by norm_num)
    (hf.aestronglyMeasurable.indicator measurableSet_ball.compl :
      AEStronglyMeasurable (sobolevTail n f) volume)
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at hl
  have hp' : Tendsto (fun n => (∫ x, ‖sobolevTail n f x‖ ^ (2 : ℕ)) ^ (2 : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (2 : ℝ)⁻¹ ≠ 0)] using hp
  exact hp'.congr' (Eventually.of_forall fun n => (hl n).symm)

private theorem cutoffDefect_mul_tail (f : Function3) (n : ℕ) (b : List Axis) :
    f * spatialDerivative (cutoffDefect n) b =
      sobolevTail n f * spatialDerivative (cutoffDefect n) b := by
  funext x
  by_cases hx : x ∈ ball (0 : Space3) (sobolevRadius n)
  · simp [cutoffDefect_derivative_zero hx b]
  · simp [sobolevTail, hx]

private theorem cutoffDefect_mul_l2 {f : Function3} (hf : MemLp f 2 volume) (b : List Axis) :
    (∀ n, MemLp (f * spatialDerivative (cutoffDefect n) b) 2 volume) ∧
    Tendsto (fun n => lpNorm (f * spatialDerivative (cutoffDefect n) b) 2 volume) atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := cutoffDefect_derivative_uniform b
  have hm (n : ℕ) : MemLp (sobolevTail n f) 2 volume :=
    hf.indicator measurableSet_ball.compl.nullMeasurableSet
  let g (n : ℕ) : Function3 := C • fun x => ‖sobolevTail n f x‖
  have hg (n : ℕ) : MemLp (g n) 2 volume := (hm n).norm.const_smul C
  have hdom (n : ℕ) (x : Space3) :
      ‖(f * spatialDerivative (cutoffDefect n) b) x‖ ≤ g n x := by
    rw [cutoffDefect_mul_tail f n b, Pi.mul_apply, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hb n x) (norm_nonneg _)).trans_eq (mul_comm _ _)
  constructor
  · intro n
    apply (hg n).mono'
    · exact hf.aestronglyMeasurable.mul
        (spatial_smooth (cutoffDefect_smooth n) b 0).continuous.aestronglyMeasurable
    · exact Eventually.of_forall (hdom n)
  · have hT := (sobolevTail_l2_tendsto hf).const_mul C
    simp only [mul_zero] at hT
    refine squeeze_zero (fun _ => lpNorm_nonneg) (fun n => ?_) hT
    simpa only [g, lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hC,
      lpNorm_norm (hm n).aestronglyMeasurable] using lpNorm_mono_real (hg n) (hdom n)

private theorem cutoffDefect_mul_l6 {f : Function3} (hf : MemLp f 6 volume) (b : List Axis)
    (hb : b ≠ []) :
    (∀ n, MemLp (f * spatialDerivative (cutoffDefect n) b) 2 volume) ∧
    Tendsto (fun n => lpNorm (f * spatialDerivative (cutoffDefect n) b) 2 volume) atTop (𝓝 0) := by
  let : ENNReal.HolderTriple 6 3 2 := by
    have h : Real.HolderTriple 6 3 2 := by rw [Real.holderTriple_iff]; norm_num
    simpa using h.ennrealOfReal
  have hD (n : ℕ) : MemLp (spatialDerivative (cutoffDefect n) b) 3 volume :=
    (spatial_smooth (cutoffDefect_smooth n) b 0).continuous.memLp_of_hasCompactSupport
      (cutoffDefect_derivative_compact n b hb)
  refine ⟨fun n => hf.mul (hD n), ?_⟩
  have hT := (sobolevTail_l6_tendsto hf).mul_const (lpNorm (spatialDerivative (cutoffDefect 0) b) 3 volume)
  simp only [zero_mul] at hT
  refine squeeze_zero (fun _ => lpNorm_nonneg) (fun n => ?_) hT
  rw [cutoffDefect_mul_tail f n b]
  exact (spatial_lpNorm_mul (hf.indicator measurableSet_ball.compl.nullMeasurableSet) (hD n)).trans
    (mul_le_mul_of_nonneg_left (cutoffDefect_derivative_l3 b hb n) lpNorm_nonneg)

private def scalarCutoffTest (f : Function3) (hf : ∀ m : ℕ, ContDiff ℝ m f) (n : ℕ) : Test :=
  ((sobolevCutoff n).hasCompactSupport.mul_left).toSchwartzMap
    ((contDiff_infty.mpr hf).mul (sobolevCutoff n).contDiff)

private theorem exists_cutoff_of_memLp (s : ℕ) (f : Function3) (hf : ∀ m : ℕ, ContDiff ℝ m f)
    (hbase : MemLp f 2 volume ∨ MemLp f 6 volume)
    (h2 : ∀ a : List Axis, 0 < a.length → a.length ≤ s → MemLp (spatialDerivative f a) 2 volume) :
    ∃ g : ℕ → Test, (∀ a : List Axis, (0 < a.length ∨ MemLp f 2 volume) → a.length ≤ s →
      Tendsto (fun n => lpNorm (spatialDerivative f a - spatialDerivative (g n) a) 2 volume)
        atTop (𝓝 0)) ∧
      ∀ x : Space3, ∀ᶠ n in atTop, (⇑(g n)) =ᶠ[𝓝 x] f := by
  let g := scalarCutoffTest f hf
  refine ⟨g, ?_, ?_⟩
  · intro a ha₀ ha₃
    let l := productLists a
    let term (n : ℕ) (j : Fin l.length) :=
      spatialDerivative f l[j].1 * spatialDerivative (cutoffDefect n) l[j].2
    have ht (j : Fin l.length) : (∀ n, MemLp (term n j) 2 volume) ∧
        Tendsto (fun n => lpNorm (term n j) 2 volume) atTop (𝓝 0) := by
      obtain ⟨hleft, _, hlen⟩ := productLists_spec (a := a) (p := l[j]) (List.getElem_mem j.isLt)
      by_cases h : l[j].1 = []
      · by_cases h₂ : MemLp f 2 volume
        · simpa only [term, h, spatialDerivative, List.foldr_nil] using cutoffDefect_mul_l2 h₂ l[j].2
        have h₀ := ha₀.resolve_right h₂
        have hr : l[j].2 ≠ [] := by
          intro hr
          rw [h, hr] at hlen
          simp at hlen
          omega
        simpa only [term, h, spatialDerivative, List.foldr_nil] using
          cutoffDefect_mul_l6 (hbase.resolve_left h₂) l[j].2 hr
      · exact cutoffDefect_mul_l2 (h2 l[j].1
          (List.length_pos_of_ne_nil h) (hleft.length_le.trans ha₃)) l[j].2
    have hsum : Tendsto (fun n => ∑ j : Fin l.length, lpNorm (term n j) 2 volume) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => (ht j).2)
    refine squeeze_zero (fun _ => lpNorm_nonneg) (fun n => ?_) hsum
    have he : f - (g n : Function3) = f * cutoffDefect n := by
      funext x
      change f x - f x * sobolevCutoff n x = f x * (1 - sobolevCutoff n x)
      rw [mul_sub, mul_one]
    have hs : spatialDerivative f a - spatialDerivative (g n) a = ∑ j : Fin l.length, term n j := by
      rw [← spatial_sub hf (fun m => (g n).smooth m), he]
      change spatialDerivative (fun x => f x * cutoffDefect n x) a = _
      rw [spatial_product hf (cutoffDefect_smooth n)]
      funext x
      simp only [sum_map_eq_finset, Finset.sum_apply, term, l, Pi.mul_apply]
    rw [hs]
    exact lpNorm_sum_le (fun j _ => (ht j).1 n) (by norm_num)
  · intro x
    filter_upwards [eventually_in_sobolevBall x] with n hn
    filter_upwards [(sobolevCutoff n).eventuallyEq_one_of_mem_ball hn] with p hp
    change f p * sobolevCutoff n p = f p
    rw [show sobolevCutoff n p = 1 from hp, mul_one]

/-- Truncate only in position. Every ordered derivative of order one
through three converges in physical L². The tests equal the field near
each fixed point for all sufficiently large radii. -/
theorem exists_scalar_cutoff (f : Function3) (hf : ∀ m : ℕ, ContDiff ℝ m f)
    (h6 : MemLp f 6 volume)
    (h2 : ∀ a : List Axis, 0 < a.length → a.length ≤ 3 → MemLp (spatialDerivative f a) 2 volume) :
    ∃ g : ℕ → Test, (∀ a : List Axis, 0 < a.length → a.length ≤ 3 →
      Tendsto (fun n => lpNorm (spatialDerivative f a - spatialDerivative (g n) a) 2 volume)
        atTop (𝓝 0)) ∧
      ∀ x : Space3, ∀ᶠ n in atTop, (⇑(g n)) =ᶠ[𝓝 x] f := by
  obtain ⟨g, hg, hloc⟩ := exists_cutoff_of_memLp 3 f hf (Or.inr h6) h2
  exact ⟨g, fun a ha => hg a (Or.inl ha), hloc⟩

/-- For an L² field the same cutoff also converges in order zero. -/
theorem exists_l2_cutoff (s : ℕ) (f : Function3) (hf : ∀ m : ℕ, ContDiff ℝ m f)
    (h2 : ∀ a : List Axis, a.length ≤ s → MemLp (spatialDerivative f a) 2 volume) :
    ∃ g : ℕ → Test, (∀ a : List Axis, a.length ≤ s →
      Tendsto (fun n => lpNorm (spatialDerivative f a - spatialDerivative (g n) a) 2 volume)
        atTop (𝓝 0)) ∧
      ∀ x : Space3, ∀ᶠ n in atTop, (⇑(g n)) =ᶠ[𝓝 x] f := by
  have hb : MemLp f 2 volume := h2 [] (by simp)
  obtain ⟨g, hg, hloc⟩ := exists_cutoff_of_memLp s f hf (Or.inl hb) (fun a _ => h2 a)
  exact ⟨g, fun a => hg a (Or.inr hb), hloc⟩

end QG.Scalar.Geometry.Dirichlet
