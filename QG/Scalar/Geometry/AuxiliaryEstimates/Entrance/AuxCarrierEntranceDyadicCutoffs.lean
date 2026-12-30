import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceCutoff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Uniform dyadic cutoffs on spatial balls of fixed radii. -/

noncomputable section
open Filter Metric Set QG.ScalarModel QG.Geometry
open scoped Topology ContDiff RealInnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem exists_transition_derivative_bounds :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ,
      ‖deriv Real.smoothTransition t‖ ≤ K ∧
        ‖deriv (deriv Real.smoothTransition) t‖ ≤ K := by
  have hS : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hS₁ : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
    contDiff_infty_iff_deriv.mp hS |>.2
  have h₁ := hS.continuous_deriv (by simp)
  have h₂ := hS₁.continuous_deriv (by simp)
  obtain ⟨M₁,b₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) h₁.continuousOn
  obtain ⟨M₂,b₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) h₂.continuousOn
  let K := 1 + max 0 M₁ + max 0 M₂
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · have hh₁ : M₁ ≤ K := by dsimp [K]; linarith [le_max_right 0 M₁, le_max_left 0 M₂]
    have hh₂ : M₂ ≤ K := by dsimp [K]; linarith [le_max_right 0 M₂, le_max_left 0 M₁]
    exact ⟨(b₁ t ht).trans hh₁, (b₂ t ht).trans hh₂⟩
  · have eventually_constant (z : ℝ) (h : Real.smoothTransition =ᶠ[𝓝 t] fun _ => z) :
        ‖deriv Real.smoothTransition t‖ ≤ K ∧ ‖deriv (deriv Real.smoothTransition) t‖ ≤ K := by
      have hzero : deriv Real.smoothTransition =ᶠ[𝓝 t] 0 := by
        filter_upwards [h.deriv] with p hp
        rw [hp, deriv_const]
        rfl
      have hd := hzero.eq_of_nhds
      have hdd := hzero.deriv_eq
      rw [hd, hdd]
      simp only [Pi.zero_apply, deriv_zero, norm_zero, and_self]
      exact hK.le
    simp only [mem_Icc, not_and_or, not_le] at ht
    rcases ht with ht | ht
    · exact eventually_constant 0 ((eventually_lt_nhds ht).mono fun _ hz =>
        Real.smoothTransition.zero_of_nonpos hz.le)
    · exact eventually_constant 1 ((eventually_gt_nhds ht).mono fun _ hz =>
        Real.smoothTransition.one_of_one_le hz.le)

private def cutoffRadiusSq (n : ℕ) : ℝ := 1 / 16 - (3 / 64) * (1 / 2 : ℝ) ^ n
private def cutoffWidth (n : ℕ) : ℝ := (3 / 256) * (1 / 2 : ℝ) ^ n
private def cutoffOuterSq (n : ℕ) : ℝ := cutoffRadiusSq n + cutoffWidth n

private theorem cutoffWidth_pos (n : ℕ) : 0 < cutoffWidth n := by unfold cutoffWidth; positivity

private theorem cutoffRadiusSq_nonneg (n : ℕ) : 0 ≤ cutoffRadiusSq n := by
  have h : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  dsimp [cutoffRadiusSq]
  linarith

private theorem cutoffOuterSq_lt (n : ℕ) : cutoffOuterSq n < cutoffRadiusSq (n+1) := by
  simp only [cutoffOuterSq, cutoffRadiusSq, cutoffWidth, pow_succ]
  nlinarith [(pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n)]

private theorem cutoffOuterSq_le (n : ℕ) : cutoffOuterSq n ≤ 1 / 16 := by
  simp only [cutoffOuterSq, cutoffRadiusSq, cutoffWidth]
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]

private def cutoffQuadratic (z : Space3) (n : ℕ) : Function3 :=
  fun x => (cutoffOuterSq n - ‖x - z‖ ^ 2) / cutoffWidth n

/-- The support of the (n)-th cutoff lies in the plateau of the next.
The outer radius is at most (1/4). The plateau of the first cutoff
contains the open ball of radius (1/8). -/
def entranceBallCutoff (z : Space3) (n : ℕ) : Function3 :=
  Real.smoothTransition ∘ cutoffQuadratic z n

private theorem cutoffQuadratic_smooth (z : Space3) (n : ℕ) : ContDiff ℝ ∞ (cutoffQuadratic z n) :=
  (contDiff_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))).div_const _

theorem entranceBallCutoff_smooth (z : Space3) (n : ℕ) : ContDiff ℝ ∞ (entranceBallCutoff z n) :=
  Real.smoothTransition.contDiff.comp (cutoffQuadratic_smooth z n)

theorem entranceBallCutoff_nonneg (z : Space3) (n : ℕ) (x : Space3) :
    0 ≤ entranceBallCutoff z n x := Real.smoothTransition.nonneg _

theorem entranceBallCutoff_le_one (z : Space3) (n : ℕ) (x : Space3) :
    entranceBallCutoff z n x ≤ 1 := Real.smoothTransition.le_one _

private theorem entranceBallCutoff_support (z : Space3) (n : ℕ) :
    tsupport (entranceBallCutoff z n) ⊆ {x | ‖x-z‖ ^ 2 ≤ cutoffOuterSq n} := by
  apply closure_minimal _ (isClosed_le ((continuous_id.sub continuous_const).norm.pow _) continuous_const)
  intro x hx
  change ‖x-z‖ ^ 2 ≤ cutoffOuterSq n
  by_contra! h
  have hz : entranceBallCutoff z n x = 0 := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (cutoffWidth_pos n).le)
  exact hx hz

theorem entranceBallCutoff_support_subset (z : Space3) (n : ℕ) :
    tsupport (entranceBallCutoff z n) ⊆ closedBall z (1 / 4) := by
  intro x hx
  rw [mem_closedBall, dist_eq_norm]
  have hb := (entranceBallCutoff_support z n hx).trans (cutoffOuterSq_le n)
  nlinarith [norm_nonneg (x-z)]

theorem entranceBallCutoff_compact (z : Space3) (n : ℕ) :
    HasCompactSupport (entranceBallCutoff z n) :=
  (isCompact_closedBall z (1 / 4)).of_isClosed_subset (isClosed_tsupport _)
    (entranceBallCutoff_support_subset z n)

private theorem entranceBallCutoff_one (z : Space3) (n : ℕ) {x : Space3}
    (hx : ‖x-z‖ ^ 2 ≤ cutoffRadiusSq n) : entranceBallCutoff z n x = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (cutoffWidth_pos n)).mpr (by
    change 1 * cutoffWidth n ≤ cutoffOuterSq n - ‖x-z‖ ^ 2
    dsimp [cutoffOuterSq]
    linarith))

theorem entranceBallCutoff_eventually_one (z : Space3) (n : ℕ) {x : Space3}
    (hx : x ∈ tsupport (entranceBallCutoff z n)) :
    entranceBallCutoff z (n+1) =ᶠ[𝓝 x] 1 := by
  have hx' := (entranceBallCutoff_support z n hx).trans_lt (cutoffOuterSq_lt n)
  have hopen : IsOpen {x : Space3 | ‖x-z‖ ^ 2 < cutoffRadiusSq (n+1)} :=
    isOpen_lt ((continuous_id.sub continuous_const).norm.pow _) continuous_const
  filter_upwards [hopen.mem_nhds hx'] with y hy
  exact entranceBallCutoff_one z (n+1) (le_of_lt hy)

theorem entranceBallCutoff_zero_eq_one (z : Space3) {x : Space3} (hx : x ∈ ball z (1 / 8)) :
    entranceBallCutoff z 0 x = 1 := by
  rw [mem_ball, dist_eq_norm] at hx
  apply entranceBallCutoff_one
  norm_num [cutoffRadiusSq]
  nlinarith [norm_nonneg (x-z)]

private theorem cutoffWidth_inv (n : ℕ) : (cutoffWidth n)⁻¹ = (256 / 3) * (2 : ℝ) ^ n := by
  rw [cutoffWidth, mul_inv, ← inv_pow]
  norm_num

private theorem cutoffQuadratic_partialD (z : Space3) (n : ℕ) (k : Axis) :
    partialD (cutoffQuadratic z n) k =
      fun x => (-2 / cutoffWidth n) * inner ℝ (x-z) (axis k) := by
  funext x
  have hi : HasFDerivAt (fun y : Space3 => y-z) (ContinuousLinearMap.id ℝ Space3) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).sub_const z
  have he := ((hi.norm_sq.const_sub (cutoffOuterSq n)).const_smul (cutoffWidth n)⁻¹).fderiv
  change fderiv ℝ (cutoffQuadratic z n) x (axis k) = _
  rw [show cutoffQuadratic z n = (cutoffWidth n)⁻¹ • (fun y => cutoffOuterSq n - ‖y-z‖ ^ 2) by
    funext y; simp only [cutoffQuadratic, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul], he]
  simp [innerSL_apply_apply, div_eq_mul_inv, inner_sub_left]
  ring

private theorem cutoffQuadratic_partialD₂ (z : Space3) (n : ℕ) (i k : Axis) (x : Space3) :
    partialD (partialD (cutoffQuadratic z n) k) i x =
      (-2 / cutoffWidth n) * inner ℝ (axis i) (axis k) := by
  rw [cutoffQuadratic_partialD, partialD_scale]
  change (-2 / cutoffWidth n) * partialD (fun y => inner ℝ (y-z) (axis k)) i x =
    (-2 / cutoffWidth n) * inner ℝ (axis i) (axis k)
  congr 1
  have hi : HasFDerivAt (fun y : Space3 => y-z) (ContinuousLinearMap.id ℝ Space3) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).sub_const z
  have he := ((innerSL ℝ (axis k)).hasFDerivAt.comp x hi).fderiv
  have hx : (fun y : Space3 => inner ℝ (y-z) (axis k)) = (innerSL ℝ (axis k)) ∘ (fun y => y-z) := by
    funext y
    exact real_inner_comm _ _
  change fderiv ℝ (fun y => inner ℝ (y-z) (axis k)) x (axis i) = _
  rw [hx, he]
  simp [innerSL_apply_apply, real_inner_comm]

private theorem cutoff_partialD_comp {f : ℝ → ℝ} {g : Function3} (hg : ContDiff ℝ 1 g)
    (hf : ContDiff ℝ 1 f) (i : Axis) :
    partialD (f ∘ g) i = fun x => deriv f (g x) * partialD g i x := by
  funext x
  exact congrArg (fun L : Space3 →L[ℝ] ℝ => L (axis i))
    ((hf.differentiable one_ne_zero (g x)).hasDerivAt.comp_hasFDerivAt x
      (hg.differentiable one_ne_zero x).hasFDerivAt).fderiv

private theorem cutoff_partialD_comp₂ {f : ℝ → ℝ} {g : Function3} (hg : ContDiff ℝ 2 g)
    (hf : ContDiff ℝ 2 f) (i k : Axis) (x : Space3) :
    partialD (partialD (f ∘ g) k) i x =
      deriv f (g x) * partialD (partialD g k) i x +
        partialD g k x * (deriv (deriv f) (g x) * partialD g i x) := by
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by decide)
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by decide)
  have hd : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2
  rw [cutoff_partialD_comp hg₁ hf₁]
  have h : (fun y => deriv f (g y) * partialD g k y) = fun y => ((deriv f) ∘ g) y * partialD g k y := rfl
  rw [h, partialD_mul ((hd.comp hg₁).differentiable one_ne_zero x)
    ((partialD_smooth (m := 1) hg k).differentiable one_ne_zero x), cutoff_partialD_comp hg₁ hd]
  rfl

/-- The dyadic spacings cost (2^n) and (4^n) on one and two
Cartesian derivatives, independently of the ball centre. -/
theorem exists_entranceBallCutoff_derivative_bounds :
    ∃ B₁ B₂ : ℝ, 0 < B₁ ∧ 0 < B₂ ∧ ∀ z n x (i k : Axis),
      ‖partialD (entranceBallCutoff z n) i x‖ ≤ B₁ * (2 : ℝ) ^ n ∧
      ‖partialD (partialD (entranceBallCutoff z n) k) i x‖ ≤ B₂ * (4 : ℝ) ^ n := by
  obtain ⟨K,hK,bK⟩ := exists_transition_derivative_bounds
  let B := 2 * (256 / 3 : ℝ)
  have hB : 0 < B := by dsimp [B]; norm_num
  refine ⟨K * B, K * (B + B ^ 2), by positivity, by positivity, fun z n x i k => ?_⟩
  have hS : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  by_cases hx : x ∈ tsupport (entranceBallCutoff z n)
  · have hxB := entranceBallCutoff_support_subset z n hx
    rw [mem_closedBall, dist_eq_norm] at hxB
    have hAxis (j : Axis) : ‖axis j‖ = 1 := by simp [axis, PiLp.norm_single]
    have hC : ‖-2 / cutoffWidth n‖ = B * (2 : ℝ) ^ n := by
      rw [Real.norm_eq_abs, div_eq_mul_inv, cutoffWidth_inv, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (256 / 3 : ℝ) * (2 : ℝ) ^ n)]
      norm_num [B, ← mul_assoc]
    have hq₁ (j : Axis) : ‖partialD (cutoffQuadratic z n) j x‖ ≤ B * (2 : ℝ) ^ n := by
      rw [cutoffQuadratic_partialD, norm_mul, hC]
      exact mul_le_of_le_one_right (by positivity) (by
        rw [Real.norm_eq_abs]
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [hAxis, mul_one]
        linarith)
    have hq₂ : ‖partialD (partialD (cutoffQuadratic z n) k) i x‖ ≤ B * (2 : ℝ) ^ n := by
      rw [cutoffQuadratic_partialD₂, norm_mul, hC]
      exact mul_le_of_le_one_right (by positivity) (by
        rw [Real.norm_eq_abs]
        simpa only [hAxis, mul_one] using abs_real_inner_le_norm (axis i) (axis k))
    have hPow : (2 : ℝ) ^ n ≤ (4 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hg := cutoffQuadratic_smooth z n
    unfold entranceBallCutoff
    constructor
    · rw [cutoff_partialD_comp (hg.of_le (by simp)) (hS.of_le (by simp)), norm_mul, mul_assoc]
      exact mul_le_mul (bK _).1 (hq₁ i) (norm_nonneg _) hK.le
    · rw [cutoff_partialD_comp₂ (hg.of_le (by simp)) (hS.of_le (by simp))]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul]
      calc
        _ ≤ K * (B * (2 : ℝ) ^ n) + (B * (2 : ℝ) ^ n) * (K * (B * (2 : ℝ) ^ n)) :=
          add_le_add (mul_le_mul (bK _).1 hq₂ (norm_nonneg _) hK.le)
            (mul_le_mul (hq₁ k) (mul_le_mul (bK _).2 (hq₁ i) (norm_nonneg _) hK.le)
              (by positivity) (by positivity))
        _ ≤ K * (B * (4 : ℝ) ^ n) + K * B ^ 2 * (4 : ℝ) ^ n := by
          refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPow hB.le) hK.le) ?_
          rw [show (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
          ring_nf
          exact le_rfl
        _ = _ := by ring
  · have hdz (j : Axis) : partialD (entranceBallCutoff z n) j x = 0 := by
      rw [partialD, fderiv_of_notMem_tsupport ℝ hx, zero_apply]
    have hdd : partialD (partialD (entranceBallCutoff z n) k) i x = 0 := by
      have hs : tsupport (partialD (entranceBallCutoff z n) k) ⊆ tsupport (entranceBallCutoff z n) :=
        tsupport_fderiv_apply_subset ℝ (axis k)
      rw [partialD, fderiv_of_notMem_tsupport ℝ (fun ha => hx (hs ha)), zero_apply]
    rw [hdz, hdd, norm_zero]
    exact ⟨by positivity, by positivity⟩

end QG.Scalar.Geometry.AuxiliaryPrice
