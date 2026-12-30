import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedCutoffs
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.MeanValue

/-! The two positive lower edges of the ordered soft polynomial. -/

noncomputable section
open MeasureTheory Metric Set
open scoped ContDiff

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellRegion

/-- The momentum removed by the lower ramp, using the same real step as
the exterior taper. The two applications use powers one and two. -/
def trialLowerEdgeLoss (F : Profiles) (m : ℕ) (k : Space3) : ℝ :=
  1 - F.step ‖k‖ ^ m

private theorem trialLowerEdgeLoss_continuous (F : Profiles) (m : ℕ) :
    Continuous (trialLowerEdgeLoss F m) :=
  continuous_const.sub (((F.stepSmooth 0).continuous.comp continuous_norm).pow m)

private theorem trialLowerEdgeLoss_nonneg (F : Profiles) (m : ℕ) (k : Space3) :
    0 ≤ trialLowerEdgeLoss F m k := by
  change 0 ≤ 1 - (F.step ‖k‖)^m
  exact sub_nonneg.mpr (pow_le_one₀ (F.stepRange ‖k‖).1 (F.stepRange ‖k‖).2)

private theorem trialLowerEdgeLoss_zero (F : Profiles) (m : ℕ) {k : Space3}
    (hk : 2 ≤ ‖k‖) : trialLowerEdgeLoss F m k = 0 := by
  rw [trialLowerEdgeLoss, F.stepUpper _ hk, one_pow, sub_self]

private theorem trialLowerEdge_integrable (F : Profiles) (m : ℕ)
    {f : Space3 → ℝ} (hf : Continuous f) :
    Integrable (fun k => trialLowerEdgeLoss F m k * f k) := by
  apply ((trialLowerEdgeLoss_continuous F m).mul hf).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) 2)
  intro k hk
  rw [mem_closedBall_zero_iff]
  by_contra! h
  exact hk (show trialLowerEdgeLoss F m k * f k = 0 by
    rw [trialLowerEdgeLoss_zero F m h.le, zero_mul])

private theorem trialLowerEdge_odd (F : Profiles) (m : ℕ) (L : Space3 →L[ℝ] ℝ) :
    (∫ k, trialLowerEdgeLoss F m k * L k) = 0 := by
  let f : Space3 → ℝ := fun k => trialLowerEdgeLoss F m k * L k
  have h := Measure.integral_comp_smul volume f (-1)
  have hdim : Module.finrank ℝ Space3 = 3 := by simp [Space3]
  norm_num [hdim, neg_one_smul] at h
  have hneg (k : Space3) : f (-k) = -f k := by
    simp [f, trialLowerEdgeLoss]
  change (∫ k, f k) = 0
  rw [show (∫ k, f (-k)) = ∫ k, -f k from integral_congr_ae (ae_of_all _ hneg),
    integral_neg] at h
  linarith

/-- The deleted integral at the edge radius `s`, in the original
Cartesian momentum measure. -/
def trialLowerEdgeIntegral (F : Profiles) (m : ℕ) (g : Space3 → ℝ) (s : ℝ) : ℝ :=
  ∫ k, trialLowerEdgeLoss F m (s⁻¹ • k) * g k

private theorem trialLowerEdgeIntegral_scale (F : Profiles) (m : ℕ) (g : Space3 → ℝ)
    {s : ℝ} (hs : 0 < s) :
    trialLowerEdgeIntegral F m g s = s^3 * ∫ k, trialLowerEdgeLoss F m k * g (s • k) := by
  have hdim : Module.finrank ℝ Space3 = 3 := by simp [Space3]
  let f : Space3 → ℝ := fun k => trialLowerEdgeLoss F m k * g (s • k)
  have h := Measure.integral_comp_inv_smul_of_nonneg volume f hs.le
  change (∫ k : Space3, f (s⁻¹ • k)) = s ^ Module.finrank ℝ Space3 • ∫ k, f k at h
  simpa only [trialLowerEdgeIntegral, f, smul_smul, mul_inv_cancel₀ hs.ne', one_smul,
    hdim, smul_eq_mul] using h

private theorem trialLowerEdge_affine_error {g : Space3 → ℝ} (hg : ContDiff ℝ 2 g)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ K ≥ 0, ∀ x : Space3, ‖x‖ ≤ ρ →
      |g x - (g 0 + fderiv ℝ g 0 x)| ≤ K * ‖x‖^2 := by
  have hd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hD : ContDiff ℝ 1 (fderiv ℝ g) :=
    (contDiff_succ_iff_fderiv.mp hg).2.2
  have hdD : Differentiable ℝ (fderiv ℝ g) := hD.differentiable (by norm_num)
  have hCont := hD.continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space3) ρ).exists_bound_of_continuousOn
    hCont.continuousOn
  let K := max M 0
  have hK : 0 ≤ K := le_max_right _ _
  refine ⟨K, hK, fun x hx => ?_⟩
  let L : Space3 →L[ℝ] ℝ := fderiv ℝ g 0
  let R : Space3 → ℝ := fun z => g z - L z
  have hgrad (y : Space3) (hy : ‖y‖ ≤ ρ) :
      ‖fderiv ℝ g y - L‖ ≤ K * ‖y‖ := by
    simpa only [L, sub_zero] using
      (Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hdD z)
        (fun z hz => (hM z hz).trans (le_max_left _ _)) (convex_closedBall (0 : Space3) ρ)
        (mem_closedBall_self hρ.le) (mem_closedBall_zero_iff.mpr hy))
  have hR (y : Space3) : HasFDerivAt R (fderiv ℝ g y - L) y :=
    (hd y).hasFDerivAt.sub L.hasFDerivAt
  have hbound (y : Space3) (hy : y ∈ closedBall 0 ‖x‖) :
      ‖fderiv ℝ R y‖ ≤ K * ‖x‖ := by
    have hy' := mem_closedBall_zero_iff.mp hy
    rw [(hR y).fderiv]
    exact (hgrad y (hy'.trans hx)).trans (mul_le_mul_of_nonneg_left hy' hK)
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (fun y _ => (hR y).differentiableAt)
    hbound (convex_closedBall (0 : Space3) ‖x‖)
    (mem_closedBall_self (norm_nonneg x)) (mem_closedBall_zero_iff.mpr le_rfl)
  simpa only [R, L, map_zero, sub_zero, sub_sub, add_comm ((fderiv ℝ g 0) x), mul_assoc,
    pow_two, Real.norm_eq_abs] using h

/-- A common cubic coefficient and a uniform fifth-order remainder for
the two lower-edge deletions. The density has two continuous momentum
derivatives, and the bound uses their size on a fixed closed ball. -/
theorem exists_trialLowerEdge_cubic (F : Profiles) (m : ℕ) {g : Space3 → ℝ}
    (hg : ContDiff ℝ 2 g) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C ≥ 0, ∀ s ∈ Ioc (0 : ℝ) (ρ/2),
      |trialLowerEdgeIntegral F m g s - s^3 * (g 0 * ∫ k, trialLowerEdgeLoss F m k)| ≤ C*s^5 := by
  obtain ⟨K, hK, hrem⟩ := trialLowerEdge_affine_error hg hρ
  let χ := trialLowerEdgeLoss F m
  let L : Space3 →L[ℝ] ℝ := fderiv ℝ g 0
  let M := ∫ k, χ k * ‖k‖^2
  have hM : 0 ≤ M := integral_nonneg fun k => mul_nonneg (trialLowerEdgeLoss_nonneg F m k) (sq_nonneg _)
  refine ⟨K*M, mul_nonneg hK hM, ?_⟩
  intro s hs
  let R : Space3 → ℝ := fun k => g (s • k) - (g 0 + L (s • k))
  have hgS : Continuous (fun k : Space3 => g (s • k)) := hg.continuous.comp (continuous_const_smul s)
  have hL : Continuous (fun k : Space3 => L (s • k)) := L.continuous.comp (continuous_const_smul s)
  have iG := trialLowerEdge_integrable F m hgS
  have i0 := trialLowerEdge_integrable F m (continuous_const (y := g 0))
  have iL := trialLowerEdge_integrable F m hL
  have iM := trialLowerEdge_integrable F m (continuous_norm.pow 2)
  have hlinear : (∫ k, χ k * L (s • k)) = 0 := by
    simp_rw [map_smul, smul_eq_mul, mul_left_comm (χ _), integral_const_mul, χ,
      trialLowerEdge_odd, mul_zero]
  have hmean : (∫ k, χ k * R k) = (∫ k, χ k * g (s • k)) - g 0 * ∫ k, χ k := by
    simp only [R, mul_sub, mul_add]
    calc
      _ = (∫ k, χ k * g (s • k)) - ∫ k, χ k * g 0 + χ k * L (s • k) :=
        integral_sub iG (i0.add iL)
      _ = _ := by
        have ha : (∫ k, χ k * g 0 + χ k * L (s • k)) =
            (∫ k, χ k * g 0) + ∫ k, χ k * L (s • k) := integral_add i0 iL
        rw [ha, hlinear, add_zero]
        congr 1
        simp_rw [mul_comm (χ _), integral_const_mul]
  have hineq (k : Space3) : ‖χ k * R k‖ ≤ (K*s^2) * (χ k * ‖k‖^2) := by
    by_cases hk : 2 ≤ ‖k‖
    · simp [χ, trialLowerEdgeLoss_zero F m hk]
    have hs' : ‖s • k‖ ≤ ρ := by
      rw [norm_smul, Real.norm_of_nonneg hs.1.le]
      exact calc
        s * ‖k‖ ≤ s * 2 := mul_le_mul_of_nonneg_left (le_of_not_ge hk) hs.1.le
        _ ≤ ρ := by linarith [hs.2]
    have hχ : 0 ≤ χ k := trialLowerEdgeLoss_nonneg F m k
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hχ, Real.norm_eq_abs]
    calc
      χ k * |R k| ≤ χ k * (K * ‖s • k‖^2) := mul_le_mul_of_nonneg_left (hrem _ hs') hχ
      _ = (K*s^2) * (χ k * ‖k‖^2) := by
        rw [norm_smul, Real.norm_of_nonneg hs.1.le]
        ring
  have hb := norm_integral_le_of_norm_le ((iM.const_mul (K*s^2))) (ae_of_all _ hineq)
  rw [integral_const_mul, hmean, Real.norm_eq_abs] at hb
  rw [trialLowerEdgeIntegral_scale F m g hs.1, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hs.1.le 3)]
  calc
    _ ≤ s^3 * ((K*s^2) * M) := mul_le_mul_of_nonneg_left hb (pow_nonneg hs.1.le _)
    _ = _ := by ring

/-- The signed (1/7) correction cancels the two cubic edge losses
for the same smooth density. This applies to either step power used by
the ordered construction. -/
theorem exists_trialLowerEdge_signed_fifth (F : Profiles) (m : ℕ) {g : Space3 → ℝ}
    (hg : ContDiff ℝ 2 g) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C ≥ 0, ∀ s ∈ Ioc (0 : ℝ) (ρ/4),
      |trialLowerEdgeIntegral F m g s +
          (trialLowerEdgeIntegral F m g s - trialLowerEdgeIntegral F m g (2*s))/7| ≤ C*s^5 := by
  obtain ⟨C, hC, h⟩ := exists_trialLowerEdge_cubic F m hg hρ
  refine ⟨(40/7)*C, by positivity, ?_⟩
  intro s hs
  have hs' : s ∈ Ioc 0 (ρ/2) := ⟨hs.1, by linarith [hs.2]⟩
  have hs₂ : 2*s ∈ Ioc 0 (ρ/2) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let E : ℝ → ℝ := fun t => trialLowerEdgeIntegral F m g t -
    t^3 * (g 0 * ∫ k, trialLowerEdgeLoss F m k)
  have he : trialLowerEdgeIntegral F m g s +
      (trialLowerEdgeIntegral F m g s - trialLowerEdgeIntegral F m g (2*s))/7 =
        (8/7) * E s - (1/7) * E (2*s) := by
    dsimp only [E]
    ring
  rw [he]
  calc
    _ ≤ |(8/7) * E s| + |(1/7) * E (2*s)| := abs_sub _ _
    _ = (8/7) * |E s| + (1/7) * |E (2*s)| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : 0 < (8/7 : ℝ)),
        abs_of_pos (by norm_num : 0 < (1/7 : ℝ))]
    _ ≤ (8/7) * (C*s^5) + (1/7) * (C*(2*s)^5) :=
      add_le_add (mul_le_mul_of_nonneg_left (h s hs') (by norm_num))
        (mul_le_mul_of_nonneg_left (h (2*s) hs₂) (by norm_num))
    _ = _ := by ring

end QG.Scalar.Scattering
