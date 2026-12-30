import QG.Scalar.Measurements.Survey.Apparatus.PilotCubicVariation
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! The fixed annular coefficients have a uniform separated variation
budget on every aperture of diameter (O(w)). -/

noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel
open private unitRadial angularProjection angularProjection_smooth crossMatrix_smooth coordinate_smooth
  grazingRadius_smooth grazingRadius_pos unitRadial_smooth from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensor

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem smooth_budget_data (f : Space3 → ℝ) (hf : ContDiff ℝ ∞ f) (Z J : ℝ) :
    ∃ C ≥ 0, (∀ z ∈ Metric.closedBall (0 : Space3) Z, ‖f z‖ ≤ C) ∧
      ∀ z ∈ Metric.closedBall (0 : Space3) Z, ∀ x ∈ Metric.closedBall (0 : Space3) Z,
      ∀ w ≥ 0, ‖x - z‖ ≤ J * w → ‖f x - f z‖ ≤ C * w := by
  let H := Metric.closedBall (0 : Space3) Z
  obtain ⟨L, hL⟩ := hf.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : Space3) Z) (isCompact_closedBall _ _)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Space3) Z).bddAbove_image
    hf.continuous.norm.continuousOn
  let C := max 0 B + (L : ℝ) * max 0 J
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, fun z hz => ?_, ?_⟩
  · have hb := hB (mem_image_of_mem (fun x => ‖f x‖) hz)
    exact hb.trans ((le_max_right 0 B).trans (le_add_of_nonneg_right (by positivity)))
  · intro z hz x hx w hw hdist
    have hd := hL.dist_le_mul x hx z hz
    rw [dist_eq_norm, dist_eq_norm] at hd
    calc
      _ ≤ (L : ℝ) * ‖x - z‖ := hd
      _ ≤ (L : ℝ) * (J * w) := mul_le_mul_of_nonneg_left hdist L.coe_nonneg
      _ ≤ (L : ℝ) * (max 0 J * w) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) hw) L.coe_nonneg
      _ ≤ C * w := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (le_max_left _ _)) hw

private theorem smooth_linear_variation (f : Axis → Axis → Space3 → ℝ)
    (hf : ∀ i j, ContDiff ℝ ∞ (f i j)) (Z J V : ℝ) (hV : 0 ≤ V) :
    ∃ C ≥ 0, ∀ {I : Type} (μ : Measure Space3) (ξ : I → Space3)
      (z : Space3), z ∈ Metric.closedBall (0 : Space3) Z → ∀ {K w : ℝ}, 0 ≤ K → 0 ≤ w →
      (∀ p, ‖ξ p‖ ≤ V * K) → (∀ᵐ x ∂μ, x ∈ Metric.closedBall (0 : Space3) Z ∧ ‖x - z‖ ≤ J * w) →
      ∀ i, GrazingSeparatedBound μ (fun x p => ∑ j : Axis,
        ((f i j x - f i j z : ℝ) : ℂ) * (ξ p j : ℂ)) (C * K * w) := by
  classical
  choose A hA _ hDiff using fun i j => smooth_budget_data (f i j) (hf i j) Z J
  let C := (∑ i : Axis, ∑ j : Axis, A i j) * V
  refine ⟨C, mul_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hA i j) hV, ?_⟩
  intro I μ ξ z hz K w hK hw hξ hμ i
  have hSum : (∑ j : Axis, A i j) ≤ ∑ l : Axis, ∑ j : Axis, A l j :=
    Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun j _ => hA l j) (Finset.mem_univ i)
  refine ⟨Axis, inferInstance, fun j x => ((f i j x - f i j z : ℝ) : ℂ), fun j p => (ξ p j : ℂ),
    fun j => A i j * w, fun _ => V * K, fun j => mul_nonneg (hA i j) hw, fun _ => mul_nonneg hV hK,
    ?_, ?_, ?_, ae_of_all μ fun _ _ => rfl, ?_⟩
  · intro j
    exact (Complex.continuous_ofReal.comp ((hf i j).continuous.sub continuous_const)).aestronglyMeasurable
  · intro j
    filter_upwards [hμ] with x hx
    simpa only [Complex.norm_real] using hDiff i j z hz x hx.1 w hw hx.2
  · intro j p
    rw [Complex.norm_real]
    exact (PiLp.norm_apply_le (ξ p) j).trans (hξ p)
  · calc
      _ = ((∑ j : Axis, A i j) * V) * K * w := by
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSum hV) hK) hw

private theorem projection_eq (χ : ContDiffBump (0 : Space3)) {x : Space3} (hx : χ.rOut ≤ ‖x‖)
    (ξ : Space3) (i : Axis) :
    grazingAngularPart x ξ i = ∑ j : Axis, angularProjection χ i j x * ξ j := by
  have hUnit (j : Axis) : unitRadial χ x j = grazingUnitRadius x j := by
    simp [unitRadial, grazingRadius_eq_norm χ hx, grazingUnitRadius, div_eq_mul_inv, mul_comm]
  simp only [grazingAngularPart, grazingInner_coords, WithLp.ofLp_sub, Pi.sub_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, angularProjection, hUnit, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Uniform cubic whole-synthesis budget on the annulus with carrier
upper and upper angular margins. The fixed constants depend only on
the regularization, compact aperture bound and uniform geometry. -/
theorem grazingCubicVariation_budget
    (χ : ContDiffBump (0 : Space3)) (Z J V U : ℝ)
    (hZ : 0 ≤ Z) (hV : 0 ≤ V) (hU : 0 ≤ U) :
    ∃ C ≥ 0, ∀ {I : Type} (μ : Measure Space3) (ξ : I → Space3)
      (z : Space3), z ∈ Metric.closedBall (0 : Space3) Z → ∀ {K w : ℝ}, 0 ≤ K → 0 ≤ w →
      w + Real.sqrt w ≤ 1 → χ.rOut ≤ ‖z‖ →
      (∀ p, ‖ξ p‖ ≤ V * K) → (∀ p, ‖grazingAngularPart z (ξ p)‖ ≤ U * K * Real.sqrt w) →
      (∀ᵐ x ∂μ, x ∈ Metric.closedBall (0 : Space3) Z ∧ ‖x - z‖ ≤ J * w ∧ χ.rOut ≤ ‖x‖) →
      ∀ i j, GrazingSeparatedBound μ (fun x p => grazingCubicSymbol x (ξ p) i j - grazingCubicSymbol z (ξ p) i j)
        (C * (K ^ 3 * w) * Real.sqrt w) := by
  let aχ (i : Axis) (x : Space3) := (grazingRadius χ x)⁻¹ * unitRadial χ x i
  have haχ (i : Axis) : ContDiff ℝ ∞ (aχ i) :=
    ((grazingRadius_smooth χ).inv (fun x => (grazingRadius_pos χ x).ne')).mul (unitRadial_smooth χ i)
  have haEq (i : Axis) {x : Space3} (hx : χ.rOut ≤ ‖x‖) : aχ i x = ‖x‖⁻¹ * grazingUnitRadius x i := by
    simp [aχ, unitRadial, grazingRadius_eq_norm χ hx, grazingUnitRadius, div_eq_mul_inv, mul_comm]
  classical
  choose A hA hAz hAx using fun i => smooth_budget_data (aχ i) (haχ i) Z J
  obtain ⟨R, hR, Rv⟩ := smooth_linear_variation (fun _ (j : Axis) (x : Space3) => x j)
    (fun _ j => coordinate_smooth j) Z J V hV
  obtain ⟨G, hG, Gv⟩ := smooth_linear_variation (fun i j x => Null.crossMatrix x i j)
    crossMatrix_smooth Z J V hV
  obtain ⟨T, hT, Tv⟩ := smooth_linear_variation (angularProjection χ)
    (angularProjection_smooth χ) Z J V hV
  let M := 1 + (∑ i : Axis, A i) + R + G + T + Z * V + Z * U + U
  have hAs : 0 ≤ ∑ i : Axis, A i := Finset.sum_nonneg fun _ _ => hA _
  have hZV : 0 ≤ Z * V := mul_nonneg hZ hV
  have hZU : 0 ≤ Z * U := mul_nonneg hZ hU
  have hM : 1 ≤ M := by dsimp [M]; linarith
  refine ⟨32 * M ^ 4, by positivity, ?_⟩
  intro I μ ξ z hz K w hK hw small hzχ hξ hang hμ i j
  let ε := Real.sqrt w
  have hε : 0 ≤ ε := Real.sqrt_nonneg _
  have hε₁ : ε ≤ 1 := by change w + ε ≤ 1 at small; linarith
  have hwε : w ≤ ε := by
    rw [← Real.sq_sqrt hw, pow_two]
    exact mul_le_of_le_one_right hε hε₁
  have hμ' : ∀ᵐ x ∂μ, x ∈ Metric.closedBall (0 : Space3) Z ∧ ‖x - z‖ ≤ J * w :=
    hμ.mono fun _ hx => ⟨hx.1, hx.2.1⟩
  have hz' : z ≠ 0 := norm_pos_iff.mp (χ.rOut_pos.trans_le hzχ)
  have hzn : ‖z‖ ≤ Z := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  have hE (k : Axis) : A k ≤ M := by
    have ht := Finset.single_le_sum (fun k _ => hA k) (Finset.mem_univ k)
    dsimp only [M]
    linarith
  have a₀ (k : Axis) : GrazingSeparatedBound μ (fun _ (_ : I) =>
      ((‖z‖⁻¹ * grazingUnitRadius z k : ℝ) : ℂ)) M := by
    refine GrazingSeparatedBound.of_spectral _ (by linarith) (fun _ => ?_)
    rw [Complex.norm_real, ← haEq k hzχ]
    exact (hAz k z hz).trans (hE k)
  have da (k : Axis) : GrazingSeparatedBound μ (fun x (_ : I) =>
      ((‖x‖⁻¹ * grazingUnitRadius x k - ‖z‖⁻¹ * grazingUnitRadius z k : ℝ) : ℂ)) (M * w) := by
    refine ((GrazingSeparatedBound.of_spatial (I := I) (fun x => ((aχ k x - aχ k z : ℝ) : ℂ))
      (mul_nonneg (hA k) hw)
      (Complex.continuous_ofReal.comp ((haχ k).continuous.sub continuous_const)).aestronglyMeasurable
      ?_).mono (mul_le_mul_of_nonneg_right (hE k) hw)).congr ?_
    · filter_upwards [hμ] with x hx
      simpa only [Complex.norm_real] using hAx k z hz x hx.1 w hw hx.2.1
    · filter_upwards [hμ] with x hx
      simp only [haEq k hx.2.2, haEq k hzχ]
  have r₀ : GrazingSeparatedBound μ (fun _ p => (⟪z, ξ p⟫_ℝ : ℂ)) (M * K) := by
    apply GrazingSeparatedBound.of_spectral _ (by positivity)
    intro p
    rw [Complex.norm_real]
    exact (norm_inner_le_norm z (ξ p)).trans
      ((mul_le_mul hzn (hξ p) (norm_nonneg _) hZ).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) hK))
  have dr : GrazingSeparatedBound μ
      (fun x p => ((⟪x, ξ p⟫_ℝ - ⟪z, ξ p⟫_ℝ : ℝ) : ℂ)) (M * K * w) := by
    refine ((Rv μ ξ z hz hK hw hξ hμ' 0).mono
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) hK) hw)).congr ?_
    exact ae_of_all μ fun x => funext fun p => by
      simp_rw [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, ← Complex.ofReal_mul,
        ← Complex.ofReal_sum, ← grazingInner_coords]
  have dg (k : Axis) : GrazingSeparatedBound μ
      (fun x p => ((grazingCross x (ξ p) k - grazingCross z (ξ p) k : ℝ) : ℂ)) (G * K * w) := by
    refine (Gv μ ξ z hz hK hw hξ hμ' k).congr ?_
    exact ae_of_all μ fun x => funext fun p => by
      simp_rw [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, ← Complex.ofReal_mul,
        ← Complex.ofReal_sum, ← grazingCross_apply]
  have dt (k : Axis) : GrazingSeparatedBound μ
      (fun x p => ((grazingAngularPart x (ξ p) k - grazingAngularPart z (ξ p) k : ℝ) : ℂ)) (M * K * w) := by
    refine ((Tv μ ξ z hz hK hw hξ hμ' k).mono
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) hK) hw)).congr ?_
    filter_upwards [hμ] with x hx
    funext p
    simp_rw [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum, ← projection_eq χ hx.2.2, ← projection_eq χ hzχ]
  have t₀ (k : Axis) : GrazingSeparatedBound μ
      (fun _ p => (grazingAngularPart z (ξ p) k : ℂ)) (M * K * ε) := by
    apply GrazingSeparatedBound.of_spectral _ (by positivity)
    intro p
    rw [Complex.norm_real]
    exact (PiLp.norm_apply_le (grazingAngularPart z (ξ p)) k).trans
      ((hang p).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by dsimp only [M]; linarith) hK) hε))
  have g₀ (k : Axis) : GrazingSeparatedBound μ
      (fun _ p => (grazingCross z (ξ p) k : ℂ)) ((Z * U) * K * ε) := by
    apply GrazingSeparatedBound.of_spectral _ (by positivity)
    intro p
    rw [Complex.norm_real]
    have hgNorm : ‖grazingCross z (ξ p)‖ = ‖z‖ * ‖grazingAngularPart z (ξ p)‖ := by
      apply le_antisymm
      · apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
        rw [mul_pow, grazingCross_norm_sq_angular hz']
      · apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _)
        rw [mul_pow, grazingCross_norm_sq_angular hz']
    exact (PiLp.norm_apply_le (grazingCross z (ξ p)) k).trans
      ((hgNorm.trans_le (mul_le_mul hzn (hang p) (norm_nonneg _) hZ)).trans_eq (by ring))
  have g (k : Axis) : GrazingSeparatedBound μ (fun x p => (grazingCross x (ξ p) k : ℂ)) (M * K * ε) := by
    refine (((dg k).add (g₀ k)).congr (ae_of_all μ fun x => funext fun p => by simp)).mono ?_
    calc
      _ ≤ G * K * ε + Z * U * K * ε := add_le_add_left (mul_le_mul_of_nonneg_left hwε (by positivity)) _
      _ = (G + Z * U) * K * ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) hK) hε
  refine (grazingCubicVariation_of_factors ξ z hM hK hw hε hε₁ small
    (hμ.mono fun _ hx => norm_pos_iff.mp (χ.rOut_pos.trans_le hx.2.2)) hz'
    a₀ da r₀ dr g (fun k => (g₀ k).mono ?_) (fun k => (dg k).mono ?_) t₀ dt i j).mono ?_
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) hK) hε
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) hK) hw
  · ring_nf
    rfl


end QG.Scalar.Laboratory.NativePilotAdmission
