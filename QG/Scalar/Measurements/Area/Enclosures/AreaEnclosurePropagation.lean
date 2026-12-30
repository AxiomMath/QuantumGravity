import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureRadialIntervals
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Connect both radial placements to fixed-disk Cauchy approximation. -/

noncomputable section

open Complex MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace QG.Scalar.Laboratory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def radialTaylorCoeff (F : ℂ → E) (k : ℕ) : E :=
  cauchyPowerSeries F 0 576 k (fun _ => 1)

private theorem radialTaylorCoeff_apply (F : ℂ → E) (x : ℝ) (k : ℕ) :
    cauchyPowerSeries F 0 576 k (fun _ => (x : ℂ)) = x^k • radialTaylorCoeff F k := by
  simp only [radialTaylorCoeff, cauchyPowerSeries, ContinuousMultilinearMap.mkPiRing_apply,
    Fin.prod_const, one_pow, one_smul]
  rw [← Complex.ofReal_pow, Complex.coe_smul]

private theorem radial_cauchy_coeffBound (F : ℂ → E) (hF : Differentiable ℂ F)
    {A : ℝ} (hDisk : ∀ z ∈ sphere (0 : ℂ) 576, ‖F z‖ ≤ A) (k : ℕ) :
    ‖cauchyPowerSeries F 0 576 k‖ ≤ A*(576 : ℝ)⁻¹^k := by
  have hπ : 0 < 2*Real.pi := by positivity
  let g (θ : ℝ) := ‖F (circleMap 0 576 θ)‖
  have hg : Continuous g := (hF.continuous.comp (continuous_circleMap 0 576)).norm
  have hInt : (∫ θ in (0 : ℝ)..2*Real.pi, g θ) ≤ (2*Real.pi)*A := by
    calc
      _ ≤ ∫ _ : ℝ in (0 : ℝ)..2*Real.pi, A :=
        intervalIntegral.integral_mono_on hπ.le (hg.intervalIntegrable _ _) intervalIntegrable_const
          (fun θ _ => hDisk _ (circleMap_mem_sphere 0 (by norm_num) θ))
      _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  refine (norm_cauchyPowerSeries_le F 0 576 k).trans ?_
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 576)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (2*Real.pi)⁻¹ * ((2*Real.pi)*A) := mul_le_mul_of_nonneg_left hInt (by positivity)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hπ.ne', one_mul]

variable [CompleteSpace E]

private theorem radial_taylor_hasSum (F : ℂ → E) (hF : Differentiable ℂ F) {x : ℝ}
    (hx : |x| ≤ 2) :
    HasSum (fun k => cauchyPowerSeries F 0 576 k (fun _ => (x : ℂ))) (F (x : ℂ)) := by
  have hxDisk : (x : ℂ) ∈ eball 0 ((576 : ℝ≥0) : ℝ≥0∞) := by
    rw [mem_eball_zero_iff, enorm_lt_coe]
    change ‖(x : ℂ)‖ < (576 : ℝ)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hx.trans_lt (by norm_num)
  have hR : (((576 : ℝ≥0) : ℝ)) = 576 := by norm_num
  simpa only [zero_add, hR] using
    (hF.differentiableOn.hasFPowerSeriesOnBall (R := (576 : ℝ≥0)) (c := 0) (by norm_num)).hasSum
      hxDisk

omit [NormedSpace ℂ E] [CompleteSpace E] in
private theorem radial_geometric_tail (G : ℕ → E) {v : E} (hG : HasSum G v)
    {A q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hDom : ∀ k, ‖G k‖ ≤ A*q^k) (n : ℕ) :
    ‖v - ∑ k ∈ Finset.range n, G k‖ ≤ A*q^n*(1-q)⁻¹ := by
  have hSummable : Summable (fun k : ℕ => A*q^k) :=
    (summable_geometric_of_lt_one hq₀ hq₁).mul_left A
  have hNorms : Summable (fun k : ℕ => ‖G k‖) :=
    hSummable.of_nonneg_of_le (fun _ => norm_nonneg _) hDom
  have hTailNorms : Summable (fun k : ℕ => ‖G (k+n)‖) :=
    (summable_nat_add_iff n).mpr hNorms
  have hTailDom : Summable (fun k : ℕ => A*q^(k+n)) :=
    (summable_nat_add_iff n).mpr hSummable
  have hSum : v - ∑ k ∈ Finset.range n, G k = ∑' k : ℕ, G (k+n) := by
    have h := hG.summable.sum_add_tsum_nat_add n
    rw [hG.tsum_eq] at h
    rw [← h]
    abel
  rw [hSum]
  calc
    _ ≤ ∑' k : ℕ, ‖G (k+n)‖ := norm_tsum_le_tsum_norm hTailNorms
    _ ≤ ∑' k : ℕ, A*q^(k+n) :=
      hTailNorms.tsum_le_tsum (fun k => hDom _) hTailDom
    _ = ∑' k : ℕ, (A*q^n)*q^k := by
      congr 1
      funext k
      rw [pow_add]
      ac_rfl
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq₁]

private theorem radial_taylorBound (F : ℂ → E) (hF : Differentiable ℂ F)
    {A : ℝ} (hA : 0 ≤ A) (hDisk : ∀ z ∈ sphere (0 : ℂ) 576, ‖F z‖ ≤ A)
    (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-2 : ℝ) 2) :
    ‖F (x : ℂ) - areaRadialPolynomial n (radialTaylorCoeff F) x‖ ≤ 2*A*(288 : ℝ)⁻¹^(n+1) := by
  let G (k : ℕ) := cauchyPowerSeries F 0 576 k (fun _ => (x : ℂ))
  let q : ℝ := (288 : ℝ)⁻¹
  have hx' : |x| ≤ 2 := abs_le.mpr hx
  have hDom (k : ℕ) : ‖G k‖ ≤ A*q^k := by
    calc
      _ ≤ ‖cauchyPowerSeries F 0 576 k‖ * |x|^k := by
        simpa only [G, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.norm_real,
          Real.norm_eq_abs] using
          (cauchyPowerSeries F 0 576 k).le_opNorm (fun _ => (x : ℂ))
      _ ≤ (A*(576 : ℝ)⁻¹^k) * (2 : ℝ)^k := mul_le_mul (radial_cauchy_coeffBound F hF hDisk k)
        (pow_le_pow_left₀ (abs_nonneg _) hx' _) (by positivity) (by positivity)
      _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num [q]
  have hPoly : areaRadialPolynomial n (radialTaylorCoeff F) x = ∑ k ∈ Finset.range (n+1), G k := by
    simp only [areaRadialPolynomial, G, radialTaylorCoeff_apply]
  rw [hPoly]
  refine (radial_geometric_tail G (radial_taylor_hasSum F hF hx')
    (by norm_num [q]) (by norm_num [q]) hDom (n+1)).trans ?_
  have hq₂ : (1-q)⁻¹ ≤ 2 := by norm_num [q]
  exact (mul_le_mul_of_nonneg_left hq₂ (mul_nonneg hA (pow_nonneg (by norm_num [q]) _))).trans_eq
    (by dsimp only [q]; ring)

/-- Fixed-disk quantitative continuation at a point. All norms are in the
original target space. The constant comes from the literal node spacing. -/
theorem areaRadialCauchy_bound_unitBand (F : ℂ → E) (hF : Differentiable ℂ F)
    {A : ℝ} (hA : 0 ≤ A) (hDisk : ∀ z ∈ sphere (0 : ℂ) 576, ‖F z‖ ≤ A)
    (n : ℕ) {b x : ℝ} (hx : x ∈ Icc (-2 : ℝ) 2)
    (hSub : Icc b (b+1) ⊆ Icc (-2 : ℝ) 2)
    (hWeight : ∀ y ∈ Icc b (b+1), 1 ≤ |y|)
    (hNear : ∀ y ∈ Icc b (b+1), |x-y| ≤ 3) :
    ‖F (x : ℂ)‖ ≤ (144 : ℝ)^(n+1) * areaRadialNorm (fun t : ℝ => F t) b (b+1)
      + 2*A*(2 : ℝ)⁻¹^n := by
  let f := fun t : ℝ => F t
  let δ := 2*A*(288 : ℝ)⁻¹^(n+1)
  have h := areaRadialApprox_bound_unitBand f (hF.continuous.comp Complex.continuous_ofReal)
    n (radialTaylorCoeff F) (x := x) (δ := δ) (by positivity) hWeight hNear
    (fun y hy => radial_taylorBound F hF hA hDisk n (hSub hy)) (radial_taylorBound F hF hA hDisk n hx)
  refine h.trans ?_
  rw [mul_add, add_assoc]
  apply add_le_add_right
  have hδ : δ ≤ (144 : ℝ)^(n+1)*δ :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 144))
  calc
    _ ≤ 2*((144 : ℝ)^(n+1)*δ) := by linarith only [hδ]
    _ = _ := by
      unfold δ
      calc
        _ = 4*A*((144 : ℝ)*(288 : ℝ)⁻¹)^(n+1) := by rw [mul_pow]; ring
        _ = _ := by norm_num [pow_succ]; ring

/-- The positive observation band sees the whole positive target interval
with its exact measure, after the Cauchy approximation. -/
theorem areaRadialCauchy_positivePlacement (F : ℂ → E) (hF : Differentiable ℂ F)
    {A : ℝ} (hA : 0 ≤ A) (hDisk : ∀ z ∈ sphere (0 : ℂ) 576, ‖F z‖ ≤ A) (n : ℕ) :
    areaRadialNorm (fun t : ℝ => F t) 0 2 ≤
      2 * ((144 : ℝ)^(n+1) * areaRadialNorm (fun t : ℝ => F t) 1 2
        + 2*A*(2 : ℝ)⁻¹^n) := by
  refine areaRadialNorm_le_two (hF.continuous.comp Complex.continuous_ofReal)
    (by norm_num) (by norm_num) (by norm_num) ?_ fun x hx => ?_
  · exact add_nonneg (mul_nonneg (by positivity) (areaRadialNorm_nonneg ..)) (by positivity)
  · have h := areaRadialCauchy_bound_unitBand F hF hA hDisk n (b := 1)
      (x := x) ⟨by linarith only [hx.1], hx.2⟩
      (fun _ hy => ⟨by linarith only [hy.1], by linarith only [hy.2]⟩)
      (fun _ hy => hy.1.trans (le_abs_self _))
      (fun y hy => by rw [abs_le]; constructor <;> linarith only [hx.1, hx.2, hy.1, hy.2])
    simpa only [Function.comp_apply, show (1 : ℝ)+1 = 2 by norm_num] using h

/-- The reflected observation band sees the low positive target interval
with its exact measure, after the Cauchy approximation. -/
theorem areaRadialCauchy_negativePlacement (F : ℂ → E) (hF : Differentiable ℂ F)
    {A : ℝ} (hA : 0 ≤ A) (hDisk : ∀ z ∈ sphere (0 : ℂ) 576, ‖F z‖ ≤ A) (n : ℕ) :
    areaRadialNorm (fun t : ℝ => F t) 0 1 ≤
      2 * ((144 : ℝ)^(n+1) * areaRadialNorm (fun t : ℝ => F t) (-2) (-1)
        + 2*A*(2 : ℝ)⁻¹^n) := by
  refine areaRadialNorm_le_two (hF.continuous.comp Complex.continuous_ofReal)
    (by norm_num) (by norm_num) (by norm_num) ?_ fun x hx => ?_
  · exact add_nonneg (mul_nonneg (by positivity) (areaRadialNorm_nonneg ..)) (by positivity)
  · rw [← show (-2 : ℝ)+1 = -1 by norm_num]
    refine areaRadialCauchy_bound_unitBand F hF hA hDisk n (b := -2)
      ⟨by linarith only [hx.1], by linarith only [hx.2]⟩ ?_ ?_ ?_
    · intro y hy
      exact ⟨hy.1, by linarith only [hy.2]⟩
    · intro y hy
      exact (show 1 ≤ -y by linarith only [hy.2]).trans (neg_le_abs _)
    · intro y hy
      rw [abs_le]
      constructor <;> linarith only [hx.1, hx.2, hy.1, hy.2]

end QG.Scalar.Laboratory
