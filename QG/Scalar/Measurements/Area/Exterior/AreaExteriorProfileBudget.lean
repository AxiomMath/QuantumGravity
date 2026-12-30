import QG.Scalar.Measurements.Area.Exterior.AreaExteriorRadialBudget
import Mathlib.Algebra.Order.Chebyshev

/-! Square summability of all compact radial prices on the installed angular list. -/

noncomputable section
open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff ENNReal

namespace QG.Scalar.Laboratory

open private derivative_support from QG.Scalar.Measurements.Area.Exterior.AreaExteriorMomentProfile

private theorem exteriorRadial_l1_sq {g : ℝ → ℝ} (hg : Continuous g)
    {a b : ℝ} (hs : tsupport g ⊆ Icc a b) :
    (∫ r, |g r|)^2 ≤ volume.real (Icc a b) * ∫ r, (g r)^2 := by
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  let : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hc : HasCompactSupport g := isCompact_Icc.of_isClosed_subset isClosed_closure hs
  have hgLp : MemLp g (ENNReal.ofReal 2) μ := (hg.memLp_of_hasCompactSupport hc).restrict _
  have hcLp : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal 2) μ := memLp_const 1
  have hZero (r : ℝ) (hr : r ∉ Icc a b) : g r = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hr (hs h))
  have hL : (∫ r, |g r| ∂μ) = ∫ r, |g r| :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr => by rw [hZero r hr, abs_zero])
  have hR : (∫ r, (g r)^2 ∂μ) = ∫ r, (g r)^2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr => by rw [hZero r hr, zero_pow (by decide)])
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := fun _ => 1) (g := fun r => |g r|)
    (.of_forall fun _ => zero_le_one) (.of_forall fun _ => abs_nonneg _)
    hcLp (by simpa only [Real.norm_eq_abs] using hgLp.norm)
  have hVol : μ.real univ = volume.real (Icc a b) := by
    simp [μ, measureReal_def]
  have hBound : (∫ r, |g r|) ≤ Real.sqrt (volume.real (Icc a b)) * Real.sqrt (∫ r, (g r)^2) := by
    simpa only [one_mul, Real.rpow_two, ← Real.sqrt_eq_rpow, integral_const, smul_eq_mul, mul_one,
      hL, sq_abs, one_pow, hR, hVol] using h
  exact (pow_le_pow_left₀ (integral_nonneg fun _ => abs_nonneg _) hBound 2).trans_eq (by
    rw [mul_pow, Real.sq_sqrt measureReal_nonneg, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)])

private theorem exteriorRadial_sq_summable {Y : Profile} {a b : ℝ}
    (hY : smoothList Y (Icc a b)) (m i : ℕ) :
    Summable fun j : ModeIndex =>
      ((j.degree : ℝ)+1)^m * ∫ r, (iteratedDeriv i (Y j) r)^2 := by
  let R (j : ModeIndex) := ((j.degree : ℝ)+1)^m
  have hR (j : ModeIndex) : 0 ≤ R j := by dsimp [R]; positivity
  have hSupp (j : ModeIndex) : tsupport (Y j) ⊆ Icc a b := by
    obtain ⟨K,_,hK,h⟩ := hY.1
    exact (h j).trans hK
  have hBound (j : ModeIndex) : Integrable (fun r => (iteratedDeriv i (Y j) r)^2) := by
    have hc : HasCompactSupport (iteratedDeriv i (Y j)) :=
      isCompact_Icc.of_isClosed_subset isClosed_closure ((derivative_support i).trans (hSupp j))
    have hsmooth : ContDiff ℝ ∞ (Y j) := contDiff_infty.mpr (hY.2.1 j)
    exact ((hsmooth.continuous_iteratedDeriv i (by simp)).pow 2).integrable_of_hasCompactSupport
      (by simpa only [pow_two] using hc.mul_right (f' := iteratedDeriv i (Y j)))
  refine (ENNReal.summable_toReal (hY.2.2 i m).ne).congr fun j => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal ((hBound j).const_mul (R j))
    (ae_of_all _ (fun _ => mul_nonneg (hR j) (sq_nonneg _))),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => mul_nonneg (hR j) (sq_nonneg _)),
    integral_const_mul]

/-- For every fixed expansion order and angular weight, the radial
decay costs are square summable on the same canonical angular list.
The proof uses only the original compact support and the smoothList
seminorms through radial order n+2. -/
theorem areaExteriorRadialCost_summable {Y : Profile} {a b : ℝ} (ha : 0 < a)
    (hY : smoothList Y (Icc a b)) (m n : ℕ) :
    Summable fun j : ModeIndex =>
      ((j.degree : ℝ)+1)^m * (areaExteriorRadialCost (Y j) n)^2 := by
  obtain ⟨C,hC,hB⟩ := areaExteriorRadialCost_le (b := b) ha n
  obtain ⟨K,_,hK,hS⟩ := hY.1
  let W (j : ModeIndex) := ((j.degree : ℝ)+1)^m
  let F (j : ModeIndex) (i : ℕ) := ∫ r, |iteratedDeriv (i+1) (Y j) r|
  let Q (j : ModeIndex) (i : ℕ) := ∫ r, (iteratedDeriv (i+1) (Y j) r)^2
  have hW (j : ModeIndex) : 0 ≤ W j := by dsimp [W]; positivity
  let D := C^2 * (n+2) * volume.real (Icc a b)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hSum : Summable (fun j => D * ∑ i ∈ Finset.range (n+2), W j * Q j i) :=
    (summable_sum (s := Finset.range (n+2)) (fun i _ => exteriorRadial_sq_summable hY m (i+1))).mul_left D
  apply hSum.of_nonneg_of_le (fun j => mul_nonneg (hW j) (sq_nonneg _))
  intro j
  have hYj : ContDiff ℝ ∞ (Y j) := contDiff_infty.mpr (hY.2.1 j)
  have hs : tsupport (Y j) ⊆ Icc a b := (hS j).trans hK
  have hq (i : ℕ) : (F j i)^2 ≤ volume.real (Icc a b) * Q j i :=
    exteriorRadial_l1_sq (hYj.continuous_iteratedDeriv _ (by simp))
      ((derivative_support _).trans hs)
  have hPos : 0 ≤ areaExteriorRadialCost (Y j) n := by
    unfold areaExteriorRadialCost
    exact add_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _)
      (mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _))
  have hB' := pow_le_pow_left₀ hPos (hB _ hYj hs) 2
  change _ ≤ D * ∑ i ∈ Finset.range (n+2), W j * Q j i
  rw [mul_pow] at hB'
  refine (mul_le_mul_of_nonneg_left hB' (hW j)).trans ?_
  have hCauchy : (∑ i ∈ Finset.range (n+2), F j i)^2 ≤
      (n+2 : ℝ) * ∑ i ∈ Finset.range (n+2), (F j i)^2 := by
    simpa only [Finset.card_range, Nat.cast_add, Nat.cast_ofNat] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.range (n+2)) (f := F j))
  have hSq := hCauchy.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hq i))
    (by positivity : 0 ≤ (n+2 : ℝ)))
  simp only [← Finset.mul_sum] at hSq ⊢
  change W j * (C^2 * (∑ i ∈ Finset.range (n+2), F j i)^2) ≤ _
  calc
    _ = (W j * C^2) * (∑ i ∈ Finset.range (n+2), F j i)^2 := by ring
    _ ≤ (W j * C^2) * ((n+2 : ℝ) * (volume.real (Icc a b) *
        ∑ i ∈ Finset.range (n+2), Q j i)) :=
      mul_le_mul_of_nonneg_left hSq (mul_nonneg (hW j) (sq_nonneg C))
    _ = _ := by dsimp [D]; ring

end QG.Scalar.Laboratory
