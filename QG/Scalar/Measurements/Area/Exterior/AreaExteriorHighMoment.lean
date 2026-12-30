import QG.Scalar.Measurements.Area.Exterior.AreaExteriorZonalTransport

/-! The original high-momentum measure with full angular summation. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null Set
open scoped ContDiff

namespace QG.Scalar.Laboratory

/-- The momentum-scaled coefficient after the original shape change.
The two tensor polarizations use the identical radial tail. -/
def areaExteriorShapedZonal (Y : Profile) (j : ModeIndex) (p : ℝ) : ℂ :=
  let F := exteriorAngularRay (Y j) (areaExteriorZonal j.degree)
  if j.type = .scalar then F p else F p + areaExteriorTensorTail F p

private theorem areaExteriorShaped_high {Y : Profile} (j : ModeIndex)
    (hY : ContDiff ℝ ∞ (Y j)) (hK : HasCompactSupport (Y j)) (hS : tsupport (Y j) ⊆ Ioi 0)
    (n : ℕ) (hMom : ∀ i : Fin n, (∫ r in Ioi 0, (r⁻¹)^(i.val+1) * deriv (Y j) r) = 0)
    {p : ℝ} (hp : 1 ≤ p) :
    ‖areaExteriorShapedZonal Y j p‖ ≤
      (2 * ((j.degree : ℝ)+1)^(2*n+4) * areaExteriorRadialCost (Y j) n) * p⁻¹^(n+2) := by
  let C := ((j.degree : ℝ)+1)^(2*n+4) * areaExteriorRadialCost (Y j) n
  let F := exteriorAngularRay (Y j) (areaExteriorZonal j.degree)
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hF' := exteriorAngularRay_legendre_decay hY hK hS hp₀.ne' n j.degree hMom
  have hF : ‖F p‖ ≤ C * p⁻¹^(n+2) := by
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hp₀ _), mul_comm]
    simpa only [abs_of_pos hp₀] using hF'
  have hCost₀ : 0 ≤ areaExteriorRadialCost (Y j) n := by
    unfold areaExteriorRadialCost
    exact add_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _)
      (mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _))
  have hC : 0 ≤ C := mul_nonneg (by positivity) hCost₀
  rw [mul_assoc 2]
  change ‖(if j.type = .scalar then F p else F p + areaExteriorTensorTail F p)‖ ≤ (2*C) * _
  split_ifs with h
  · exact hF.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have hL : 0 < j.degree := (by decide : 0 < 2).trans_le (j.high h)
    have hT := (areaExteriorZonalTensorTail hY hK hS n hL hMom).2.1 p hp
    refine (norm_add_le _ _).trans ((add_le_add hF hT).trans ?_)
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hn : (2 : ℝ) ≤ n+2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hT' : 2 * C / (n+2) ≤ C :=
      (div_le_iff₀ (by positivity)).mpr (by nlinarith [mul_nonneg hC (sub_nonneg.mpr hn)])
    linarith

private theorem areaExteriorHighMoment_bound {Y : Profile} (j : ModeIndex)
    (hY : ContDiff ℝ ∞ (Y j)) (hK : HasCompactSupport (Y j)) (hS : tsupport (Y j) ⊆ Ioi 0)
    (n : ℕ) (hMom : ∀ i : Fin n, (∫ r in Ioi 0, (r⁻¹)^(i.val+1) * deriv (Y j) r) = 0) :
    (∫ p in Ioi (1 : ℝ), p^(2*n+1) * ‖areaExteriorShapedZonal Y j p‖^2) ≤
      2 * ((j.degree : ℝ)+1)^(4*n+8) * (areaExteriorRadialCost (Y j) n)^2 := by
  let C := 2 * ((j.degree : ℝ)+1)^(2*n+4) * areaExteriorRadialCost (Y j) n
  have hExp : (-3 : ℝ) < -1 := by norm_num
  have hDom := integrableOn_Ioi_rpow_of_lt hExp zero_lt_one
  have hBound (p : ℝ) (hp : p ∈ Ioi (1 : ℝ)) :
      p^(2*n+1) * ‖areaExteriorShapedZonal Y j p‖^2 ≤ C^2 * p^(-3 : ℝ) := by
    have hp₁ := (show 1 < p from hp).le
    have hp₀ := zero_lt_one.trans_le hp₁
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (areaExteriorShaped_high j hY hK hS n hMom hp₁) 2)
      (pow_nonneg hp₀.le _)).trans_eq ?_
    rw [show (-3 : ℝ) = -(3 : ℝ) by rfl, Real.rpow_neg hp₀.le, Real.rpow_ofNat,
      mul_pow, ← pow_mul, inv_pow, show (n+2)*2 = 2*n+1+3 by omega, pow_add p (2*n+1) 3]
    change p^(2*n+1) * (C^2 * (p^(2*n+1)*p^3)⁻¹) = C^2 * (p^3)⁻¹
    field_simp
  have hI : (∫ p in Ioi (1 : ℝ), C^2 * p^(-3 : ℝ)) = C^2/2 := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hExp zero_lt_one]
    norm_num [Real.one_rpow]
    ring
  refine (integral_mono_of_nonneg ?_ (hDom.const_mul (C^2)) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
    exact mul_nonneg (pow_nonneg (zero_le_one.trans (show (1 : ℝ) < p from hp).le) _) (sq_nonneg _)
  · exact (ae_restrict_mem measurableSet_Ioi).mono hBound
  · rw [hI]
    dsimp [C]
    rw [mul_pow, mul_pow, ← pow_mul, show (2*n+4)*2 = 4*n+8 by omega]
    ring

/-- The manuscript's high radial moment is finite after the scalar or
tensor shape change. The integral uses p dp and the weight p^(2n).
Each original angular entry, including both tensor polarizations,
appears once and may carry any fixed polynomial angular weight. -/
theorem areaExteriorHighMoment_summable {Y : Profile} {a b : ℝ} (ha : 0 < a)
    (hY : smoothList Y (Icc a b)) (n m : ℕ)
    (hMom : ∀ j : ModeIndex, ∀ i : Fin n,
      (∫ r in Ioi 0, (r⁻¹)^(i.val+1) * deriv (Y j) r) = 0) :
    Summable fun j : ModeIndex => ((j.degree : ℝ)+1)^m *
      ∫ p in Ioi (1 : ℝ), p^(2*n+1) * ‖areaExteriorShapedZonal Y j p‖^2 := by
  obtain ⟨K,hK,hKsub,hS⟩ := hY.1
  have hMain := (areaExteriorRadialCost_summable ha hY (m+(4*n+8)) n).mul_left (2 : ℝ)
  apply hMain.of_nonneg_of_le
  · intro j
    refine mul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
    exact mul_nonneg (pow_nonneg (zero_le_one.trans (show (1 : ℝ) < p from hp).le) _) (sq_nonneg _)
  · intro j
    have hSmooth := contDiff_infty.mpr (hY.2.1 j)
    have hKj : HasCompactSupport (Y j) := hK.of_isClosed_subset isClosed_closure (hS j)
    have hPos : tsupport (Y j) ⊆ Ioi 0 := fun _ hr => ha.trans_le (hKsub (hS j hr)).1
    refine (mul_le_mul_of_nonneg_left (areaExteriorHighMoment_bound j hSmooth hKj hPos n (hMom j))
      (by positivity)).trans_eq ?_
    rw [pow_add]
    ring

end QG.Scalar.Laboratory
