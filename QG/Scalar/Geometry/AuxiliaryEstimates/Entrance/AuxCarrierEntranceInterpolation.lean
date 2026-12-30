import QG.Scalar.Geometry.Dirichlet.PerturbHolder
import QG.Geometry.Constraints.Boundary
import QG.Geometry.Constraints.SignMultiplier

/-! An interpolation estimate for the quadratic term after spatial localization. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Geometry
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem lpNorm_pow_eq_moment {g : Function3} (hg : Continuous g) (n : ℕ) (hn : n ≠ 0) :
    lpNorm g (n : ℝ≥0∞) volume ^ n = ∫ x, ‖g x‖ ^ n := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast hn) (by simp) hg.aestronglyMeasurable]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  let T := ∫ x, ‖g x‖ ^ n
  have hT : 0 ≤ T := integral_nonneg fun x => pow_nonneg (norm_nonneg _) _
  change (T ^ (↑n : ℝ)⁻¹) ^ n = T
  rw [← Real.rpow_mul_natCast hT, inv_mul_cancel₀ (by exact_mod_cast hn), Real.rpow_one]

private theorem lpNorm_four_sq_sq {g : Function3} (hg : Continuous g) :
    lpNorm (fun x => g x ^ 2) 2 volume = lpNorm g 4 volume ^ 2 := by
  have h₂ : lpNorm (fun x => g x ^ 2) 2 volume ^ 2 = ∫ x, ‖g x ^ 2‖ ^ 2 :=
    lpNorm_pow_eq_moment (show Continuous (fun x => g x ^ 2) from hg.pow 2) 2 (by decide)
  have h₄ : lpNorm g 4 volume ^ 4 = ∫ x, ‖g x‖ ^ 4 := lpNorm_pow_eq_moment hg 4 (by decide)
  apply (sq_eq_sq₀ lpNorm_nonneg (sq_nonneg _)).mp
  rw [h₂, ← pow_mul, h₄]
  apply integral_congr_ae
  exact .of_forall fun x => by simp only [norm_pow, ← pow_mul]

private theorem lpNorm_four_pow_four {g : Function3} (hg : Continuous g) :
    lpNorm g 4 volume ^ 4 = ∫ x, g x ^ 4 := by
  rw [show lpNorm g 4 volume ^ 4 = ∫ x, ‖g x‖ ^ 4 from lpNorm_pow_eq_moment hg 4 (by decide)]
  apply integral_congr_ae
  exact .of_forall fun x => by
    change ‖g x‖ ^ 4 = g x ^ 4
    rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity)]

private theorem compact_partialD_power_integral {f : Function3} (hf : ContDiff ℝ 2 f)
    (hfK : HasCompactSupport f) (i : Axis) (n : ℕ) :
    let g := partialD f i
    (∫ x, g x ^ (n + 2)) = -((↑n + 1 : ℝ) * ∫ x, (f x * g x ^ n) * partialD g i x) := by
  let g := partialD f i
  let j := partialD g i
  let k : Function3 := fun x => g x ^ (n + 1)
  have hg : ContDiff ℝ 1 g := partialD_smooth (m := 1) hf i
  have hgK : HasCompactSupport g := hfK.fderiv_apply ℝ (axis i)
  have hk : ContDiff ℝ 1 k := hg.pow (n + 1)
  have hki (x : Space3) : partialD k i x = (↑n + 1 : ℝ) * g x ^ n * j x := by
    rw [partialD, ((hg.differentiable one_ne_zero x).hasFDerivAt.pow (n + 1)).fderiv]
    simp only [smul_apply, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, smul_eq_mul,
      Nat.add_sub_cancel, j, partialD]
  have hR : Integrable (fun x => partialD f i x * k x) :=
    (hg.continuous.mul hk.continuous).integrable_of_hasCompactSupport hgK.mul_right
  have hL : Integrable (fun x => f x * partialD k i x) :=
    (hf.continuous.mul (partialD_continuous hk i)).integrable_of_hasCompactSupport hfK.mul_right
  have hFK : Integrable (fun x => f x * k x) :=
    (hf.continuous.mul hk.continuous).integrable_of_hasCompactSupport hfK.mul_right
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := axis i) hR hL hFK
    (fun x _ => hf.differentiable (by decide) x) (fun x _ => hk.differentiable one_ne_zero x)
  change (∫ x, f x * partialD k i x) = -(∫ x, g x * k x) at hIBP
  have hL_eq : (fun x => f x * partialD k i x) = fun x => (↑n + 1 : ℝ) * ((f x * g x ^ n) * j x) := by
    funext x
    rw [hki]
    ring
  have hR_eq : (fun x => g x * k x) = fun x => g x ^ (n + 2) := by
    funext x
    change g x * g x ^ (n + 1) = _
    rw [← pow_succ']
  rw [hL_eq, hR_eq, integral_const_mul] at hIBP
  exact neg_eq_iff_eq_neg.mp hIBP.symm

/-- Each fourth-power gradient term of a compact C² cutoff can be
absorbed by its second derivative times its uniform value bound. -/
theorem compact_partialD_lpNorm_four_sq_le {f : Function3} (hf : ContDiff ℝ 2 f)
    (hfK : HasCompactSupport f) {M : ℝ} (hM : 0 ≤ M) (hSup : ∀ x, ‖f x‖ ≤ M) (i : Axis) :
    lpNorm (partialD f i) 4 volume ^ 2 ≤ 3 * M * lpNorm (partialD (partialD f i) i) 2 volume := by
  let g := partialD f i
  let j := partialD g i
  have hg : ContDiff ℝ 1 g := partialD_smooth (m := 1) hf i
  have hgK : HasCompactSupport g := hfK.fderiv_apply ℝ (axis i)
  have hj : Continuous j := partialD_continuous hg i
  have hjK : HasCompactSupport j := hgK.fderiv_apply ℝ (axis i)
  have hEq : (∫ x, g x ^ 4) = -(3 * ∫ x, (f x * g x ^ 2) * j x) := by
    simpa only [Nat.cast_ofNat, show (2 + 1 : ℝ) = 3 by norm_num] using compact_partialD_power_integral hf hfK i 2
  have hg2 : MemLp (fun x => g x ^ 2) 2 volume :=
    (hg.continuous.pow 2).memLp_of_hasCompactSupport (by simpa only [pow_two] using hgK.mul_right)
  have hfg : MemLp (fun x => f x * g x ^ 2) 2 volume :=
    (hf.continuous.mul (hg.continuous.pow 2)).memLp_of_hasCompactSupport hfK.mul_right
  have hj2 : MemLp j 2 volume := hj.memLp_of_hasCompactSupport hjK
  have hfgBound : lpNorm (fun x => f x * g x ^ 2) 2 volume ≤ M * lpNorm g 4 volume ^ 2 := by
    have he : lpNorm (M • (fun x => g x ^ 2)) 2 volume = M * lpNorm g 4 volume ^ 2 := by
      rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hM, lpNorm_four_sq_sq hg.continuous]
    rw [← he]
    apply lpNorm_mono_real (hg2.const_smul M)
    intro x
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hSup x) (sq_nonneg _)
  have hHolder := (spatial_holder_pair hfg hj2).2
  have hMoment : lpNorm g 4 volume ^ 4 ≤ (3 * M * lpNorm j 2 volume) * lpNorm g 4 volume ^ 2 := by
    rw [lpNorm_four_pow_four hg.continuous, hEq]
    calc
      _ ≤ 3 * |∫ x, (f x * g x ^ 2) * j x| := by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num)
      _ ≤ 3 * (lpNorm (fun x => f x * g x ^ 2) 2 volume * lpNorm j 2 volume) := by
        exact mul_le_mul_of_nonneg_left hHolder (by norm_num)
      _ ≤ 3 * ((M * lpNorm g 4 volume ^ 2) * lpNorm j 2 volume) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfgBound lpNorm_nonneg) (by norm_num)
      _ = _ := by ring
  change lpNorm g 4 volume ^ 2 ≤ 3 * M * lpNorm j 2 volume
  rcases eq_or_lt_of_le (lpNorm_nonneg (f := g) (p := 4) (μ := volume)) with hzero | hpos
  · rw [← hzero, zero_pow (by decide)]
    exact mul_nonneg (by positivity) lpNorm_nonneg
  · apply le_of_mul_le_mul_right _ (pow_pos hpos 2)
    rwa [← pow_add]

private theorem lpNorm_six_pow_four_thirds {g : Function3} (hg : Continuous g) :
    lpNorm (fun x => g x ^ 6) (4 / 3) volume = lpNorm g 8 volume ^ 6 := by
  have hgs : Continuous (fun x => g x ^ 6) := hg.pow 6
  have hp : (4 / 3 : ℝ≥0∞) ≠ 0 := ENNReal.div_ne_zero.mpr ⟨by norm_num, by norm_num⟩
  have hp' : (4 / 3 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  rw [lpNorm_eq_integral_norm_rpow_toReal hp hp' hgs.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable]
  simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat]
  have hh : (fun x => ‖g x ^ 6‖ ^ (4 / 3 : ℝ)) = fun x => ‖g x‖ ^ (8 : ℝ) := by
    funext x
    rw [norm_pow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [hh, ← Real.rpow_mul_natCast (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _)]
  norm_num

/-- The `L⁴` interior estimate can absorb the quadratic gradient using
the `L⁸` norm of each first derivative on a compact C² cutoff. -/
theorem compact_partialD_lpNorm_eight_sq_le {f : Function3} (hf : ContDiff ℝ 2 f)
    (hfK : HasCompactSupport f) {M : ℝ} (hM : 0 ≤ M) (hSup : ∀ x, ‖f x‖ ≤ M) (i : Axis) :
    lpNorm (partialD f i) 8 volume ^ 2 ≤ 7 * M * lpNorm (partialD (partialD f i) i) 4 volume := by
  let g := partialD f i
  let j := partialD g i
  have hg : ContDiff ℝ 1 g := partialD_smooth (m := 1) hf i
  have hgK : HasCompactSupport g := hfK.fderiv_apply ℝ (axis i)
  have hj : Continuous j := partialD_continuous hg i
  have hjK : HasCompactSupport j := hgK.fderiv_apply ℝ (axis i)
  have hp : ENNReal.HolderConjugate (4 / 3) 4 := by
    have h : (4 / 3 : ℝ).HolderConjugate 4 := by rw [Real.holderConjugate_iff]; norm_num
    simpa [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)] using h.ennrealOfReal
  have hEq : lpNorm g 8 volume ^ 8 = -(7 * ∫ x, (f x * g x ^ 6) * j x) := by
    calc
      _ = ∫ x, ‖g x‖ ^ 8 := lpNorm_pow_eq_moment hg.continuous 8 (by decide)
      _ = ∫ x, g x ^ 8 := integral_congr_ae (.of_forall fun x => by
        change ‖g x‖ ^ 8 = g x ^ 8
        rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity)])
      _ = _ := by
        simpa only [Nat.cast_ofNat, show (6 + 1 : ℝ) = 7 by norm_num] using compact_partialD_power_integral hf hfK i 6
  have hg6K : HasCompactSupport (fun x => g x ^ 6) := by
    rw [show (fun x => g x ^ 6) = (fun x => g x * g x ^ 5) by funext x; rw [← pow_succ']]
    exact hgK.mul_right
  have hg6 : MemLp (fun x => g x ^ 6) (4 / 3) volume := (hg.continuous.pow 6).memLp_of_hasCompactSupport hg6K
  have hfg : MemLp (fun x => f x * g x ^ 6) (4 / 3) volume :=
    (hf.continuous.mul (hg.continuous.pow 6)).memLp_of_hasCompactSupport hfK.mul_right
  have hj4 : MemLp j 4 volume := hj.memLp_of_hasCompactSupport hjK
  have hfgBound : lpNorm (fun x => f x * g x ^ 6) (4 / 3) volume ≤ M * lpNorm g 8 volume ^ 6 := by
    have he : lpNorm (M • (fun x => g x ^ 6)) (4 / 3) volume = M * lpNorm g 8 volume ^ 6 := by
      rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hM, lpNorm_six_pow_four_thirds hg.continuous]
    rw [← he]
    apply lpNorm_mono_real (hg6.const_smul M)
    intro x
    have hh : 0 ≤ g x ^ 6 := by positivity
    rw [norm_mul, Real.norm_of_nonneg hh, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hSup x) hh
  have hHolder := (spatial_holder_pair hfg hj4).2
  have hMoment : lpNorm g 8 volume ^ 8 ≤ (7 * M * lpNorm j 4 volume) * lpNorm g 8 volume ^ 6 := by
    rw [hEq]
    calc
      _ ≤ 7 * |∫ x, (f x * g x ^ 6) * j x| := by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num)
      _ ≤ 7 * (lpNorm (fun x => f x * g x ^ 6) (4 / 3) volume * lpNorm j 4 volume) :=
        mul_le_mul_of_nonneg_left hHolder (by norm_num)
      _ ≤ 7 * ((M * lpNorm g 8 volume ^ 6) * lpNorm j 4 volume) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfgBound lpNorm_nonneg) (by norm_num)
      _ = _ := by ring
  change lpNorm g 8 volume ^ 2 ≤ 7 * M * lpNorm j 4 volume
  rcases eq_or_lt_of_le (lpNorm_nonneg (f := g) (p := 8) (μ := volume)) with hzero | hpos
  · rw [← hzero, zero_pow (by decide)]
    exact mul_nonneg (by positivity) lpNorm_nonneg
  · apply le_of_mul_le_mul_right _ (pow_pos hpos 6)
    rwa [← pow_add]

/-- First-derivative interpolation in the same `L⁴` norm as the flat
second-order estimate. The cutoff value pays the lower-order cost. -/
theorem compact_partialD_lpNorm_four_interpolate {f : Function3} (hf : ContDiff ℝ 2 f)
    (hfK : HasCompactSupport f) (i : Axis) {ε : ℝ} (hε : 0 < ε) :
    lpNorm (partialD f i) 4 volume ≤ ε * lpNorm (partialD (partialD f i) i) 4 volume +
      (3 / (4 * ε)) * lpNorm f 4 volume := by
  let g := partialD f i
  let j := partialD g i
  let F := lpNorm f 4 volume
  let X := lpNorm g 4 volume
  let H := lpNorm j 4 volume
  have hF : 0 ≤ F := lpNorm_nonneg
  have hH : 0 ≤ H := lpNorm_nonneg
  have hg : ContDiff ℝ 1 g := partialD_smooth (m := 1) hf i
  have hgK : HasCompactSupport g := hfK.fderiv_apply ℝ (axis i)
  have hj : Continuous j := partialD_continuous hg i
  have hjK : HasCompactSupport j := hgK.fderiv_apply ℝ (axis i)
  have hf4 : MemLp f 4 volume := hf.continuous.memLp_of_hasCompactSupport hfK
  have hg4 : MemLp g 4 volume := hg.continuous.memLp_of_hasCompactSupport hgK
  have hj4 : MemLp j 4 volume := hj.memLp_of_hasCompactSupport hjK
  have : ENNReal.HolderTriple 4 4 2 := holder_four
  have hHold := (spatial_holder_pair (hf4.mul hg4 : MemLp (f*g) 2 volume)
    (hg4.mul hj4 : MemLp (g*j) 2 volume)).2
  have hL : (∫ x, (f x * g x ^ 2) * j x) = ∫ x, ((f*g) * (g*j)) x := by
    apply integral_congr_ae
    exact .of_forall fun x => by simp only [Pi.mul_apply]; ring
  have hI : X ^ 4 = -(3 * ∫ x, ((f*g) * (g*j)) x) := by
    rw [lpNorm_four_pow_four hg.continuous, ← hL]
    simpa only [Nat.cast_ofNat, show (2 + 1 : ℝ) = 3 by norm_num] using compact_partialD_power_integral hf hfK i 2
  have hBound : X ^ 4 ≤ (3 * F * H) * X ^ 2 := by
    calc
      _ = -(3 * ∫ x, ((f*g) * (g*j)) x) := hI
      _ ≤ 3 * |∫ x, ((f*g) * (g*j)) x| := by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num)
      _ ≤ 3 * (lpNorm (f*g) 2 volume * lpNorm (g*j) 2 volume) :=
        mul_le_mul_of_nonneg_left hHold (by norm_num)
      _ ≤ 3 * ((F * X) * (X * H)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (spatial_lpNorm_mul hf4 hg4) (spatial_lpNorm_mul hg4 hj4)
          lpNorm_nonneg (mul_nonneg hF lpNorm_nonneg)) (by norm_num)
      _ = _ := by ring
  change X ≤ ε * H + (3 / (4 * ε)) * F
  have hRight : 0 ≤ ε * H + (3 / (4 * ε)) * F := by positivity
  rcases eq_or_lt_of_le (lpNorm_nonneg (f := g) (p := 4) (μ := volume)) with hzero | hX
  · simpa only [X, ← hzero] using hRight
  have hSq : X ^ 2 ≤ 3 * F * H := by
    apply le_of_mul_le_mul_right _ (pow_pos hX 2)
    rwa [← pow_add]
  have hSq' : 3 * F * H ≤ (ε * H + (3 / (4 * ε)) * F) ^ 2 := by
    have hh : (ε * H + (3 / (4 * ε)) * F) ^ 2 - 3 * F * H =
        (ε * H - (3 / (4 * ε)) * F) ^ 2 := by field_simp; ring
    linarith [sq_nonneg (ε * H - (3 / (4 * ε)) * F)]
  exact (sq_le_sq₀ lpNorm_nonneg hRight).mp (hSq.trans hSq')

end QG.Scalar.Geometry.AuxiliaryPrice
