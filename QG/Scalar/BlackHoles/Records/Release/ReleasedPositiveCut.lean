import QG.Scalar.BlackHoles.Records.Release.ReleasedTranslatedProfile
import QG.Scalar.BlackHoles.Binding.Occupation.SavedLaunchCompact

/-! The positive cut at the canonical activation date omits only a
distant position tail of the smooth, uncut translated profile. -/

noncomputable section

open Filter MeasureTheory Set QG.Recognition QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.BH
open scoped Classical ENNReal InnerProductSpace SchwartzMap

namespace QG.Scalar.Records

open private active_nearby from QG.Scalar.BlackHoles.Binding.Occupation.SavedLaunchCompact
open private ofReal_norm_sq_L2 from QG.Scalar.BlackHoles.Records.Release.ReleasedArrivalComparison

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} (B : QG.Canonical.BH.System w f J F)

theorem release_startTime_ge {R : ℝ} {j : ℕ} (hj : active R j) :
    25 * r j * B.clock.s.h j ≤ startTime B R := by
  let D := B.clock.s.h '' Iic (j + 4)
  have hD : D.Finite := (finite_Iic _).image _
  have hs : B.clock.s.h '' {k | active R k} ⊆ D := by
    rintro _ ⟨k, hk, rfl⟩
    exact mem_image_of_mem _ (active_nearby hj hk)
  have hh := ((B.clock.s.slow B.clock.s.h (by simp)).2.2 j).le
  have hR : 0 ≤ R := (by unfold r; positivity : 0 ≤ r j / 4).trans (by linarith [hj.2])
  change _ ≤ 100 * R * sSup (B.clock.s.h '' {k | active R k})
  exact mul_le_mul (by linarith [hj.2])
    (le_csSup (hD.bddAbove.mono hs) (mem_image_of_mem _ hj))
    hh (by positivity)

/-- The center in native position units is separated from the positive
cut at activation by at least `87 Δ / 4` on each active dyad. -/
theorem release_activation_margin {R d : ℝ} {j : ℕ} (hj : active R j)
    (hd : d ≤ r j * B.clock.s.h j / 4) :
    87 * Δ B.clock.s j / 4 ≤
      clockSpeed B.clock.s j * (startTime B R - d) - 3 * Δ B.clock.s j := by
  have hSpeed := (release_clockSpeed_bounds B j).1.le
  have hTime : 99 * (r j * B.clock.s.h j) / 4 ≤ startTime B R - d := by
    linarith only [release_startTime_ge B hj, hd]
  have hm := mul_le_mul_of_nonneg_left hTime hSpeed
  unfold Δ
  linarith only [hm]

/-- At large radius the squared separation of center and cut is at least
the radius, uniformly on active dyads and allowed delays. -/
theorem release_activation_margin_sq_eventually :
    ∀ᶠ R : ℝ in atTop, ∀ j, active R j → ∀ d ≤ r j * B.clock.s.h j / 4,
      Real.sqrt R ≤ clockSpeed B.clock.s j * (startTime B R - d) - 3 * Δ B.clock.s j := by
  let s := B.clock.s
  obtain ⟨j₀, hH⟩ := eventually_atTop.mp
    (((s.slow s.h (by simp)).1).eventually_ge_atTop (1 : ℝ))
  filter_upwards [eventually_ge_atTop (4 * r j₀ + 1)] with R hR
  intro j hj d hd
  have hJ : j₀ ≤ j := by
    by_contra! h
    have hDyad : r j ≤ r j₀ := pow_le_pow_right₀ (by norm_num) h.le
    linarith [hj.1]
  have hr : 0 < r j := by unfold r; positivity
  have hr₁ : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have hG : 0 < gain s j := by unfold gain; positivity
  have hG₂ : gain s j ^ 2 ≤ r j := by
    unfold gain
    rw [pow_two, ← Real.rpow_add hr]
    conv_rhs => rw [← Real.rpow_one (r j)]
    apply Real.rpow_le_rpow_of_exponent_le hr₁
    have hDen : (16 : ℝ) ≤ (s.m j : ℝ) + 16 := by exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    have h : (1 : ℝ) / ((s.m j : ℝ) + 16) ≤ 1 / 16 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) hDen
    linarith
  have hSpeedSq : r j ≤ (clockSpeed s j * r j) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hG₂ hr.le
    rw [clockSpeed, inv_mul_eq_div, div_pow]
    exact (le_div_iff₀ (pow_pos hG 2)).mpr (by simpa only [pow_two] using hm)
  have hDelta : 2 * (clockSpeed s j * r j) ≤ 87 * Δ s j / 4 := by
    have hPos := mul_nonneg (release_clockSpeed_bounds B j).1.le hr.le
    have hm := mul_le_mul_of_nonneg_left (hH j hJ) hPos
    unfold Δ
    linarith
  have hSpeed := (release_clockSpeed_bounds B j).1.le
  refine ((Real.sqrt_le_left (by positivity)).2 ?_).trans
    (hDelta.trans (release_activation_margin B hj hd))
  nlinarith only [hj.1, hSpeedSq]

/-- A whole-line Lebesgue tail estimate for the omitted side of a cut,
measured from the translated center. -/
theorem release_uncut_position_tail_le (H : Hilbert) (g : 𝓢(ℝ, H.E))
    (cut center b : ℝ) (hb : 0 < b) (hMargin : cut + b ≤ center) (n : ℕ) :
    (∫⁻ q in Iic cut, ENNReal.ofReal (‖g (q - center)‖ ^ 2)) ≤
      ENNReal.ofReal ((b ^ (2 * n))⁻¹) *
        ∫⁻ q, ENNReal.ofReal (|q| ^ (2 * n) * ‖g q‖ ^ 2) := by
  let W (q : ℝ) := ENNReal.ofReal (|q| ^ (2 * n) * ‖g q‖ ^ 2)
  have hW : Measurable W := by dsimp only [W]; fun_prop
  have hPres : MeasurePreserving (fun q : ℝ => q - center) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-center)
  rw [← hPres.lintegral_comp hW, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator measurableSet_Iic]
  apply lintegral_mono
  intro q
  by_cases hq : q ∈ Iic cut
  · rw [indicator_of_mem hq]
    dsimp only [W]
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have habs : b ≤ |q - center| := by
      have hq' : q ≤ cut := hq
      rw [le_abs]
      right
      linarith
    have hpow := pow_le_pow_left₀ hb.le habs (2 * n)
    have hm := mul_le_mul_of_nonneg_right hpow (sq_nonneg ‖g (q - center)‖)
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ (pow_pos hb _)).mpr (by rwa [mul_comm (‖g (q - center)‖ ^ 2)])
  · rw [indicator_of_notMem hq]
    exact zero_le


private def weightedPosition (H : Hilbert) (n : ℕ) :
    𝓢(ℝ, H.E) →L[ℂ] 𝓢(ℝ, H.E) :=
  SchwartzMap.smulLeftCLM H.E (fun q : ℝ => (q : ℂ) ^ n)

private theorem weightedPosition_integral (H : Hilbert) (n : ℕ) (g : 𝓢(ℝ, H.E)) :
    (∫⁻ q, ENNReal.ofReal (|q| ^ (2 * n) * ‖g q‖ ^ 2)) =
      ENNReal.ofReal (‖(weightedPosition H n g).toLp 2 volume‖ ^ 2) := by
  rw [ofReal_norm_sq_L2]
  apply lintegral_congr_ae
  filter_upwards [((weightedPosition H n g).memLp 2 volume).coeFn_toLp] with q hq
  change ((weightedPosition H n g).toLp 2 volume) q = _ at hq
  rw [hq]
  have hGrowth : Function.HasTemperateGrowth (fun q : ℝ => (q : ℂ) ^ n) := by fun_prop
  rw [weightedPosition, SchwartzMap.smulLeftCLM_apply_apply hGrowth, norm_smul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, ← pow_mul, Nat.mul_comm n 2]

/-- The whole-line centered position moment is bounded by fixed
Schwartz seminorms of the undated envelope. -/
theorem release_positionMoment_le_seminorm (H : Hilbert) (n : ℕ) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : 𝓢(ℝ, H.E)),
      (∫⁻ q, ENNReal.ofReal (|q| ^ (2 * n) * ‖g q‖ ^ 2)) ≤
        ENNReal.ofReal (C * ((S.sup (schwartzSeminormFamily ℂ ℝ H.E)) g) ^ 2) := by
  let D := (SchwartzMap.toLpCLM ℂ H.E 2 (volume : Measure ℝ)).comp (weightedPosition H n)
  let p := (normSeminorm ℂ (Lp H.E 2 volume)).comp D.toLinearMap
  have hp : Continuous p := continuous_norm.comp D.continuous
  obtain ⟨S, A, _, hBound⟩ :=
    Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ ℝ H.E) p hp
  refine ⟨S, (A : ℝ) ^ 2, sq_nonneg _, fun g => ?_⟩
  rw [weightedPosition_integral, ← mul_pow]
  apply ENNReal.ofReal_le_ofReal
  exact pow_le_pow_left₀ (norm_nonneg _) (hBound g) 2

/-- On any list of active dyads, a fixed seminorm budget at activation
gives arbitrary inverse powers for the summed squared omitted norm.
The estimate is uniform in the profile list and all admissible delays. -/
theorem release_activation_omitted_sum_eventually (m : ℕ) :
    ∃ S : Finset (ℕ × ℕ), ∀ᶠ R : ℝ in atTop,
      ∀ {ι : Type} (j : ι → ℕ) (d : ι → ℝ) (g : ι → 𝓢(ℝ, x.H.E)),
        (∀ a, active R (j a)) → (∀ a, d a ≤ r (j a) * B.clock.s.h (j a) / 4) →
        (∑' a, ENNReal.ofReal (((S.sup (schwartzSeminormFamily ℂ ℝ x.H.E)) (g a)) ^ 2)) ≤
          ENNReal.ofReal (Real.sqrt R) →
        (∑' a, ∫⁻ q in Iic (3 * Δ B.clock.s (j a)),
          ENNReal.ofReal (‖g a (q - clockSpeed B.clock.s (j a) * (startTime B R - d a))‖ ^ 2)) ≤
            ENNReal.ofReal ((R ^ m)⁻¹) := by
  let n := m + 1
  obtain ⟨S, C, hC, hMoment⟩ := release_positionMoment_le_seminorm x.H n
  refine ⟨S, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (C ^ 2)), release_activation_margin_sq_eventually B]
    with R hR hMargin
  intro ι j d g hj hd hBudget
  have hR₁ : 1 ≤ R := (le_max_left _ _).trans hR
  have hR₀ : 0 < R := zero_lt_one.trans_le hR₁
  have hC' : C ≤ Real.sqrt R := (Real.le_sqrt hC hR₀.le).mpr ((le_max_right _ _).trans hR)
  have hN : Real.sqrt R ^ (2 * n) = R ^ n := by
    rw [pow_mul, Real.sq_sqrt hR₀.le]
  let K := ENNReal.ofReal ((R ^ n)⁻¹)
  let W (a : ι) := ENNReal.ofReal
    (((S.sup (schwartzSeminormFamily ℂ ℝ x.H.E)) (g a)) ^ 2)
  calc
    _ ≤ ∑' a, K * (ENNReal.ofReal C * W a) := by
      apply ENNReal.tsum_le_tsum
      intro a
      refine (release_uncut_position_tail_le x.H (g a) _ _ _ (Real.sqrt_pos.2 hR₀)
        (by linarith only [hMargin (j a) (hj a) (d a) (hd a)]) n).trans ?_
      rw [hN, ← ENNReal.ofReal_mul hC]
      gcongr
      exact hMoment (g a)
    _ = K * (ENNReal.ofReal C * ∑' a, W a) := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ K * (ENNReal.ofReal C * ENNReal.ofReal (Real.sqrt R)) := by gcongr
    _ ≤ K * ENNReal.ofReal R := by
      rw [← ENNReal.ofReal_mul hC]
      gcongr
      exact (mul_le_mul_of_nonneg_right hC' (Real.sqrt_nonneg _)).trans_eq
        (by rw [← pow_two, Real.sq_sqrt hR₀.le])
    _ = ENNReal.ofReal ((R ^ m)⁻¹) := by
      rw [← ENNReal.ofReal_mul (by dsimp only [n]; positivity)]
      congr 1
      dsimp only [n]
      rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hR₀.ne', mul_one]

end QG.Scalar.Records
