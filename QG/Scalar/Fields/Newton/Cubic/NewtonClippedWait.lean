import QG.Spectral.Powers

/-! Fourth-moment control of the clipped trial energy and its inverse weight. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral

set_option autoImplicit false

/-- The trial energy and spatial norm on a single joint resolution control
the clipping correction and the inverse cube of the shifted clipped energy. -/
theorem newton_clipped_wait {H : Hilbert} (A : Spectral H Four) {a : ℝ}
    (ha : 0 < a) (v y b k : H.E)
    (hy : Graph (A.mult fun p => (p.1 : ℂ)) v y)
    (hb : Graph (A.mult fun p => ((p.1 - a : ℝ) : ℂ)^4) v b)
    (hk : Graph (A.mult fun p => (‖p.2‖ : ℂ)^4) v k) :
    ∃ z w, Graph (A.mult fun p => ((max p.1 ‖p.2‖ : ℝ) : ℂ)) v z ∧
      Graph (A.mult fun p => (((1 + max p.1 ‖p.2‖ : ℝ)^3)⁻¹ : ℂ)) v w ∧
      ‖z - y‖ ≤ 16 * (a^3)⁻¹ * (‖v‖ + ‖b‖ + ‖k‖) ∧
      ‖w‖ ≤ 16 * (a^3)⁻¹ * (‖v‖ + ‖b‖ + ‖k‖) := by
  let m (p : Four) : ℝ := max p.1 ‖p.2‖
  let e (p : Four) : ℂ := p.1
  let d (p : Four) : ℂ := (m p - p.1 : ℝ)
  let i (p : Four) : ℂ := (((1 + m p : ℝ)^3)⁻¹ : ℂ)
  let B (p : Four) : ℂ := ((p.1 - a : ℝ) : ℂ)^4
  let K (p : Four) : ℂ := (‖p.2‖ : ℂ)^4
  let G : Four → ℂ := 1 + B + K
  let C : ℝ := 16 * (a^3)⁻¹
  have hm : Measurable m := by unfold m; fun_prop
  have he : Measurable e := by unfold e; fun_prop
  have hd : Measurable d := Complex.continuous_ofReal.measurable.comp (hm.sub measurable_fst)
  have hi : Measurable i := by
    unfold i
    exact ((Complex.continuous_ofReal.measurable.comp (measurable_const.add hm)).pow_const 3).inv
  have hB : Measurable B := by unfold B; fun_prop
  have hK : Measurable K := by unfold K; fun_prop
  have hG : Measurable G := (measurable_const.add hB).add hK
  have hGraph : Graph (A.mult G) v (v + b + k) :=
    graphAdd (measurable_const.add hB) hK (graphAdd measurable_const hB (graphOne A v) hb) hk
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hGnorm (p : Four) : ‖G p‖ = 1 + |p.1 - a|^4 + ‖p.2‖^4 := by
    change ‖(1 : ℂ) + ((p.1 - a : ℝ) : ℂ)^4 + (‖p.2‖ : ℂ)^4‖ = _
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_one,
      ← Complex.ofReal_add, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), (show Even (4 : ℕ) by decide).pow_abs]
  have hRescale {u s : ℝ} (h : u * a^3 ≤ 16 * s) : u ≤ C * s := by
    refine ((le_div_iff₀ (pow_pos ha 3)).mpr h).trans_eq ?_
    dsimp only [C]
    rw [div_eq_mul_inv]
    ring
  have hDiff (p : Four) : ‖d p‖ ≤ C * ‖G p‖ := by
    have hDiff₀ : 0 ≤ m p - p.1 := sub_nonneg.mpr (le_max_left _ _)
    change ‖((m p - p.1 : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg hDiff₀]
    by_cases hp : ‖p.2‖ ≤ p.1
    · simpa only [m, max_eq_left hp, sub_self] using mul_nonneg hC (norm_nonneg (G p))
    · let R := max |p.1 - a| ‖p.2‖
      have hAbs := neg_abs_le (p.1 - a)
      have hR₀ : 0 ≤ R := (norm_nonneg _).trans (le_max_right _ _)
      have hSum : |p.1 - a| + ‖p.2‖ ≤ 2 * R := by
        simpa only [two_mul] using add_le_add (le_max_left |p.1 - a| ‖p.2‖) (le_max_right _ _)
      have haR : a ≤ 2 * R :=
        (show a ≤ |p.1 - a| + ‖p.2‖ by linarith [lt_of_not_ge hp]).trans hSum
      have hdR : m p - p.1 ≤ 2 * R := by
        rw [show m p = ‖p.2‖ from max_eq_right (lt_of_not_ge hp).le]
        exact (show ‖p.2‖ - p.1 ≤ |p.1 - a| + ‖p.2‖ by linarith).trans hSum
      have hRpow : R^4 ≤ ‖G p‖ := by
        rw [hGnorm]
        rcases le_total |p.1 - a| ‖p.2‖ with h | h
        · dsimp only [R]
          rw [max_eq_right h]
          linarith only [pow_nonneg (abs_nonneg (p.1 - a)) 4]
        · dsimp only [R]
          rw [max_eq_left h]
          linarith only [pow_nonneg (norm_nonneg p.2) 4]
      apply hRescale
      calc
        _ ≤ (2 * R) * (2 * R)^3 :=
          mul_le_mul hdR (pow_le_pow_left₀ ha.le haR 3) (pow_nonneg ha.le _) (by positivity)
        _ = 16 * R^4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hRpow (by norm_num)
  have hInv (p : Four) : ‖i p‖ ≤ C * ‖G p‖ := by
    have hm₀ : 0 ≤ m p := (norm_nonneg _).trans (le_max_right _ _)
    have hDen : 0 < 1 + m p := by positivity
    change ‖(((1 + m p : ℝ)^3)⁻¹ : ℂ)‖ ≤ _
    rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hDen.le]
    by_cases hTime : a / 2 ≤ p.1
    · have hLe : a / 2 ≤ 1 + m p :=
        (hTime.trans (le_max_left _ _)).trans (le_add_of_nonneg_left zero_le_one)
      have hG₁ : 1 ≤ ‖G p‖ := by
        rw [hGnorm]
        linarith only [pow_nonneg (abs_nonneg (p.1 - a)) 4, pow_nonneg (norm_nonneg p.2) 4]
      calc
        _ ≤ ((a / 2)^3)⁻¹ :=
          inv_anti₀ (pow_pos (half_pos ha) 3) (pow_le_pow_left₀ (half_pos ha).le hLe 3)
        _ = 8 * (a^3)⁻¹ := by rw [div_pow, inv_div, div_eq_mul_inv]; norm_num
        _ ≤ C := mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.mpr (pow_nonneg ha.le 3))
        _ ≤ _ := le_mul_of_one_le_right hC hG₁
    · let s := |p.1 - a|
      have hs : 0 ≤ s := abs_nonneg _
      have haS : a ≤ 2 * s := by
        have hAbs := neg_abs_le (p.1 - a)
        dsimp only [s]
        linarith [lt_of_not_ge hTime]
      have hCube : s^3 ≤ 1 + s^4 := by
        by_cases hs₁ : s ≤ 1
        · exact (pow_le_one₀ hs hs₁).trans (le_add_of_nonneg_right (pow_nonneg hs 4))
        · exact (pow_le_pow_right₀ (le_of_lt (lt_of_not_ge hs₁)) (by decide : 3 ≤ 4)).trans
            (le_add_of_nonneg_left zero_le_one)
      have hUnit : ((1 + m p)^3)⁻¹ ≤ 1 := by
        simpa only [inv_one] using
          (inv_anti₀ zero_lt_one (one_le_pow₀ (le_add_of_nonneg_right hm₀) (n := 3)))
      apply hRescale
      calc
        _ ≤ 1 * a^3 := mul_le_mul_of_nonneg_right hUnit (pow_nonneg ha.le 3)
        _ ≤ (2 * s)^3 := by simpa only [one_mul] using pow_le_pow_left₀ ha.le haS 3
        _ = 8 * s^3 := by ring
        _ ≤ 8 * (1 + s^4) := mul_le_mul_of_nonneg_left hCube (by norm_num)
        _ ≤ _ := by
          rw [hGnorm]
          change 8 * (1 + s^4) ≤ 16 * (1 + s^4 + ‖p.2‖^4)
          nlinarith only [pow_nonneg hs 4, pow_nonneg (norm_nonneg p.2) 4]
  obtain ⟨u, hu, huN⟩ := graphOfDomination hd hG hGraph hC (ae_of_all _ hDiff)
  obtain ⟨w, hw, hwN⟩ := graphOfDomination hi hG hGraph hC (ae_of_all _ hInv)
  have hz := graphAdd he hd hy hu
  have hClip : e + d = fun p => (m p : ℂ) := by
    funext p
    change (p.1 : ℂ) + ((m p - p.1 : ℝ) : ℂ) = (m p : ℂ)
    rw [Complex.ofReal_sub]
    ring
  rw [hClip] at hz
  have hBudget : C * ‖v + b + k‖ ≤ C * (‖v‖ + ‖b‖ + ‖k‖) :=
    mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) hC
  refine ⟨y + u, w, hz, hw, ?_, hwN.trans hBudget⟩
  simpa only [add_sub_cancel_left] using huN.trans hBudget

end QG.Scalar.Fields
