import QG.Scalar.Scattering.Collision.Angular.ScalarPairLoop
import QG.Scalar.Scattering.Collision.Angular.PairAngles
import QG.Scalar.Scattering.PairComparison.PairScaleLog

/-! Pointwise cutoff and rest-angle integral estimates for the actual scalar edge term. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

local instance scalarPairEdgeFiniteMeasure : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- The signed edge and loop part of the all-scalar pair kernel. -/
def scalarEdgePairValue (A : CollisionData) (t r : ℝ) : ℝ :=
  let d := r * (1 - r)
  let w := t * Real.sqrt (1 - d)
  let v := d / (1 - d) ^ (3 / 2 : ℝ)
  let Q := if w ≤ A.edge then edgeQ A.χ w v else 0
  A.zeta (w / A.edge) * (Real.pi * (4 * w / v) * Q + Q ^ 2 * (loopInput t r A.μ A.contact).re)

private def scalarEdgeCoeff (A : CollisionData) (t η : ℝ) : ℝ :=
  4 * Real.pi * t + t ^ 2 *
    (1152 * (scalarLoopLogBound t η A.μ) ^ 2 +
      96 * scalarLoopLogBound t η A.μ + 3 * |A.contact|)

private theorem scalarEdgeCoeff_nonneg (A : CollisionData) {t η : ℝ}
    (ht : 0 ≤ t) (hη : 0 < η) (hη₁ : η ≤ 1) : 0 ≤ scalarEdgeCoeff A t η := by
  have := scalarLoopLogBound_nonneg (ξ := t) (μ := A.μ) hη hη₁
  unfold scalarEdgeCoeff
  positivity

private theorem scalarEdge_angle_scales {t r : ℝ} (ht : 0 < t) (hr : r ∈ Icc 0 1) :
    let d := r * (1 - r)
    let w := t * Real.sqrt (1 - d)
    let v := d / (1 - d) ^ (3 / 2 : ℝ)
    0 ≤ d ∧ d ≤ 1 / 4 ∧ w ∈ Icc (t / 2) t ∧ d ≤ v ∧ v ≤ d / fractionPower := by
  dsimp only
  let d := r * (1 - r)
  let w := t * Real.sqrt (1 - d)
  let v := d / (1 - d) ^ (3 / 2 : ℝ)
  have hd : 0 ≤ d := mul_nonneg hr.1 (sub_nonneg.mpr hr.2)
  have hD : d ≤ 1 / 4 := by dsimp only [d]; nlinarith [sq_nonneg (r - 1 / 2)]
  have hs : 0 < 1 - d := by linarith
  have hS : 1 - d ≤ 1 := sub_le_self _ hd
  have hpow := Real.rpow_pos_of_pos hs (3 / 2 : ℝ)
  refine ⟨hd, hD, ⟨?_, ?_⟩, ?_, ?_⟩
  · have h : (1 / 2 : ℝ) ≤ Real.sqrt (1 - d) := Real.le_sqrt_of_sq_le (by linarith)
    have hh := mul_le_mul_of_nonneg_left h ht.le
    change t / 2 ≤ t * Real.sqrt (1 - d)
    linarith
  · exact mul_le_of_le_one_right ht.le (Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa only [one_pow] using hS⟩)
  · apply (le_div_iff₀ hpow).2
    exact mul_le_of_le_one_right hd (Real.rpow_le_one hs.le hS (by norm_num))
  · apply div_le_div_of_nonneg_left hd fractionPower_pos
    exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)

private theorem abs_scalarEdgePairValue_le (A : CollisionData) {t r η : ℝ}
    (ht : 0 < t) (hr : r ∈ Icc 0 1) (hη : 0 < η)
    (hFloor : ∀ w ∈ Icc (t / 2) t, w ≤ A.edge → η ≤ fractionPower * edgeShort A w) :
    let d := r * (1 - r)
    |scalarEdgePairValue A t r| ≤ if η ≤ d then scalarEdgeCoeff A t η * d⁻¹ else 0 := by
  let d := r * (1 - r)
  let w := t * Real.sqrt (1 - d)
  let v := d / (1 - d) ^ (3 / 2 : ℝ)
  let z := 4 * w / v
  let Q : ℝ := if w ≤ A.edge then edgeQ A.χ w v else 0
  let α := A.zeta (w / A.edge)
  obtain ⟨hd, hD, hw, hv, hvd⟩ := scalarEdge_angle_scales ht hr
  have hwp : 0 < w := (half_pos ht).trans_le hw.1
  have hα : 0 ≤ α ∧ α ≤ 1 := by
    obtain ⟨h0, h1⟩ := step_bounds A (2 * (w / A.edge))
    dsimp only [α, CollisionData.zeta]
    exact ⟨sub_nonneg.mpr h1, sub_le_self _ h0⟩
  have hQ : |Q| ≤ 1 := by
    by_cases hwe : w ≤ A.edge
    · simpa only [Q, ite_eq_left hwe] using edgeQ_bound A ⟨hwp, hwe⟩ v
    · simp [Q, hwe]
  change |α * (Real.pi * z * Q + Q ^ 2 * (loopInput t r A.μ A.contact).re)| ≤
    if η ≤ d then scalarEdgeCoeff A t η * d⁻¹ else 0
  by_cases hcut : η ≤ d
  · rw [ite_eq_left hcut]
    have hd' : 0 < d := hη.trans_le hcut
    have hr' : r ∈ Ioo 0 1 := by
      constructor
      · exact lt_of_le_of_ne hr.1 (by
          intro h
          subst r
          norm_num [d] at hd')
      · exact lt_of_le_of_ne hr.2 (by
          intro h
          subst r
          norm_num [d] at hd')
    have hz₀ : 0 ≤ z := div_nonneg (by positivity) (hd.trans hv)
    have hz : z ≤ 4 * t / d := by
      unfold z
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw.2 (by norm_num))
        (hd.trans hv)).trans (div_le_div_of_nonneg_left (by positivity) hd' hv)
    have hloop := norm_loopInput_le_fraction_floor A.contact ht hr' hη hcut A.small.1
    have hloop' := (Complex.abs_re_le_norm (loopInput t r A.μ A.contact)).trans hloop
    rw [abs_mul, abs_of_nonneg hα.1]
    calc
      _ ≤ 1 * (|Real.pi * z * Q| + |Q ^ 2 * (loopInput t r A.μ A.contact).re|) := by
        exact mul_le_mul hα.2 (abs_add_le _ _) (abs_nonneg _) (by norm_num)
      _ ≤ Real.pi * (4 * t / d) +
          (t ^ 2 / d) * (1152 * (scalarLoopLogBound t η A.μ) ^ 2 +
            96 * scalarLoopLogBound t η A.μ + 3 * |A.contact|) := by
        rw [one_mul, abs_mul (Real.pi * z), abs_mul Real.pi, abs_of_pos Real.pi_pos,
          abs_of_nonneg hz₀, abs_mul (Q ^ 2), abs_pow]
        apply add_le_add
        · exact (mul_le_mul (mul_le_mul_of_nonneg_left hz Real.pi_pos.le) hQ
            (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
        · simpa only [one_pow, one_mul, d] using
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg Q) hQ 2) hloop'
              (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 ^ 2)
      _ = _ := by unfold scalarEdgeCoeff; ring
  · have hQzero : Q = 0 := by
      by_cases hwe : w ≤ A.edge
      · have hF := hFloor w hw hwe
        have hvs : v ≤ edgeShort A w :=
          hvd.trans ((div_le_iff₀ fractionPower_pos).2
            ((le_of_not_ge hcut).trans (hF.trans_eq (mul_comm _ _))))
        exact ite_eq_left hwe |>.trans (edgeQ_zero A ⟨hwp, hwe⟩ hvs)
      · exact ite_eq_right hwe
    simp [hcut, hQzero]

private theorem scalarEdgePairValue_zero_of_gt (A : CollisionData) {t r : ℝ}
    (ht : 2 * A.edge < t) (hr : r ∈ Icc 0 1) :
    scalarEdgePairValue A t r = 0 := by
  have ht₀ : 0 < t := (mul_pos (by norm_num : (0 : ℝ) < 2) A.small.2.1).trans ht
  obtain ⟨_, _, hw, _, _⟩ := scalarEdge_angle_scales ht₀ hr
  have hwe : ¬ t * Real.sqrt (1 - r * (1 - r)) ≤ A.edge := by
    intro h
    linarith [hw.1]
  simp [scalarEdgePairValue, hwe]

private theorem scalarEdge_angular_integral_le (A : CollisionData) {t η : ℝ}
    (ht : 0 < t) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hFloor : ∀ w ∈ Icc (t / 2) t, w ≤ A.edge → η ≤ fractionPower * edgeShort A w)
    (u : Angle) :
    (∫⁻ v : Angle, ENNReal.ofReal
      |scalarEdgePairValue A t ((1 - ⟪u.val, v.val⟫_ℝ) / 2)| ∂phaseTwo) ≤
      ENNReal.ofReal (scalarEdgeCoeff A t η * (phaseTwo.real univ * (1 + 288 * Real.log η⁻¹))) := by
  let C := scalarEdgeCoeff A t η
  have hC := scalarEdgeCoeff_nonneg A ht.le hη hη₁
  have hI := integrable_truncatedPole u hη
  calc
    _ ≤ ∫⁻ v : Angle, ENNReal.ofReal (C * truncatedPole u η v) ∂phaseTwo := by
      apply lintegral_mono
      intro v
      apply ENNReal.ofReal_le_ofReal
      have hb : |⟪u.val, v.val⟫_ℝ| ≤ 1 := by
        simpa only [mem_sphere_zero_iff_norm.mp u.property,
          mem_sphere_zero_iff_norm.mp v.property, one_mul] using abs_real_inner_le_norm u.val v.val
      have hr : (1 - ⟪u.val, v.val⟫_ℝ) / 2 ∈ Icc (0 : ℝ) 1 := by
        exact ⟨by linarith [(abs_le.mp hb).2], by linarith [(abs_le.mp hb).1]⟩
      rw [truncatedPole, mul_ite, mul_zero]
      exact abs_scalarEdgePairValue_le A ht hr hη hFloor
    _ = ENNReal.ofReal (∫ v : Angle, C * truncatedPole u η v ∂phaseTwo) := by
      exact (ofReal_integral_eq_lintegral_ofReal (hI.const_mul C)
        (Filter.Eventually.of_forall fun v => mul_nonneg hC (truncatedPole_nonneg u hη v))).symm
    _ ≤ _ := by
      rw [integral_const_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (integral_truncatedPole_le u hη hη₁) hC)

/-- The angular integral at small invariant scale retains the logarithmic cutoff loss. -/
theorem scalarEdgePairValue_angular_integral_small (A : CollisionData) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ u : Angle,
      (∫⁻ v : Angle, ENNReal.ofReal
        |scalarEdgePairValue A t ((1 - ⟪u.val, v.val⟫_ℝ) / 2)| ∂phaseTwo) ≤
          ENNReal.ofReal (C * t * (1 + Real.log (2 / t)) ^ 6) := by
  let K := |Real.log fractionPower + chiConstant A.χ|
  let M := |Real.log (A.μ ^ 2)|
  let H₀ := 3 + K + M + Real.pi
  let C₀ := 1152 * H₀ ^ 2 + 96 * H₀ + 3 * |A.contact|
  let C₁ := 4 * Real.pi + C₀
  let C₂ := phaseTwo.real univ * (1 + 288 * (2 + K))
  have hK : 0 ≤ K := abs_nonneg _
  have hM : 0 ≤ M := abs_nonneg _
  have hH₀ : 0 ≤ H₀ := by dsimp only [H₀]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  refine ⟨C₁ * C₂, by positivity, fun t ht u => ?_⟩
  have ht₀ : 0 ≤ t := ht.1.le
  let η := edgeFloor A t
  let j := Real.log (2 / t)
  let J := 1 + j
  have hj : 0 ≤ j := Real.log_nonneg ((one_le_div ht.1).2 (ht.2.trans (by norm_num)))
  have hJ₁ : 1 ≤ J := le_add_of_nonneg_right hj
  have hJ₀ : 0 ≤ J := zero_le_one.trans hJ₁
  have hJ₂ : 1 ≤ J ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hJ₁ 2
  have hJ₄ : 1 ≤ J ^ 4 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hJ₁ 4
  have hJ₂₄ : J ^ 2 ≤ J ^ 4 := pow_le_pow_right₀ hJ₁ (by norm_num)
  have hη : 0 < η := edgeFloor_pos A t
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hF : ∀ w ∈ Icc (t / 2) t, w ≤ A.edge → η ≤ fractionPower * edgeShort A w :=
    fun w hw _ => edgeFloor_le_short A ht hw.1 hw.2
  have hlog : |Real.log t| ≤ J ^ 2 := by
    have hlogt : Real.log t ≤ 0 := Real.log_nonpos ht.1.le ht.2
    have hj_eq : j = Real.log 2 - Real.log t := Real.log_div (by norm_num) ht.1.ne'
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rw [abs_of_nonpos hlogt]
    calc
      _ ≤ j := by linarith
      _ ≤ J := by dsimp only [J]; linarith
      _ ≤ J ^ 2 := by simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hJ₁ hJ₀
  have hcut : Real.log η⁻¹ ≤ (2 + K) * J ^ 2 := by
    have hlogη := edgeFloor_log_le A t
    have hjJ : j ≤ J := by dsimp only [J]; linarith
    calc
      _ ≤ 2 * j ^ 2 + K := hlogη
      _ ≤ 2 * J ^ 2 + K * J ^ 2 := add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hj hjJ 2) (by norm_num))
        (le_mul_of_one_le_right hK hJ₂)
      _ = _ := by ring
  let H := scalarLoopLogBound t η A.μ
  have hH : 0 ≤ H := scalarLoopLogBound_nonneg hη hη₁
  have hHle : H ≤ H₀ * J ^ 2 := by
    calc
      _ ≤ J ^ 2 + (2 + K) * J ^ 2 + M * J ^ 2 + Real.pi * J ^ 2 :=
        add_le_add (add_le_add (add_le_add hlog hcut) (le_mul_of_one_le_right hM hJ₂))
          (le_mul_of_one_le_right Real.pi_pos.le hJ₂)
      _ = _ := by dsimp only [H₀]; ring
  have hHsq : H ^ 2 ≤ H₀ ^ 2 * J ^ 4 :=
    (pow_le_pow_left₀ hH hHle 2).trans_eq (by ring)
  have hHle₄ : H ≤ H₀ * J ^ 4 := hHle.trans (mul_le_mul_of_nonneg_left hJ₂₄ hH₀)
  have hCloop : 1152 * H ^ 2 + 96 * H + 3 * |A.contact| ≤ C₀ * J ^ 4 := by
    calc
      _ ≤ 1152 * (H₀ ^ 2 * J ^ 4) + 96 * (H₀ * J ^ 4) + (3 * |A.contact|) * J ^ 4 := by
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hHsq (by norm_num))
          (mul_le_mul_of_nonneg_left hHle₄ (by norm_num))) (le_mul_of_one_le_right (by positivity) hJ₄)
      _ = _ := by dsimp only [C₀]; ring
  have hCoeff : scalarEdgeCoeff A t η ≤ C₁ * t * J ^ 4 := by
    have htsq : t ^ 2 ≤ t := by simpa only [pow_two] using mul_le_of_le_one_right ht.1.le ht.2
    calc
      scalarEdgeCoeff A t η ≤ (4 * Real.pi * t) * J ^ 4 + t * (C₀ * J ^ 4) := by
        exact add_le_add (le_mul_of_one_le_right (by positivity) hJ₄)
          (mul_le_mul htsq hCloop (by positivity) ht.1.le)
      _ = _ := by dsimp only [C₁]; ring
  have hCutMass : phaseTwo.real univ * (1 + 288 * Real.log η⁻¹) ≤ C₂ * J ^ 2 := by
    calc
      _ ≤ phaseTwo.real univ * (J ^ 2 + 288 * ((2 + K) * J ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add hJ₂
          (mul_le_mul_of_nonneg_left hcut (by norm_num))) (by positivity)
      _ = _ := by dsimp only [C₂]; ring
  have hcut0 := Real.log_nonneg ((one_le_inv₀ hη).2 hη₁)
  refine (scalarEdge_angular_integral_le A ht.1 hη hη₁ hF u).trans ?_
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (C₁ * t * J ^ 4) * (C₂ * J ^ 2) :=
      mul_le_mul hCoeff hCutMass (by positivity) (by positivity)
    _ = _ := by ring

private theorem scalarEdge_integral_uniform_small (A : CollisionData) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ u : Angle,
      (∫⁻ v : Angle, ENNReal.ofReal
        |scalarEdgePairValue A t ((1 - ⟪u.val, v.val⟫_ℝ) / 2)| ∂phaseTwo) ≤
          ENNReal.ofReal (C * Real.sqrt t) := by
  obtain ⟨C, hC, h⟩ := scalarEdgePairValue_angular_integral_small A
  let L := 2 ^ 6 * (Nat.factorial 6 : ℝ) * Real.sqrt (2 * Real.exp 1)
  refine ⟨C * L, by positivity, fun t ht u => (h t ht u).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (C * Real.sqrt t) * (Real.sqrt t * (1 + Real.log (2 / t)) ^ 6) := by
      nth_rw 1 [← Real.mul_self_sqrt ht.1.le]
      ring
    _ ≤ (C * Real.sqrt t) * L :=
      mul_le_mul_of_nonneg_left (sqrt_mul_one_add_log_two_div_pow_le ht 6) (by positivity)
    _ = _ := by ring

private theorem scalarEdge_integral_uniform_large (A : CollisionData) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 1, ∀ u : Angle,
      (∫⁻ v : Angle, ENNReal.ofReal
        |scalarEdgePairValue A t ((1 - ⟪u.val, v.val⟫_ℝ) / 2)| ∂phaseTwo) ≤ ENNReal.ofReal C := by
  let X := max 1 (2 * A.edge)
  have hX : 1 ≤ X := le_max_left _ _
  have hX₀ : 0 < X := one_pos.trans_le hX
  obtain ⟨ε, hε, hf⟩ := edgeShort_lower A (l := 1 / 2) (t := max (1 / 2) A.edge)
    (by norm_num) (le_max_left _ _)
  let η := min 1 (fractionPower * ε)
  have hη : 0 < η := lt_min one_pos (mul_pos fractionPower_pos hε)
  have hη₁ : η ≤ 1 := min_le_left _ _
  let H := scalarLoopLogBound X η A.μ
  have hH : 0 ≤ H := scalarLoopLogBound_nonneg hη hη₁
  let C := scalarEdgeCoeff A X η * (phaseTwo.real univ * (1 + 288 * Real.log η⁻¹))
  have hL := Real.log_nonneg ((one_le_inv₀ hη).2 hη₁)
  have hC : 0 ≤ C := by
    have hc := scalarEdgeCoeff_nonneg A hX₀.le hη hη₁
    dsimp only [C]
    positivity
  refine ⟨C, hC, fun t ht u => ?_⟩
  by_cases hx : t ≤ X
  · have ht₀ := one_pos.trans_le ht
    have hF (w : ℝ) (hw : w ∈ Icc (t / 2) t) (hwE : w ≤ A.edge) :
        η ≤ fractionPower * edgeShort A w := by
      have hw₀ : (1 / 2 : ℝ) ≤ w := by linarith [hw.1]
      exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left
        (hf w ⟨hw₀, hwE.trans (le_max_right _ _)⟩) fractionPower_pos.le)
    have hH' : scalarLoopLogBound t η A.μ ≤ H := by
      unfold H scalarLoopLogBound
      rw [abs_of_nonneg (Real.log_nonneg ht), abs_of_nonneg (Real.log_nonneg hX)]
      linarith [Real.log_le_log ht₀ hx]
    have hcoeff : scalarEdgeCoeff A t η ≤ scalarEdgeCoeff A X η := by
      have hHt := scalarLoopLogBound_nonneg (ξ := t) (μ := A.μ) hη hη₁
      have hHsq := pow_le_pow_left₀ hHt hH' 2
      have htSq := pow_le_pow_left₀ ht₀.le hx 2
      change 4 * Real.pi * t + t ^ 2 * _ ≤ 4 * Real.pi * X + X ^ 2 *
        (1152 * H ^ 2 + 96 * H + 3 * |A.contact|)
      gcongr
    exact (scalarEdge_angular_integral_le A ht₀ hη hη₁ hF u).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcoeff (by positivity)))
  · have hbig : 2 * A.edge < t := (le_max_right _ _ : 2 * A.edge ≤ X).trans_lt (lt_of_not_ge hx)
    have hval (v : Angle) : scalarEdgePairValue A t ((1 - ⟪u.val, v.val⟫_ℝ) / 2) = 0 := by
      have hb : |⟪u.val, v.val⟫_ℝ| ≤ 1 := by
        simpa only [mem_sphere_zero_iff_norm.mp u.property,
          mem_sphere_zero_iff_norm.mp v.property, one_mul] using abs_real_inner_le_norm u.val v.val
      exact scalarEdgePairValue_zero_of_gt A hbig
        ⟨by linarith [(abs_le.mp hb).2], by linarith [(abs_le.mp hb).1]⟩
    simp_rw [hval, abs_zero, ENNReal.ofReal_zero]
    rw [lintegral_zero]
    exact zero_le

/-- The scalar edge and the actual loop have a uniform absolute row bound
with an explicit square-root gain at small invariant mass scale. -/
theorem scalarEdgePairValue_angular_integral_scale (A : CollisionData) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t > 0, ∀ u : Angle,
      (∫⁻ v : Angle, ENNReal.ofReal
        |scalarEdgePairValue A t ((1 - ⟪u.val, v.val⟫_ℝ) / 2)| ∂phaseTwo) ≤
          ENNReal.ofReal (C * min 1 (Real.sqrt t)) := by
  obtain ⟨C₁, h₁, hsmall⟩ := scalarEdge_integral_uniform_small A
  obtain ⟨C₂, _, hlarge⟩ := scalarEdge_integral_uniform_large A
  refine ⟨max C₁ C₂, h₁.trans (le_max_left _ _), fun t ht u => ?_⟩
  by_cases ha : t ≤ 1
  · rw [min_eq_right (Real.sqrt_le_one.mpr ha)]
    exact (hsmall t ⟨ht, ha⟩ u).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))
  · rw [min_eq_left (Real.one_le_sqrt.mpr (le_of_not_ge ha)), mul_one]
    exact (hlarge t (le_of_not_ge ha) u).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

theorem scalarEdgePairValue_angular_integral_uniform (A : CollisionData) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t > 0, ∀ u : Angle,
      (∫⁻ v : Angle, ENNReal.ofReal
        |scalarEdgePairValue A t ((1 - ⟪u.val, v.val⟫_ℝ) / 2)| ∂phaseTwo) ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, h⟩ := scalarEdgePairValue_angular_integral_scale A
  exact ⟨C, hC, fun t ht u => (h t ht u).trans
    (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hC (min_le_left _ _)))⟩

end QG.Scalar.Scattering
