import QG.Scalar.Scattering.LowerClock.LowerClockAngularSupport
import QG.Scalar.Scattering.Collision.Angular.SubleadingMarkedRows

/-! Squared physical marked rows on a lab-energy cut. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical ActiveBands

open private phaseTwo_mass_ne_top solid_mass_ne_top
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedBandRows
open private markedRow_denominator_le from QG.Scalar.Scattering.Collision.Angular.SubleadingMarkedRows
open private total_markedTripleAtTotal from QG.Scalar.Scattering.Collision.Occupation.AddedMarkEnergyRow

private theorem lateMarked_band_index {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (k : ℕ)
    (hband : k = 0 ∨ t < Real.exp (1 - (4 : ℝ) ^ k / L)) :
    (k : ℝ) + 1 ≤ max 1 L * (1 + |Real.log t|) := by
  have hlog : 1 ≤ 1 + |Real.log t| := le_add_of_nonneg_right (abs_nonneg _)
  have hp (n : ℕ) : (n : ℝ) + 1 ≤ (4 : ℝ) ^ n := by
    induction n with
    | zero => norm_num
    | succ n hn =>
      rw [Nat.cast_succ, pow_succ]
      linarith [Nat.cast_nonneg (α := ℝ) n]
  rcases hband with rfl | hband
  · simp only [Nat.cast_zero, zero_add]
    calc
      1 ≤ 1 + |Real.log t| := hlog
      _ ≤ max 1 L * (1 + |Real.log t|) :=
        le_mul_of_one_le_left (zero_le_one.trans hlog) (le_max_left _ _)
  · have h := (Real.log_lt_iff_lt_exp ht).mpr hband
    have hdiv : (4 : ℝ) ^ k / L ≤ 1 + |Real.log t| := by
      linarith [neg_le_abs (Real.log t)]
    calc
      _ ≤ (4 : ℝ) ^ k := hp k
      _ ≤ (1 + |Real.log t|) * L := (div_le_iff₀ hL).mp hdiv
      _ ≤ max 1 L * (1 + |Real.log t|) := by
        rw [mul_comm _ L]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hlog)

private def lateMarked_constant (L K J : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((max 1 L) ^ 4 * K * J) * phaseTwo univ * solid univ

private theorem lateMarked_constant_ne_top (L K J : ℝ) :
    lateMarked_constant L K J ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top phaseTwo_mass_ne_top)
    solid_mass_ne_top

private theorem lateMarked_chart_bound {P : Four} {B t L K J : ℝ}
    (hK : 0 ≤ K) (hJ : 0 ≤ J) (b k : ℕ)
    (a : Space3 → Angle → ℝ) (f g : Space3 → Angle → ℂ)
    (ha : ∀ l n, 0 ≤ a l n ∧ a l n ≤ 1)
    (hf : ∀ l ∈ threeBodySoftDomain P, ∀ n, ‖f l n‖ ≤ B ^ 2 * ‖g l n‖)
    (hband : ∀ l n, (a l n : ℂ) * f l n ≠ 0 →
      (k : ℝ) + 1 ≤ max 1 L * (1 + |Real.log t|))
    (hg : (∫⁻ l in threeBodySoftDomain P, ∫⁻ n : Angle,
      ENNReal.ofReal (legMeasure l * ‖g l n‖ ^ 2) ∂phaseTwo) ≤
      ENNReal.ofReal (K * invariantMass P ^ 2 * (1 + |Real.log t|) ^ b) *
        phaseTwo univ * solid univ)
    (hm : invariantMass P ^ 2 * (1 + |Real.log t|) ^ (b + 4) ≤
      J * (B ^ 2 * (1 + |Real.log B|) ^ (2 * (b + 4)))) :
    (∫⁻ l in threeBodySoftDomain P, ∫⁻ n : Angle,
      ENNReal.ofReal (legMeasure l * ‖(a l n : ℂ) * f l n‖ ^ 2) ∂phaseTwo) ≤
      lateMarked_constant L K J *
        ENNReal.ofReal ((B ^ 3 * (1 + |Real.log B|) ^ (b + 4) / ((k : ℝ) + 1) ^ 2) ^ 2) := by
  let M := max 1 L
  let U := 1 + |Real.log t|
  let V := 1 + |Real.log B|
  let r := (k : ℝ) + 1
  let H := B ^ 2 * (M * U) ^ 2 / r ^ 2
  have hr : 0 < r := by dsimp only [r]; positivity
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hnorm (l : Space3) (hl : l ∈ threeBodySoftDomain P) (n : Angle) :
      ‖(a l n : ℂ) * f l n‖ ≤ H * ‖g l n‖ := by
    by_cases hz : (a l n : ℂ) * f l n = 0
    · rw [hz, norm_zero]
      exact mul_nonneg hH (norm_nonneg _)
    have hpow := pow_le_pow_left₀ hr.le (hband l n hz) 2
    have hscale : B ^ 2 ≤ H :=
      (le_div_iff₀ (sq_pos_of_pos hr)).mpr (mul_le_mul_of_nonneg_left hpow (sq_nonneg B))
    calc
      _ ≤ ‖f l n‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha l n).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (ha l n).2
      _ ≤ B ^ 2 * ‖g l n‖ := hf l hl n
      _ ≤ _ := mul_le_mul_of_nonneg_right hscale (norm_nonneg _)
  have halgebra : H ^ 2 * (K * invariantMass P ^ 2 * U ^ b) ≤
      (M ^ 4 * K * J) * ((B ^ 3 * V ^ (b + 4) / r ^ 2) ^ 2) := by
    calc
      _ = (M ^ 4 * K * (B ^ 4 / r ^ 4)) * (invariantMass P ^ 2 * U ^ (b + 4)) := by
        rw [pow_add]
        dsimp only [H]
        field_simp [hr.ne']
      _ ≤ (M ^ 4 * K * (B ^ 4 / r ^ 4)) * (J * (B ^ 2 * V ^ (2 * (b + 4)))) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by
        rw [Nat.mul_comm 2 (b + 4), pow_mul V (b + 4) 2]
        field_simp [hr.ne']
  calc
    _ ≤ ∫⁻ l in threeBodySoftDomain P, ∫⁻ n : Angle,
        ENNReal.ofReal (H ^ 2) * ENNReal.ofReal (legMeasure l * ‖g l n‖ ^ 2) ∂phaseTwo := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_threeBodySoftDomain P)] with l hl
      apply lintegral_mono
      intro n
      change ENNReal.ofReal (legMeasure l * ‖(a l n : ℂ) * f l n‖ ^ 2) ≤
        ENNReal.ofReal (H ^ 2) * ENNReal.ofReal (legMeasure l * ‖g l n‖ ^ 2)
      rw [← ENNReal.ofReal_mul (sq_nonneg H), mul_left_comm (H ^ 2)]
      apply ENNReal.ofReal_le_ofReal
      rw [← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hnorm l hl n) 2)
        (by unfold legMeasure; positivity)
    _ ≤ ENNReal.ofReal (H ^ 2) * (ENNReal.ofReal (K * invariantMass P ^ 2 * U ^ b) *
        phaseTwo univ * solid univ) := by
      simp_rw [lintegral_const_mul' (ENNReal.ofReal (H ^ 2)) _ ENNReal.ofReal_ne_top]
      exact mul_le_mul' le_rfl hg
    _ = ENNReal.ofReal (H ^ 2 * (K * invariantMass P ^ 2 * U ^ b)) *
        phaseTwo univ * solid univ := by
      rw [ENNReal.ofReal_mul (sq_nonneg H)]
      ac_rfl
    _ ≤ _ := by
      change _ ≤ ENNReal.ofReal (M ^ 4 * K * J) * phaseTwo univ * solid univ *
        ENNReal.ofReal ((B ^ 3 * V ^ (b + 4) / r ^ 2) ^ 2)
      rw [show ∀ x y z w : ℝ≥0∞, x * y * z * w = (x * w) * y * z by intros; ac_rfl,
        ← ENNReal.ofReal_mul (show 0 ≤ M ^ 4 * K * J by positivity)]
      exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal halgebra) le_rfl) le_rfl

private theorem lateMarked_unnormalize {P : Four} {B : ℝ} (hP : P ∈ futureCone) (hPB : P.1 ≤ B)
    {p : Shell 2} {q : Shell 3} (hp : total p = P) (hq : total q = P) {f g : ℂ}
    (hf : f = g * (addedMarkEnergyDenominator p q 2 : ℂ)) :
    ‖f‖ ≤ B ^ 2 * ‖g‖ := by
  have hP₀ : 0 ≤ P.1 := (norm_nonneg P.2).trans (show ‖P.2‖ < P.1 from hP).le
  have hden := (markedRow_denominator_le hP₀ hp hq 2).trans (pow_le_pow_left₀ hP₀ hPB 2)
  rw [hf, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ addedMarkEnergyDenominator p q 2 by
      unfold addedMarkEnergyDenominator; positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right hden (norm_nonneg _)

set_option maxHeartbeats 650000 in
/-- Both physical last-slot marked rows retain the normalized mass power and
the angular decay, uniformly in the lab-energy cut and the incoming direction. -/
theorem late_marked_row (d : ActiveBands.Data) (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) :
    ∃ E > (0 : ℝ), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ b : ℕ,
      ∀ B ∈ Ioc 0 E, ∀ P ∈ futureCone, P.1 ≤ B →
        ∀ (a : Angle) (o : Bool) (k : ℕ) (i : Spins 2) (j : Spins 3),
          let p := boostedRestPair P a
          let q := markedTripleAtTotal P
          (∫⁻ l in threeBodySoftDomain P, ∫⁻ n : Angle,
            ENNReal.ofReal (legMeasure l * ‖(d.angular k (markDistance o p (q l n) 2) : ℂ) *
              markEntry A c o p (q l n) i j 2‖ ^ 2) ∂phaseTwo) ≤
            C * ENNReal.ofReal ((B ^ 3 * (1 + |Real.log B|) ^ b / ((k : ℝ) + 1) ^ 2) ^ 2) := by
  obtain ⟨Ko, hKo, ho⟩ := exists_energyNormalized_originalMark_exact_square_row_bound A c hA
  obtain ⟨Ka, hKa, b, ha⟩ := exists_energyNormalizedAddedMark_exact_square_row_bound c
  obtain ⟨Lo, hLo, hbo⟩ := lowerClock_originalMark_band_mass d A c
  obtain ⟨La, hLa, hba⟩ := lowerClock_addedMark_band_mass d A c
  obtain ⟨Jo, hJo, hmo⟩ := exists_markedMassLog_lab_bound c.mass⁻¹ (inv_pos.mpr (planck_pos c)) (3 + 4)
  obtain ⟨Ja, hJa, hma⟩ := exists_markedMassLog_lab_bound c.vertex (vertex_pos c) (b + 4)
  let E := min (1 / c.mass⁻¹) (1 / c.vertex)
  let Co := lateMarked_constant Lo Ko Jo
  let Ca := lateMarked_constant La Ka Ja
  let e := max (3 + 4) (b + 4)
  refine ⟨E, by dsimp only [E]; positivity [planck_pos c, vertex_pos c], Co + Ca,
    ENNReal.add_ne_top.mpr ⟨lateMarked_constant_ne_top _ _ _, lateMarked_constant_ne_top _ _ _⟩, e, ?_⟩
  intro B hB P hP hPB a o k i j p q
  have hB₀ : 0 ≤ B := hB.1.le
  have hp : total p = P := total_boostedRestPair P hP a
  have hq (l : Space3) (hl : l ∈ threeBodySoftDomain P) (n : Angle) :
      total (q l n) = P := total_markedTripleAtTotal P l hl n
  have hpt : ‖(total p).2‖ < (total p).1 := by rwa [hp]
  have hm := invariantMass_pos_of_future P hP
  have hmono {C' : ℝ≥0∞} {b' : ℕ} (hC' : C' ≤ Co + Ca) (hb' : b' ≤ e) :
      C' * ENNReal.ofReal ((B ^ 3 * (1 + |Real.log B|) ^ b' / ((k : ℝ) + 1) ^ 2) ^ 2) ≤
        (Co + Ca) * ENNReal.ofReal ((B ^ 3 * (1 + |Real.log B|) ^ e / ((k : ℝ) + 1) ^ 2) ^ 2) := by
    refine mul_le_mul' hC' (ENNReal.ofReal_le_ofReal ?_)
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) hb') (pow_nonneg hB₀ 3)
  cases o
  · have hentry (l : Space3) (n : Angle) :
        markEntry A c false p (q l n) i j 2 = addedMarkSlot A c p (q l n) 2 i j := by
      unfold markEntry addedMarkSlot
      cases j 2 <;> rfl
    simp only [markDistance, Bool.false_eq_true, ite_false, hentry]
    refine (lateMarked_chart_bound (L := La) (t := c.vertex * invariantMass P) hKa hJa b k
      (fun l n => d.angular k (hardDistance p (q l n) 2))
      (fun l n => addedMarkSlot A c p (q l n) 2 i j)
      (fun l n => energyNormalizedAddedMark A c p (q l n) 2 i j)
      (fun l n => ⟨d.nonneg _ _, lowerClock_angular_le_one d _ _⟩) ?_ ?_
      (ha A hS P hP a i j) (hma B ⟨hB.1, hB.2.trans (min_le_right _ _)⟩ P hP hPB)).trans
      (hmono (show Ca ≤ Co + Ca from le_add_self) (le_max_right _ _))
    · intro l hl n
      exact lateMarked_unnormalize hP hPB hp (hq l hl n)
        (addedMarkSlot_eq_energyNormalized_mul A c hS 2 i j hpt (hp.trans (hq l hl n).symm))
    · intro l n hn
      apply lateMarked_band_index hLa (mul_pos (vertex_pos c) hm)
      by_cases hk : k = 0
      · exact Or.inl hk
      · right
        have hang := Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hn)
        have hwin : markedWindow A c p (q l n) 2 ≠ 0 :=
          fun hz => right_ne_zero_of_mul hn (addedMarkSlot_eq_zero_of_window_zero A c p (q l n) 2 i j hz)
        have hb := hba k p (q l n) 2 (by rwa [hp]) hk hang hwin
        rwa [markedZ, hp] at hb
  · cases hj : j 2 with
    | inr v => simp [markEntry, hj]
    | inl pol =>
      obtain ⟨s, t⟩ := pol
      by_cases hs : allScalar i ∧ (∀ v, v ≠ (2 : Fin 3) → j v = sc)
      · simp only [markEntry, hj, ite_eq_left hs, markDistance, ↓reduceIte]
        have hmass := hmo B ⟨hB.1, hB.2.trans (min_le_left _ _)⟩ P hP hPB
        rw [inv_mul_eq_div] at hmass
        refine (lateMarked_chart_bound (L := Lo) (t := invariantMass P / c.mass) hKo hJo 3 k
          (fun l n => d.angular k (originalDistance p (q l n) 2))
          (fun l n => (originalMark A c p (q l n) 2 s t : ℂ))
          (fun l n => (energyNormalizedOriginalMark A c p (q l n) s t : ℂ))
          (fun l n => ⟨d.nonneg _ _, lowerClock_angular_le_one d _ _⟩) ?_ ?_ ?_ hmass).trans
          (hmono (show Co ≤ Co + Ca from le_self_add) (le_max_left _ _))
        · intro l hl n
          apply lateMarked_unnormalize hP hPB hp (hq l hl n)
          rw [originalMark_eq_energyNormalized_mul A c hpt (hp.trans (hq l hl n).symm) s t,
            Complex.ofReal_mul]
          rfl
        · intro l n hn
          apply lateMarked_band_index hLo (div_pos hm (planck_pos c))
          by_cases hk : k = 0
          · exact Or.inl hk
          · right
            have hang := Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hn)
            have hmark := Complex.ofReal_ne_zero.mp (right_ne_zero_of_mul hn)
            have hpos : 0 < invariantMass (total p) / c.mass := by
              rw [hp]
              exact div_pos hm (planck_pos c)
            have hb := hbo k p (q l n) 2 s t hpos hk hang hmark
            rwa [hp] at hb
        · simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using ho P hP a s t
      · simp [markEntry, hj, hs]

end QG.Scalar.Scattering
