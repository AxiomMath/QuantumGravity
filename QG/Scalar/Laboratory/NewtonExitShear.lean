import QG.Scalar.Fields.Operators.Contraction

/-! A second output frequency on the fitted physical shear. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields
open private root_bound adjusted adjusted_integral from QG.Scalar.Fields.Operators.Contraction

set_option autoImplicit false

private theorem square_kernel_bound {x y z A B C L : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hC : 0 < C) (hL : 0 < L) (ht : z ≤ x + y)
    (ha : 1 ≤ A) (hb : 1 ≤ B) (hax : L * x ≤ A) (hby : L * y ≤ B) :
    (C * (x + y + z) / Real.sqrt (x * y * z) * z /
      (Real.sqrt x * A ^ 6 * (Real.sqrt y * B ^ 6))) * (L * z) ≤
      8 * C * Real.sqrt L * (L * x * A ^ 4)⁻¹ +
      8 * C * Real.sqrt L * (L * y * B ^ 4)⁻¹ := by
  have hA : 0 < A := zero_lt_one.trans_le ha
  have hB : 0 < B := zero_lt_one.trans_le hb
  have hScale : L * z ≤ 2 * A * B := by
    calc
      _ ≤ L * (x + y) := mul_le_mul_of_nonneg_left ht hL.le
      _ ≤ A + B := by rw [mul_add]; exact add_le_add hax hby
      _ ≤ _ := by
        nlinarith [mul_le_mul_of_nonneg_left hb hA.le, mul_le_mul_of_nonneg_right ha hB.le]
  have he : Real.sqrt (x * y * z) * (Real.sqrt x * A ^ 6 * (Real.sqrt y * B ^ 6)) =
      Real.sqrt z * (x * y * A ^ 6 * B ^ 6) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hx.le]
    linear_combination Real.sqrt y ^ 2 * Real.sqrt z * A ^ 6 * B ^ 6 * Real.sq_sqrt hx.le +
      x * Real.sqrt z * A ^ 6 * B ^ 6 * Real.sq_sqrt hy.le
  have hl : Real.sqrt L / L = (Real.sqrt L)⁻¹ := by
    field_simp
    rw [Real.sq_sqrt hL.le]
  calc
    _ = (C * (x + y + z) * Real.sqrt z / (x * y * A ^ 6 * B ^ 6)) * (L * z) := by
      congr 1
      rw [div_mul_eq_mul_div, div_div, he]
      field_simp
      rw [Real.sq_sqrt hz.le]
    _ ≤ (C * (2 * (x + y)) * (2 * A * B / Real.sqrt L) / (x * y * A ^ 6 * B ^ 6)) *
        (2 * A * B) := by
      have hRoot := root_bound hL hz.le ht ha hb hax hby
      gcongr
      linarith
    _ = 8 * C * (Real.sqrt L / L) * (x * A ^ 4 * B ^ 4)⁻¹ +
        8 * C * (Real.sqrt L / L) * (y * A ^ 4 * B ^ 4)⁻¹ := by
      rw [hl]
      field_simp
      ring
    _ ≤ 8 * C * (Real.sqrt L / L) * (x * A ^ 4)⁻¹ +
        8 * C * (Real.sqrt L / L) * (y * B ^ 4)⁻¹ := by
      have h₁ : A ^ 4 ≤ A ^ 4 * B ^ 4 :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb)
      have h₂ : B ^ 4 ≤ A ^ 4 * B ^ 4 :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ ha)
      simp only [mul_assoc x, mul_assoc y]
      gcongr
    _ = _ := by simp only [mul_inv_rev, div_eq_mul_inv]; ring

private def squareAdjusted (K : Shell 3 → ℂ) (L : ℝ) (n : ℕ) (k : Shell 3) : ℂ :=
  adjusted K L n k * ↑(L * clipped n (k 2))

private theorem square_adjusted_bound {C L : ℝ} (hC : 0 < C) (hL : 0 < L)
    {K : Shell 3 → ℂ}
    (hK : ∀ k, ‖K k‖ ≤ C * (∑ j, ‖k j‖) / Real.sqrt (∏ j, ‖k j‖))
    (n : ℕ) (p : Space3 × Space3) :
    ‖squareAdjusted K L n (planeTriple p)‖ ≤
      scaledRadial (2 * C) L p.1 + scaledRadial (2 * C) L p.2 := by
  let k := planeTriple p
  have hn := (scaledRadial_mem (by positivity : 0 < 2 * C) hL).2.1
  rcases eq_or_ne (K k) 0 with he | he
  · change ‖K k * _ / _ * _‖ ≤ _
    rw [he, zero_mul, zero_div, zero_mul, norm_zero]
    exact add_nonneg (hn _) (hn _)
  have hk (i : Fin 3) : 0 < ‖k i‖ := by
    by_contra! h
    have hzero : ∏ j, ‖k j‖ = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (le_antisymm h (norm_nonneg _))
    have hle := hK k
    rw [hzero, Real.sqrt_zero, div_zero] at hle
    exact (norm_pos_iff.mpr he).not_ge hle
  have ht : ‖k 2‖ ≤ ‖k 0‖ + ‖k 1‖ := by
    change ‖-p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖
    simpa only [norm_neg] using norm_sub_le (-p.1) p.2
  have hb (i : Fin 3) : 1 ≤ bracket (L • k i) :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hleg (i : Fin 3) : L * ‖k i‖ ≤ bracket (L • k i) := by
    rw [show L * ‖k i‖ = ‖L • k i‖ by rw [norm_smul, Real.norm_of_nonneg hL.le]]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  have hc : 0 ≤ clipped n (k 2) := le_min (Nat.cast_nonneg _) (norm_nonneg _)
  have hp : 0 ≤ Fields.legWeight L (k 0) * Fields.legWeight L (k 1) := by unfold Fields.legWeight; positivity
  have hScale := mul_nonneg hL.le hc
  change ‖squareAdjusted K L n k‖ ≤ scaledRadial (2 * C) L (k 0) + scaledRadial (2 * C) L (k 1)
  simp only [squareAdjusted, adjusted, norm_mul, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hc, Real.norm_of_nonneg hp, Real.norm_of_nonneg hScale]
  have hWeight : ‖K k‖ * clipped n (k 2) / (Fields.legWeight L (k 0) * Fields.legWeight L (k 1)) ≤
      C * (∑ j, ‖k j‖) / Real.sqrt (∏ j, ‖k j‖) * ‖k 2‖ /
        (Fields.legWeight L (k 0) * Fields.legWeight L (k 1)) :=
    div_le_div_of_nonneg_right
      (mul_le_mul (hK k) (min_le_right _ _) hc ((norm_nonneg _).trans (hK k))) hp
  refine (mul_le_mul hWeight (mul_le_mul_of_nonneg_left (min_le_right _ _) hL.le) hScale
    (by positivity)).trans ?_
  rw [Fin.sum_univ_three, Fin.prod_univ_three]
  simp only [scaledRadial, radial, norm_smul, Real.norm_of_nonneg hL.le]
  rw [show 4 * (2 * C) = 8 * C by ring]
  exact square_kernel_bound (hk 0) (hk 1) (hk 2) hC hL ht (hb 0) (hb 1) (hleg 0) (hleg 1)

private theorem square_adjusted_integral (L : ℝ) (n : ℕ) (K : Shell 3 → ℂ)
    (a b d : Component) (u v : realFrameSpace) :
    (L : ℂ) * (∫ p, spinTriple a b d K (frameRep u) (frameRep u) (frameRep (clipFrame n (clipFrame n v))) p) =
      ∫ p, spinTriple a b d (squareAdjusted K L n)
        (weightedAmp (frameRep u) (Fields.legWeight L)) (weightedAmp (frameRep u) (Fields.legWeight L))
        (frameRep v) p := by
  rw [adjusted_integral L n K a b d u (clipFrame n v),
    integral_congr_ae (spinTriple_congr_ae a b d (adjusted K L n) EventuallyEq.rfl EventuallyEq.rfl
      (clipFrame_rep n v)), ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    simp only [spinTriple, squareAdjusted, weightedAmp, Pi.smul_apply, Complex.real_smul,
      Complex.ofReal_mul, show planeTriple p 2 = -p.1 - p.2 from rfl]
    ring

private theorem square_adjusted_spin {C L : ℝ} (hC : 0 < C) (hL : 0 < L)
    {K : Shell 3 → ℂ} (hm : Measurable K)
    (hK : ∀ k, ‖K k‖ ≤ C * (∑ j, ‖k j‖) / Real.sqrt (∏ j, ‖k j‖))
    (a b d : Component) (u : realFrameSpace)
    (hu : Amplitude (weightedAmp (frameRep u) (Fields.legWeight L))) (n : ℕ) (v : realFrameSpace) :
    ‖(L : ℂ) * ∫ p, spinTriple a b d K (frameRep u) (frameRep u)
      (frameRep (clipFrame n (clipFrame n v))) p‖ ≤
        2 * (8 * C / L * Real.sqrt (∫ k, radial k ^ 2)) *
          normAmp (weightedAmp (frameRep u) (Fields.legWeight L)) ^ 2 * ‖v‖ := by
  have hm' : Measurable (squareAdjusted K L n) := by
    unfold squareAdjusted adjusted clipped Fields.legWeight bracket
    fun_prop
  obtain ⟨hr, hpos, he⟩ := scaledRadial_mem (by positivity : 0 < 2 * C) hL
  have hv : normAmp (frameRep v) = ‖v‖ := by
    rw [normAmp, realFrame_pair_rep, Complex.ofReal_re, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  rw [square_adjusted_integral]
  refine (spin_bound_two a b d hm' hr hpos (square_adjusted_bound hC hL hK n)
    hu hu (frameRep_real v).1).trans_eq ?_
  rw [he, hv]
  ring

/-- The two clipped output frequencies cost one inverse scale on the
quadratic shear, with the same order-six input as the one-frequency bound. -/
theorem newton_exit_shear_square {c : Constants} (A : Shear c) :
    ∃ D ≥ (0 : ℝ), ∀ {y : Amp}, X 6 y → Amplitude (toAmp c y) →
      ∀ {L : ℝ}, 0 < L → ∀ n v,
        let d := shift (L • dilate L (toAmp c y))
        L * |A.A d d (clipFrame n (clipFrame n v))| ≤ D * xNorm 6 y ^ 2 * ‖v‖ := by
  obtain ⟨C, K, hC, hm, hK, _, hA⟩ := sharp_shear A
  let R := Real.sqrt (∫ k, radial k ^ 2)
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  have hc := c.quantum
  refine ⟨(Fintype.card (Spins 3) : ℝ) * (64 * C * R / c.hbar), by positivity, ?_⟩
  intro y hy hin L hL n v d
  obtain ⟨hu, hnorm⟩ := shift_energy c hy hin hL
  rw [hA]
  let I (i : Spins 3) := ∫ p, spinTriple (i 0) (i 1) (i 2) (fun k => K k i)
    (frameRep d) (frameRep d) (frameRep (clipFrame n (clipFrame n v))) p
  change L * |(∑ i, I i).re| ≤ _
  have hScale : L * |(∑ i, I i).re| = |((L : ℂ) * ∑ i, I i).re| := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      abs_mul, abs_of_pos hL]
  rw [hScale, Finset.mul_sum]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  have hterm (i : Spins 3) := square_adjusted_spin hC hL (hm i) (fun k => hK k i)
    (i 0) (i 1) (i 2) d hu n v
  refine (Finset.sum_le_sum (fun i _ => hterm i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm 2)
      (by positivity)) (norm_nonneg v)) (Nat.cast_nonneg _)).trans_eq ?_
  dsimp only [R, d]
  rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hL.le, Real.sq_sqrt hc.le]
  field_simp
  ring

end QG.Scalar.Laboratory
