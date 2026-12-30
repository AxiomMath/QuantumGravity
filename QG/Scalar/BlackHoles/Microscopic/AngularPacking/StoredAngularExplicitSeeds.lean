import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularOpening

/-! Explicit rest seeds with controlled separation for the six- and seven-scalar sectors. -/

noncomputable section

open Filter Set QG.ScalarModel QG.Canonical
open QG.ScalarModel.BH hiding count
open scoped Classical InnerProductSpace Matrix Topology

namespace QG.Scalar.Microscopic.StoredAngularExplicitSeeds

open StoredPartnerColumns (count)
open PhysicalPolygonFrame (columns)
open private axis_norm axis_coords from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonFrame
open private triangle triangle_norm triangle_sum from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowPackets
open private length_pos from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellCutoffs

variable {odd : Bool}

private def base : (odd : Bool) → Shell (count odd)
  | false => ![axis 0, axis 1, axis 2, -axis 0, -axis 1, -axis 2]
  | true => ![triangle 0, axis 1, axis 2, triangle 1, triangle 2, -axis 1, -axis 2]

private theorem base_sum (odd : Bool) : ∑ i, base odd i = 0 := by
  cases odd
  · change (∑ i : Fin 6, base false i) = 0
    simp [base, Fin.sum_univ_succ]
    abel
  · change (∑ i : Fin 7, base true i) = 0
    have ht : triangle 0 + triangle 1 + triangle 2 = 0 := by
      simpa only [Fin.sum_univ_three, add_assoc] using triangle_sum
    simp [base, Fin.sum_univ_succ]
    calc
      _ = triangle 0 + triangle 1 + triangle 2 := by abel
      _ = 0 := ht

private theorem base_norm (i : Fin (count odd)) : ‖base odd i‖ = 1 := by
  revert i
  cases odd
  · change ∀ i : Fin 6, ‖base false i‖ = 1
    intro i
    fin_cases i <;> simp [base, axis_norm]
  · change ∀ i : Fin 7, ‖base true i‖ = 1
    intro i
    fin_cases i <;> simp [base, triangle_norm, axis_norm]

def head (odd : Bool) (i : Fin 3) : Fin (count odd) :=
  Fin.castLE (by cases odd <;> decide) i

private theorem head_inj (odd : Bool) : Function.Injective (head odd) :=
  Fin.castLE_injective (by cases odd <;> decide)

private theorem base_head (i : Fin 3) : base odd (head odd i) = axis i := by
  cases odd <;> fin_cases i <;> try rfl
  change triangle 0 = axis 0
  ext j
  fin_cases j <;> simp [triangle, axis_coords]

private theorem axis_inner (x : Space3) (i : Fin 3) : ⟪x, axis i⟫_ℝ = x i := by
  rw [real_inner_comm, axis, EuclideanSpace.inner_single_left]
  simp

private theorem abs_coordinate_le_norm (x : Space3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa only [axis_inner, axis_norm, mul_one] using abs_real_inner_le_norm x (axis i)

private def slopeSum (odd : Bool) : Space3 := ∑ i : Fin (count odd), (i.val : ℝ) • base odd i

private def firstAdjust (odd : Bool) : Space3 := -slopeSum odd + slopeSum odd 0 • axis 0

private def secondAdjust (odd : Bool) : Space3 := -(slopeSum odd 0 • axis 0)

private def direction (odd : Bool) : Shell (count odd) :=
  (fun i => (i.val : ℝ) • base odd i) +
    Pi.single (head odd 0) (firstAdjust odd) + Pi.single (head odd 1) (secondAdjust odd)

private theorem direction_sum (odd : Bool) : ∑ i, direction odd i = 0 := by
  simp only [direction, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
    Finset.mem_univ, ite_true, firstAdjust, secondAdjust, slopeSum]
  abel

private theorem slopeSum_norm (odd : Bool) : ‖slopeSum odd‖ ≤ 42 := by
  have hcard : count odd ≤ 7 := by cases odd <;> decide
  apply (norm_sum_le _ _).trans
  simp only [norm_smul, Real.norm_eq_abs, Nat.abs_cast, base_norm, mul_one]
  calc
    _ ≤ ∑ _ : Fin (count odd), (6 : ℝ) := Finset.sum_le_sum fun i _ => by
      have hi := i.isLt
      exact_mod_cast (show i.val ≤ 6 by omega)
    _ ≤ 42 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h : (count odd : ℝ) ≤ 7 := by exact_mod_cast hcard
      linarith

private theorem direction_norm (i : Fin (count odd)) : ‖direction odd i‖ ≤ 100 := by
  have hB := slopeSum_norm odd
  have hB0 := (abs_coordinate_le_norm (slopeSum odd) 0).trans hB
  have hA : ‖firstAdjust odd‖ ≤ 84 := by
    rw [firstAdjust]
    apply (norm_add_le _ _).trans
    simp only [norm_neg, norm_smul, Real.norm_eq_abs, axis_norm, mul_one]
    linarith
  have hS : ‖secondAdjust odd‖ ≤ 42 := by simpa [secondAdjust, norm_smul, axis_norm] using hB0
  have hi : (i.val : ℝ) ≤ 6 := by
    have hc : count odd ≤ 7 := by cases odd <;> decide
    have hi := i.isLt
    exact_mod_cast (show i.val ≤ 6 by omega)
  have h01 := (head_inj odd).ne (show (0 : Fin 3) ≠ 1 by decide)
  by_cases h0 : i = head odd 0
  · subst i
    simp [direction, head]
    exact hA.trans (by norm_num)
  by_cases h1 : i = head odd 1
  · subst i
    simp only [direction, Pi.add_apply, Pi.single_eq_of_ne h01.symm, add_zero, Pi.single_eq_same]
    apply (norm_add_le _ _).trans
    simp only [norm_smul, Real.norm_eq_abs, Nat.abs_cast, base_norm, mul_one]
    linarith
  · simp only [direction, Pi.add_apply, Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1, add_zero,
      norm_smul, Real.norm_eq_abs, Nat.abs_cast, base_norm, mul_one]
    linarith

private theorem direction_radial (i : Fin (count odd)) : ⟪base odd i, direction odd i⟫_ℝ = i.val := by
  have h01 := (head_inj odd).ne (show (0 : Fin 3) ≠ 1 by decide)
  have hm : ⟪base odd i, (i.val : ℝ) • base odd i⟫_ℝ = i.val := by
    simp [real_inner_smul_right, base_norm]
  simp only [direction, Pi.add_apply, inner_add_right, hm]
  by_cases h0 : i = head odd 0
  · subst i
    have h : ⟪axis 0, firstAdjust odd⟫_ℝ = 0 := by
      rw [real_inner_comm, axis_inner, firstAdjust]
      simp [axis_coords]
    simp [h01, base_head, h]
  by_cases h1 : i = head odd 1
  · subst i
    simp [h01.symm, base_head, secondAdjust, inner_neg_right, real_inner_smul_right,
      axis_inner, axis_coords]
  · simp [Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1]

def rest (odd : Bool) (ε : ℝ) : Shell (count odd) :=
  fun i => base odd i + ε • direction odd i

theorem rest_sum (odd : Bool) (ε : ℝ) : ∑ i, rest odd ε i = 0 := by
  simp only [rest, Finset.sum_add_distrib, ← Finset.smul_sum, base_sum, direction_sum, smul_zero, add_zero]

theorem rest_length (ε : ℝ) (hε : 0 ≤ ε) (i : Fin (count odd)) :
    |‖rest odd ε i‖ - 1| ≤ 100 * ε := by
  rw [← base_norm i]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [rest, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε, mul_comm 100]
  exact mul_le_mul_of_nonneg_left (direction_norm i) hε

private theorem rest_sq (ε : ℝ) (i : Fin (count odd)) :
    ‖rest odd ε i‖^2 = 1 + 2 * ε * i.val + ε^2 * ‖direction odd i‖^2 := by
  rw [rest, norm_add_sq_real, real_inner_smul_right, direction_radial, base_norm,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem rest_squared_gap {ε : ℝ} (hε : 0 < ε) (hsmall : ε ≤ 1/10000)
    {i j : Fin (count odd)} (hij : i < j) :
    ε ≤ ‖rest odd ε j‖^2 - ‖rest odd ε i‖^2 := by
  have hstep : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (Nat.succ_le_of_lt hij)
  have hi : ‖direction odd i‖^2 ≤ 10000 := by nlinarith only [direction_norm i, norm_nonneg (direction odd i)]
  have hlow := mul_le_mul_of_nonneg_left hstep (show 0 ≤ 2*ε by positivity)
  have hhigh := mul_le_mul_of_nonneg_left hi (sq_nonneg ε)
  have ht := mul_le_mul_of_nonneg_left hsmall hε.le
  rw [rest_sq, rest_sq]
  nlinarith only [hlow, hhigh, ht, mul_nonneg (sq_nonneg ε) (sq_nonneg ‖direction odd j‖)]

private theorem rest_head₀ (ε : ℝ) :
    rest odd ε (head odd 0) = axis 0 + ε • firstAdjust odd := by
  have h01 := (head_inj odd).ne (show (0 : Fin 3) ≠ 1 by decide)
  simp only [rest, base_head, direction, Pi.add_apply, Pi.single_eq_of_ne h01, Pi.single_eq_same,
    add_zero, show (head odd 0).val = 0 from rfl, Nat.cast_zero, zero_smul, zero_add]

private theorem rest_head₁ (ε : ℝ) :
    rest odd ε (head odd 1) = axis 1 + ε • (axis 1 + secondAdjust odd) := by
  have h10 := (head_inj odd).ne (show (1 : Fin 3) ≠ 0 by decide)
  simp only [rest, base_head, direction, Pi.add_apply, Pi.single_eq_of_ne h10, Pi.single_eq_same,
    add_zero, show (head odd 1).val = 1 from rfl, Nat.cast_one, one_smul]

private theorem rest_head₂ (ε : ℝ) : rest odd ε (head odd 2) = (1+2*ε) • axis 2 := by
  have h20 := (head_inj odd).ne (show (2 : Fin 3) ≠ 0 by decide)
  have h21 := (head_inj odd).ne (show (2 : Fin 3) ≠ 1 by decide)
  simp only [rest, base_head, direction, Pi.add_apply, Pi.single_eq_of_ne h20, Pi.single_eq_of_ne h21,
    add_zero, show (head odd 2).val = 2 from rfl, Nat.cast_ofNat, smul_smul, add_smul, one_smul,
    mul_comm ε 2]

theorem rest_determinant {ε : ℝ} (hε : 0 < ε) (hsmall : ε ≤ 1/10000) :
    (1/2 : ℝ) ≤ (columns (fun i => rest odd ε (head odd i))).det := by
  rw [Matrix.det_fin_three]
  simp only [columns, rest_head₀, rest_head₁, rest_head₂, firstAdjust, secondAdjust,
    PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, axis_coords]
  norm_num
  have hB (i : Fin 3) : |slopeSum odd i| ≤ 42 :=
    (abs_coordinate_le_norm (slopeSum odd) i).trans (slopeSum_norm odd)
  have hP : slopeSum odd 0 * slopeSum odd 1 ≤ 1764 := by
    calc
      _ ≤ |slopeSum odd 0 * slopeSum odd 1| := le_abs_self _
      _ = |slopeSum odd 0| * |slopeSum odd 1| := abs_mul _ _
      _ ≤ 42*42 := mul_le_mul (hB 0) (hB 1) (abs_nonneg _) (by positivity)
      _ = 1764 := by norm_num
  have hε₂ := mul_le_mul_of_nonneg_left hsmall hε.le
  have hε₃ := mul_le_mul_of_nonneg_right hsmall (by norm_num : (0:ℝ) ≤ 1/10000)
  have hprod := mul_le_mul_of_nonneg_left hP (sq_nonneg ε)
  have hfirst : (1/2 : ℝ) ≤ 1+ε-ε^2*(slopeSum odd 0 * slopeSum odd 1) := by
    nlinarith only [hε.le, hε₂, hε₃, hprod]
  have hsecond : 1 ≤ 1+2*ε := by linarith [hε.le]
  have h := mul_le_mul hfirst hsecond (by norm_num) (show 0 ≤ 1+ε-ε^2*(slopeSum odd 0 * slopeSum odd 1) by linarith)
  nlinarith only [h]

def perimeter (odd : Bool) (ε : ℝ) : ℝ := ∑ i, ‖rest odd ε i‖

private theorem count_pos (odd : Bool) : 0 < (count odd : ℝ) := by cases odd <;> norm_num [count]

private theorem count_le (odd : Bool) : (count odd : ℝ) ≤ 7 := by cases odd <;> norm_num [count]

theorem perimeter_margin {ε : ℝ} (hε : 0 ≤ ε) (odd : Bool) :
    |perimeter odd ε - count odd| ≤ (count odd : ℝ) * (100*ε) := by
  have hcount : (count odd : ℝ) = ∑ _ : Fin (count odd), (1 : ℝ) := by simp
  conv_lhs => rw [hcount, perimeter, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hS := Finset.sum_le_sum (s := Finset.univ) fun i _ => rest_length (odd := odd) ε hε i
  simpa using hS

private theorem perimeter_bounds {ε : ℝ} (hε : 0 ≤ ε) (hsmall : ε ≤ 1/10000) (odd : Bool) :
    (count odd : ℝ)/2 ≤ perimeter odd ε ∧ perimeter odd ε ≤ 14 := by
  have h := abs_le.mp (perimeter_margin hε odd)
  have hm := mul_le_mul_of_nonneg_left hsmall (count_pos odd).le
  constructor
  · nlinarith only [h.1, hm, (count_pos odd).le]
  · nlinarith only [h.2, hm, count_le odd]

def normalized (odd : Bool) (ε : ℝ) : Shell (count odd) := (perimeter odd ε)⁻¹ • rest odd ε

theorem normalized_sum (odd : Bool) (ε : ℝ) : ∑ i, normalized odd ε i = 0 := by
  simp only [normalized, Pi.smul_apply, ← Finset.smul_sum, rest_sum, smul_zero]

theorem normalized_perimeter {ε : ℝ} (hε : 0 ≤ ε) (hsmall : ε ≤ 1/10000) (odd : Bool) :
    ∑ i, ‖normalized odd ε i‖ = 1 := by
  have h : 0 < perimeter odd ε := (half_pos (count_pos odd)).trans_le (perimeter_bounds hε hsmall odd).1
  simp only [normalized, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h),
    ← Finset.mul_sum, ← show perimeter odd ε = ∑ i, ‖rest odd ε i‖ from rfl,
    inv_mul_cancel₀ h.ne']

theorem normalized_squared_gap {ε : ℝ} (hε : 0 < ε) (hsmall : ε ≤ 1/10000)
    {i j : Fin (count odd)} (hij : i < j) :
    ε / 196 ≤ ‖normalized odd ε j‖^2 - ‖normalized odd ε i‖^2 := by
  let S := perimeter odd ε
  obtain ⟨hlo, hhi⟩ := perimeter_bounds hε.le hsmall odd
  have hS : 0 < S := (half_pos (count_pos odd)).trans_le hlo
  have hs : S^2 ≤ 196 := by nlinarith only [hhi, hS.le]
  change ε/196 ≤ ‖S⁻¹ • rest odd ε j‖^2 - ‖S⁻¹ • rest odd ε i‖^2
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hS), ← mul_sub]
  calc
    ε/196 ≤ ε/S^2 := div_le_div_of_nonneg_left hε.le (sq_pos_of_pos hS) hs
    _ = (S⁻¹)^2 * ε := by rw [inv_pow, div_eq_inv_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (rest_squared_gap hε hsmall hij) (sq_nonneg _)

theorem normalized_determinant {ε : ℝ} (hε : 0 < ε) (hsmall : ε ≤ 1/10000) :
    (1/6000 : ℝ) ≤ (columns (fun i => normalized odd ε (head odd i))).det := by
  let S := perimeter odd ε
  obtain ⟨hlo, hhi⟩ := perimeter_bounds hε.le hsmall odd
  have hS : 0 < S := (half_pos (count_pos odd)).trans_le hlo
  have hprod : (1/6000 : ℝ) * S^3 ≤ 1/2 := by
    have hh : S^3 ≤ (14 : ℝ)^3 := pow_le_pow_left₀ hS.le hhi 3
    linarith
  rw [show columns (fun i => normalized odd ε (head odd i)) =
    S⁻¹ • columns (fun i => rest odd ε (head odd i)) by rfl, Matrix.det_smul]
  norm_num only [Fintype.card_fin, inv_pow]
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ (pow_pos hS 3)).mpr (hprod.trans (rest_determinant hε hsmall))

theorem normalized_length {ε : ℝ} (hε : 0 ≤ ε) (hsmall : ε ≤ 1/10000)
    (i : Fin (count odd)) :
    |(count odd : ℝ) * ‖normalized odd ε i‖ - 1| ≤ 400*ε := by
  let S := perimeter odd ε
  let N : ℝ := count odd
  have hN : 0 < N := count_pos odd
  have hlo : N/2 ≤ S := (perimeter_bounds hε hsmall odd).1
  have hS := (half_pos hN).trans_le hlo
  have hmean : |S/N-1| ≤ 100*ε := by
    rw [show S/N-1 = (S-N)/N by field_simp]
    rw [abs_div, abs_of_pos hN]
    exact (div_le_iff₀ hN).mpr (by simpa [mul_comm] using perimeter_margin hε odd)
  have hd : |‖rest odd ε i‖ - S/N| ≤ 200*ε := by
    rw [show ‖rest odd ε i‖ - S/N = (‖rest odd ε i‖ - 1) - (S/N - 1) by ring]
    linarith only [(abs_sub _ _).trans (add_le_add (rest_length ε hε i) hmean)]
  have hr : 0 ≤ N/S := div_nonneg hN.le hS.le
  have hratio : N/S ≤ 2 := (div_le_iff₀ hS).mpr (by linarith)
  change |N * ‖S⁻¹ • rest odd ε i‖ - 1| ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hS),
    show N * (S⁻¹ * ‖rest odd ε i‖) - 1 = (N/S) * (‖rest odd ε i‖ - S/N) by field_simp,
    abs_mul, abs_of_nonneg hr]
  nlinarith only [mul_le_mul hratio hd (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]

def physicalSeed (c : Constants) (e : ℝ) (odd : Bool) (ε : ℝ) : Shell (count odd) :=
  (e/c.length) • normalized odd ε

theorem physicalSeed_read (c : Constants) {e ε : ℝ} (he : 0 < e) (hε : 0 ≤ ε)
    (hsmall : ε ≤ 1/10000) (odd : Bool) :
    Body.momentum c (physicalSeed c e odd ε) = 0 ∧
    Body.energy c (physicalSeed c e odd ε) = e ∧
    BindingRanges.shape (physicalSeed c e odd ε) = normalized odd ε := by
  have hL : 0 < e/c.length := div_pos he (length_pos c)
  have hfreq (i : Fin (count odd)) : frequency c (physicalSeed c e odd ε i) = e * ‖normalized odd ε i‖ := by
    simp only [physicalSeed, frequency, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hL]
    field_simp [(length_pos c).ne']
  have hsum : ∑ i, physicalSeed c e odd ε i = 0 := by
    simp only [physicalSeed, Pi.smul_apply, ← Finset.smul_sum, normalized_sum, smul_zero]
  have hcent : BindingRanges.centred (physicalSeed c e odd ε) = physicalSeed c e odd ε := by
    funext i
    simp [BindingRanges.centred, hsum]
  refine ⟨by simp [Body.momentum, hsum], ?_, ?_⟩
  · simp only [Body.energy, hfreq, ← Finset.mul_sum, normalized_perimeter hε hsmall, mul_one]
  · funext i
    simp only [BindingRanges.shape, hcent]
    simp only [physicalSeed, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos hL, ← Finset.mul_sum, normalized_perimeter hε hsmall, mul_one, smul_smul,
      inv_mul_cancel₀ hL.ne', one_smul]

theorem physicalSeed_frequency (c : Constants) {e ε : ℝ} (he : 0 < e) (hε : 0 ≤ ε)
    (hsmall : ε ≤ 1/10000) (i : Fin (count odd)) :
    |frequency c (physicalSeed c e odd ε i) - e/count odd| ≤ (e/count odd) * (400*ε) := by
  have hN := count_pos odd
  have hL := div_pos he (length_pos c)
  rw [show frequency c (physicalSeed c e odd ε i) = e * ‖normalized odd ε i‖ by
    simp only [physicalSeed, frequency, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hL]
    field_simp [(length_pos c).ne']]
  rw [show e * ‖normalized odd ε i‖ - e/count odd =
    (e/count odd) * ((count odd : ℝ) * ‖normalized odd ε i‖ - 1) by field_simp,
    abs_mul, abs_of_pos (div_pos he hN)]
  exact mul_le_mul_of_nonneg_left (normalized_length hε hsmall i) (div_nonneg he.le hN.le)

end QG.Scalar.Microscopic.StoredAngularExplicitSeeds
