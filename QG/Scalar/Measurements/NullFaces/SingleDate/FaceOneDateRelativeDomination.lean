import QG.ScalarModel.Information
import QG.Witness.Squares

/-! Canonical relative information under positive normal domination. -/

noncomputable section
open InnerProductSpace
open scoped Classical ComplexConjugate InnerProductSpace ComplexOrder ENNReal

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Recognition QG.Witness

variable {H : Hilbert}

private theorem rankOne_read_re (ρ : State H) (w : H.E) :
    (ρ.read (rankOne ℂ w w)).re = ∑' j, ‖⟪ρ.vec j, w⟫_ℂ‖ ^ 2 := by
  rw [Density.read]
  simp only [diagonalSquares, ← Complex.ofReal_tsum, Complex.ofReal_re]
  exact tsum_congr fun j => congrArg (· ^ 2) (norm_inner_symm w (ρ.vec j))

private theorem column_bound (ρ σ : State H) {a : ℝ}
    (h : ∀ B : Op H, 0 ≤ B → (ρ.read B).re ≤ a * (σ.read B).re)
    (i : ℕ) (w : H.E) :
    ‖⟪ρ.vec i, w⟫_ℂ‖ ^ 2 ≤ a * ∑' j, ‖⟪σ.vec j, w⟫_ℂ‖ ^ 2 := by
  have hs : Summable (fun j => ‖⟪ρ.vec j, w⟫_ℂ‖ ^ 2) := by
    simpa only [norm_inner_symm w] using rowSquares ρ.trace_one.summable w
  apply (hs.le_tsum i (fun j _ => sq_nonneg _)).trans
  have hpos : (rankOne ℂ w w : Op H).IsPositive := isPositive_rankOne_self w
  simpa only [rankOne_read_re] using h (rankOne ℂ w w) (ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos)

private def columnCoeff (σ : State H) (x : H.E) (j : ℕ) : ℂ :=
  ((wt σ j)⁻¹ : ℝ) • ⟪σ.vec j, x⟫_ℂ

private theorem columnCoeff_mul_weight (σ : State H) (x : H.E) (j : ℕ) :
    columnCoeff σ x j * (wt σ j : ℂ) = ⟪σ.vec j, x⟫_ℂ := by
  have hwt : 0 ≤ wt σ j := sq_nonneg _
  rcases hwt.eq_or_lt with hz | hp
  · have hv : σ.vec j = 0 := by
      have hq : ‖σ.vec j‖ ^ 2 = 0 := hz.symm
      simpa using hq
    simp [columnCoeff, ← hz, hv]
  · rw [columnCoeff, Complex.real_smul, mul_right_comm, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hp.ne', Complex.ofReal_one, one_mul]

private theorem columnCoeff_norm_sq (ρ σ : State H) (i j : ℕ) :
    ‖columnCoeff σ (ρ.vec i) j‖ ^ 2 = crossWeight ρ σ i j / wt σ j := by
  rw [columnCoeff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (show 0 ≤ wt σ j from sq_nonneg _)),
    mul_pow, norm_inner_symm (σ.vec j) (ρ.vec i)]
  unfold crossWeight
  ring

private theorem inner_columns_sum (σ : State H)
    (hσ : ∀ i j, i ≠ j → ⟪σ.vec i, σ.vec j⟫_ℂ = 0) (F : Finset ℕ) (c : ℕ → ℂ) (j : ℕ) :
    ⟪σ.vec j, ∑ k ∈ F, c k • σ.vec k⟫_ℂ =
      if j ∈ F then c j * (wt σ j : ℂ) else 0 := by
  rw [inner_sum]
  by_cases hj : j ∈ F
  · rw [Finset.sum_eq_single j, ite_eq_left hj, inner_smul_right, inner_self_eq_norm_sq_to_K]
    · simp only [wt, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
    · intro k _ hkj
      rw [inner_smul_right, hσ j k hkj.symm, mul_zero]
    · exact fun h => (h hj).elim
  · rw [ite_eq_right hj]
    exact Finset.sum_eq_zero fun k hk => by
      rw [inner_smul_right, hσ j k (fun h => hj (h.symm ▸ hk)), mul_zero]

private theorem inverse_column_test (σ : State H) (x : H.E) (j : ℕ) :
    ⟪x, (((wt σ j)⁻¹ : ℝ) • columnCoeff σ x j) • σ.vec j⟫_ℂ =
      (‖columnCoeff σ x j‖ ^ 2 : ℝ) := by
  rw [inner_smul_right, Complex.real_smul]
  have hc : ((wt σ j)⁻¹ : ℂ) * ⟪x, σ.vec j⟫_ℂ = conj (columnCoeff σ x j) := by
    rw [columnCoeff, Complex.real_smul, map_mul, Complex.conj_ofReal, inner_conj_symm,
      Complex.ofReal_inv]
  rw [mul_comm _ (columnCoeff σ x j), mul_assoc, Complex.ofReal_inv, hc,
    Complex.mul_conj', Complex.ofReal_pow]

set_option maxHeartbeats 400000 in
/-- The reciprocal spectral moment of each actual input column, uniformly over finite subsets
of any orthogonal comparison presentation. Division at a zero comparison weight is zero. -/
theorem finite_reciprocalMoment_le (ρ σ : State H) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ B : Op H, 0 ≤ B → (ρ.read B).re ≤ a * (σ.read B).re)
    (hσ : ∀ i j, i ≠ j → ⟪σ.vec i, σ.vec j⟫_ℂ = 0) (i : ℕ) (F : Finset ℕ) :
    (∑ j ∈ F, crossWeight ρ σ i j / wt σ j) ≤ a := by
  let c := columnCoeff σ (ρ.vec i)
  let v : H.E := ∑ j ∈ F, (((wt σ j)⁻¹ : ℝ) • c j) • σ.vec j
  let S := ∑ j ∈ F, ‖c j‖ ^ 2
  have hSv : ⟪ρ.vec i, v⟫_ℂ = (S : ℂ) := by
    simp only [v, S, c, inner_sum, inverse_column_test, Complex.ofReal_sum]
  have hentry (j : ℕ) : ⟪σ.vec j, v⟫_ℂ = if j ∈ F then c j else 0 := by
    change ⟪σ.vec j, ∑ k ∈ F, (((wt σ k)⁻¹ : ℝ) • c k) • σ.vec k⟫_ℂ = _
    rw [inner_columns_sum σ hσ]
    by_cases hj : j ∈ F
    · rw [ite_eq_left hj, ite_eq_left hj, Complex.real_smul, mul_right_comm,
        ← Complex.ofReal_mul]
      rcases (sq_nonneg ‖σ.vec j‖).eq_or_lt with hz | hp
      · have hz' : wt σ j = 0 := hz.symm
        simp [c, columnCoeff, hz']
      · rw [inv_mul_cancel₀ (show wt σ j ≠ 0 from ne_of_gt hp), Complex.ofReal_one, one_mul]
    · simp [hj]
  have hmass : (∑' j, ‖⟪σ.vec j, v⟫_ℂ‖ ^ 2) = S := by
    simp_rw [hentry, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    rw [tsum_eq_sum (s := F) (fun j hj => ite_eq_right hj)]
    exact Finset.sum_congr rfl fun j hj => ite_eq_left hj
  have hineq := column_bound ρ σ h i v
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hSv, Complex.norm_real, Real.norm_of_nonneg hS, hmass] at hineq
  have hle : S ≤ a := by
    rcases hS.eq_or_lt with hzero | hpos
    · rw [← hzero]
      exact ha
    · exact le_of_mul_le_mul_right (by simpa only [pow_two] using hineq) hpos
  simpa only [S, c, columnCoeff_norm_sq] using hle

private theorem coeff_inner_eq_crossWeight (ρ σ : State H) (i j : ℕ) :
    columnCoeff σ (ρ.vec i) j * ⟪ρ.vec i, σ.vec j⟫_ℂ = (crossWeight ρ σ i j : ℂ) := by
  rw [columnCoeff, Complex.real_smul, mul_assoc, ← inner_conj_symm (ρ.vec i) (σ.vec j),
    Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    crossWeight, norm_inner_symm (ρ.vec i) (σ.vec j), div_eq_mul_inv, mul_comm]

set_option maxHeartbeats 500000 in
/-- Positive domination forces the whole trace mass in each input column to be supported on
the comparison columns. No finite-dimensional assumption is used. -/
theorem crossWeight_hasSum_of_domination (ρ σ : State H) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ B : Op H, 0 ≤ B → (ρ.read B).re ≤ a * (σ.read B).re)
    (hσ : ∀ i j, i ≠ j → ⟪σ.vec i, σ.vec j⟫_ℂ = 0) (i : ℕ) :
    HasSum (crossWeight ρ σ i) (wt ρ i) := by
  let x := ρ.vec i
  let c := columnCoeff σ x
  have hc : Summable (fun j => ‖c j‖ ^ 2) := by
    apply summable_of_sum_le (c := a) (fun j => sq_nonneg ‖c j‖)
    intro F
    simpa only [c, x, columnCoeff_norm_sq] using finite_reciprocalMoment_le ρ σ ha h hσ i F
  have hv : Summable (fun j => c j • σ.vec j) := by
    refine Summable.of_norm_bounded (hc.add σ.trace_one.summable) fun j => ?_
    change ‖c j • σ.vec j‖ ≤ ‖c j‖ ^ 2 + ‖σ.vec j‖ ^ 2
    rw [norm_smul]
    nlinarith [sq_nonneg (‖c j‖ - ‖σ.vec j‖)]
  let y := ∑' j, c j • σ.vec j
  have hy (j : ℕ) : ⟪σ.vec j, y⟫_ℂ = ⟪σ.vec j, x⟫_ℂ := by
    change innerSL ℂ (σ.vec j) (∑' k, c k • σ.vec k) = _
    rw [(innerSL ℂ (σ.vec j)).map_tsum hv]
    change (∑' k, ⟪σ.vec j, c k • σ.vec k⟫_ℂ) = _
    rw [tsum_eq_single j]
    · rw [inner_smul_right]
      simpa only [wt, Complex.ofReal_pow, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_eq_complex_ofReal] using columnCoeff_mul_weight σ x j
    · intro k hkj
      rw [inner_smul_right, hσ j k hkj.symm, mul_zero]
  have horth : ⟪x, x - y⟫_ℂ = 0 := by
    have hb := column_bound ρ σ h i (x - y)
    change ‖⟪x, x - y⟫_ℂ‖ ^ 2 ≤ _ at hb
    simp only [inner_sub_right, hy, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      tsum_zero, mul_zero] at hb
    rw [inner_sub_right]
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (⟪x, x⟫_ℂ - ⟪x, y⟫_ℂ)])
  have hyread : ⟪x, y⟫_ℂ = (wt ρ i : ℂ) := by
    rw [inner_sub_right, sub_eq_zero] at horth
    rw [← horth]
    simp only [x, wt, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      Complex.ofReal_pow]
  apply Complex.hasSum_ofReal.mp
  have hm := (innerSL ℂ x).hasSum hv.hasSum
  rw [show (innerSL ℂ x) (∑' j, c j • σ.vec j) = (wt ρ i : ℂ) from hyread] at hm
  exact hm.congr_fun fun j =>
    ((inner_smul_right x (σ.vec j) (c j)).trans (coeff_inner_eq_crossWeight ρ σ i j)).symm

private theorem crossWeight_nonneg (ρ σ : State H) (i j : ℕ) :
    0 ≤ crossWeight ρ σ i j := div_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem log_crossWeight_le (ρ σ : State H) {a : ℝ} (ha : 0 < a) (i j : ℕ) :
    crossWeight ρ σ i j * (Real.log (wt ρ i) - Real.log (wt σ j)) + crossWeight ρ σ i j ≤
      crossWeight ρ σ i j * Real.log a + (wt ρ i / a) * (crossWeight ρ σ i j / wt σ j) := by
  have hp : 0 ≤ wt ρ i := sq_nonneg _
  have hq : 0 ≤ wt σ j := sq_nonneg _
  rcases hp.eq_or_lt with hp | hp
  · have hv : ρ.vec i = 0 := by
      have he : ‖ρ.vec i‖ ^ 2 = 0 := hp.symm
      simpa using he
    simp [crossWeight, hv]
  rcases hq.eq_or_lt with hq | hq
  · simp [crossWeight, ← hq]
  have hl := Real.log_le_sub_one_of_pos (div_pos hp (mul_pos ha hq))
  rw [Real.log_div hp.ne' (mul_ne_zero ha.ne' hq.ne'), Real.log_mul ha.ne' hq.ne'] at hl
  have hm := mul_le_mul_of_nonneg_left hl (crossWeight_nonneg ρ σ i j)
  have he : crossWeight ρ σ i j * (wt ρ i / (a * wt σ j)) =
      (wt ρ i / a) * (crossWeight ρ σ i j / wt σ j) := by
    field_simp
  rw [mul_sub, mul_sub, mul_add, he] at hm
  linarith

private theorem ofReal_add_le_ofReal_neg_add {d w e : ℝ}
    (hw : 0 ≤ w) (he : 0 ≤ e) (h : d + w ≤ e) :
    ENNReal.ofReal d + ENNReal.ofReal w ≤ ENNReal.ofReal (-d) + ENNReal.ofReal e := by
  rcases le_total 0 d with hd | hd
  · rw [← ENNReal.ofReal_add hd hw, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hd), zero_add]
    exact ENNReal.ofReal_le_ofReal h
  · rw [ENNReal.ofReal_eq_zero.mpr hd, zero_add, ← ENNReal.ofReal_add (neg_nonneg.mpr hd) he]
    exact ENNReal.ofReal_le_ofReal (by linarith)

set_option maxHeartbeats 600000 in
/-- Every orthogonal comparison presentation obeys the logarithmic domination bound. -/
theorem diagonalRelative_le_log_of_domination (ρ σ : State H) {a : ℝ} (ha : 1 ≤ a)
    (h : ∀ B : Op H, 0 ≤ B → (ρ.read B).re ≤ a * (σ.read B).re)
    (hσ : ∀ i j, i ≠ j → ⟪σ.vec i, σ.vec j⟫_ℂ = 0) :
    diagonalRelative ρ σ ≤ ENNReal.ofReal (Real.log a) := by
  have ha' : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hlog : 0 ≤ Real.log a := Real.log_nonneg ha
  let w (z : ℕ × ℕ) := crossWeight ρ σ z.1 z.2
  let f (z : ℕ × ℕ) := (wt ρ z.1 / a) * (w z / wt σ z.2)
  let D (z : ℕ × ℕ) := w z * (Real.log (wt ρ z.1) - Real.log (wt σ z.2))
  have hw (z) : 0 ≤ w z := crossWeight_nonneg ρ σ z.1 z.2
  have hf (z) : 0 ≤ f z :=
    mul_nonneg (div_nonneg (sq_nonneg _) ha'.le) (div_nonneg (hw z) (sq_nonneg _))
  have hS i := crossWeight_hasSum_of_domination ρ σ ha'.le h hσ i
  have hcont : contained ρ σ := fun i => (hS i).tsum_eq
  have hmassRow (i : ℕ) : (∑' j, ENNReal.ofReal (w (i,j))) = ENNReal.ofReal (wt ρ i) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => hw (i,j)) (hS i).summable, (hS i).tsum_eq]
  have hmass : (∑' z, ENNReal.ofReal (w z)) = 1 := by
    rw [ENNReal.tsum_prod']
    simp only [hmassRow, wt]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) ρ.trace_one.summable,
      ρ.trace_one.tsum_eq, ENNReal.ofReal_one]
  have hfRow (i : ℕ) : (∑' j, ENNReal.ofReal (f (i,j))) ≤ ENNReal.ofReal (wt ρ i) := by
    have hF (F : Finset ℕ) : (∑ j ∈ F, f (i,j)) ≤ wt ρ i := by
      change (∑ j ∈ F, (wt ρ i / a) * (crossWeight ρ σ i j / wt σ j)) ≤ _
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (finite_reciprocalMoment_le ρ σ ha'.le h hσ i F)
        (div_nonneg (sq_nonneg _) ha'.le)).trans_eq (div_mul_cancel₀ _ ha'.ne')
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => hf (i,j))
      (summable_of_sum_le (fun j => hf (i,j)) hF)]
    exact ENNReal.ofReal_le_ofReal (Real.tsum_le_of_sum_le (fun j => hf (i,j)) hF)
  have hfT : (∑' z, ENNReal.ofReal (f z)) ≤ 1 := by
    rw [ENNReal.tsum_prod', ← hmass, ENNReal.tsum_prod']
    exact ENNReal.tsum_le_tsum fun i => (hfRow i).trans_eq (hmassRow i).symm
  have hlogT : (∑' z, ENNReal.ofReal (w z * Real.log a)) = ENNReal.ofReal (Real.log a) := by
    simp_rw [ENNReal.ofReal_mul (hw _)]
    rw [ENNReal.tsum_mul_right, hmass, one_mul]
  have hp (z : ℕ × ℕ) :
      ENNReal.ofReal (D z) + ENNReal.ofReal (w z) ≤ ENNReal.ofReal (-D z) +
        (ENNReal.ofReal (w z * Real.log a) + ENNReal.ofReal (f z)) := by
    rw [← ENNReal.ofReal_add (mul_nonneg (hw z) hlog) (hf z)]
    exact ofReal_add_le_ofReal_neg_add (hw z) (add_nonneg (mul_nonneg (hw z) hlog) (hf z))
      (log_crossWeight_le ρ σ ha' z.1 z.2)
  have hsum := ENNReal.tsum_le_tsum hp
  simp only [ENNReal.tsum_add, hmass, hlogT] at hsum
  have hbound := hsum.trans (add_le_add (le_refl _) (add_le_add (le_refl _) hfT))
  rw [← add_assoc] at hbound
  rw [diagonalRelative, ite_eq_left hcont]
  apply tsub_le_iff_left.mpr
  exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp hbound

/-- Positive normal domination bounds canonical relative information on the original
Hilbert space uniformly for every pair of countable diagonalizations. -/
theorem relative_le_log_of_domination (ρ σ : State H) {a : ℝ} (ha : 1 ≤ a)
    (h : ∀ B : Op H, 0 ≤ B → (ρ.read B).re ≤ a * (σ.read B).re) :
    relative ρ σ ≤ ENNReal.ofReal (Real.log a) := by
  unfold relative
  refine iSup_le fun r => iSup_le fun s => diagonalRelative_le_log_of_domination r.val s.val ha ?_ s.property.2
  intro B hB
  rw [← r.property.1 B, ← s.property.1 B]
  exact h B hB

end QG.Scalar.Laboratory
