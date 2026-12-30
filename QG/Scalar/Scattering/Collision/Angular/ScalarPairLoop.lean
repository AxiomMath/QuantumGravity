import QG.Scalar.Scattering.Collision.Angular.ScalarChargeIntegrability

/-! Bounds for the exact scalar one-loop input with a positive angular floor. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel

def scalarLoopLogBound (ξ η μ : ℝ) : ℝ :=
  |Real.log ξ| + Real.log η⁻¹ + |Real.log (μ ^ 2)| + Real.pi

theorem scalarLoopLogBound_nonneg {ξ η μ : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) :
    0 ≤ scalarLoopLogBound ξ η μ := by
  have hlog := Real.log_nonneg ((one_le_inv₀ hη).2 hη₁)
  unfold scalarLoopLogBound
  positivity

/-- Bound the prescribed complex loop input, including the phase and the real contact.
The floor is any positive lower bound for the angular fraction (r(1-r)). -/
theorem norm_loopInput_le_fraction_floor {ξ r η μ : ℝ} (contact : ℝ)
    (hξ : 0 < ξ) (hr : r ∈ Set.Ioo 0 1) (hη : 0 < η) (hf : η ≤ r * (1 - r))
    (hμ : 0 < μ) :
    ‖loopInput ξ r μ contact‖ ≤
      (ξ ^ 2 / (r * (1 - r))) *
        (1152 * (scalarLoopLogBound ξ η μ) ^ 2 +
          96 * scalarLoopLogBound ξ η μ + 3 * |contact|) := by
  let d := r * (1 - r)
  let H := scalarLoopLogBound ξ η μ
  have hd : 0 < d := hη.trans_le hf
  have hdr : d ≤ r := mul_le_of_le_one_right hr.1.le (by linarith [hr.1])
  have hdR : d ≤ 1 - r := mul_le_of_le_one_left (by linarith [hr.2]) hr.2.le
  have hd₁ : d ≤ 1 := hdr.trans hr.2.le
  have hH : 0 ≤ H := scalarLoopLogBound_nonneg hη (hf.trans hd₁)
  let a : Fin 3 → ℝ := ![ξ, -ξ * r, -ξ * (1 - r)]
  let b : Fin 3 → ℝ := ![1, r, 1 - r]
  have hb_le (i : Fin 3) : b i ≤ 1 := by
    fin_cases i <;> simp [b] <;> linarith [hr.1, hr.2]
  have hb_ge (i : Fin 3) : η ≤ b i := by
    fin_cases i
    · exact hf.trans hd₁
    · exact hf.trans hdr
    · exact hf.trans hdR
  have hb_pos (i : Fin 3) : 0 < b i := hη.trans_le (hb_ge i)
  have ha (i : Fin 3) : |a i| = ξ * b i := by
    fin_cases i <;> simp [a, b, abs_mul, abs_of_pos hξ, abs_of_pos hr.1,
      abs_of_pos (sub_pos.mpr hr.2)]
  have ha_le (i : Fin 3) : |a i| ≤ ξ := by
    rw [ha]
    exact mul_le_of_le_one_right hξ.le (hb_le i)
  have hsq (i : Fin 3) : a i ^ 2 ≤ ξ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (ha_le i) 2
  have hfour (i : Fin 3) : a i ^ 4 ≤ ξ ^ 4 := by
    calc
      a i ^ 4 = (a i ^ 2) ^ 2 := by ring
      _ ≤ (ξ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (hsq i) 2
      _ = ξ ^ 4 := by ring
  have hprod (i j : Fin 3) (hij : i < j) : ξ ^ 2 * d ≤ |a i| * |a j| := by
    rw [ha, ha, show ξ * b i * (ξ * b j) = ξ ^ 2 * (b i * b j) by ring]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    fin_cases i <;> fin_cases j <;> try contradiction
    · change d ≤ 1 * r
      simpa only [one_mul] using hdr
    · change d ≤ 1 * (1 - r)
      simpa only [one_mul] using hdR
    · exact le_rfl
  let L (i : Fin 3) : ℂ :=
    (Real.log (|a i| / μ ^ 2) : ℂ) - if 0 < a i then Complex.I * Real.pi else 0
  let A (i j : Fin 3) : ℝ := (a i ^ 4 + a j ^ 4) / (8 * a i * a j)
  let B (i : Fin 3) : ℝ :=
    (163 * (a (i + 1) ^ 2 + a (i + 2) ^ 2) + 43 * a (i + 1) * a (i + 2)) / 960
  have hL (i : Fin 3) : ‖L i‖ ≤ H := by
    have hlogb : |Real.log (b i)| ≤ Real.log η⁻¹ := by
      rw [abs_of_nonpos (Real.log_nonpos (hb_pos i).le (hb_le i)), Real.log_inv]
      linarith [Real.log_le_log hη (hb_ge i)]
    have hlog : |Real.log (|a i| / μ ^ 2)| ≤
        |Real.log ξ| + Real.log η⁻¹ + |Real.log (μ ^ 2)| := by
      rw [ha, Real.log_div (mul_pos hξ (hb_pos i)).ne' (pow_pos hμ 2).ne',
        Real.log_mul hξ.ne' (hb_pos i).ne']
      exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add le_rfl hlogb)) le_rfl)
    have hbranch : ‖(if 0 < a i then Complex.I * (Real.pi : ℂ) else 0)‖ ≤ Real.pi := by
      split
      · simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le]
      · simpa using Real.pi_pos.le
    unfold L
    exact (norm_sub_le _ _).trans (add_le_add (by
      rwa [Complex.norm_real, Real.norm_eq_abs]) hbranch)
  have hA (i j : Fin 3) (hij : i < j) : |A i j| ≤ 2 * (ξ ^ 2 / d) := by
    have hN : 0 ≤ a i ^ 4 + a j ^ 4 := by positivity
    have hd' : 0 < ξ ^ 2 * d := mul_pos (pow_pos hξ _) hd
    have hD : ξ ^ 2 * d ≤ 8 * |a i| * |a j| := by
      calc
        _ ≤ |a i| * |a j| := hprod i j hij
        _ ≤ 8 * |a i| * |a j| := by
          rw [mul_assoc]
          exact le_mul_of_one_le_left (by positivity) (by norm_num)
    dsimp only [A]
    rw [abs_div, abs_of_nonneg hN, abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (8 : ℝ))]
    calc
      _ ≤ (2 * ξ ^ 4) / (8 * |a i| * |a j|) :=
        div_le_div_of_nonneg_right (by linarith [hfour i, hfour j]) (by positivity)
      _ ≤ (2 * ξ ^ 4) / (ξ ^ 2 * d) := div_le_div_of_nonneg_left (by positivity) hd' hD
      _ = 2 * (ξ ^ 2 / d) := by field_simp [hξ.ne']
  have hB (i : Fin 3) : |B i| ≤ ξ ^ 2 := by
    let j := i + 1
    let k := i + 2
    have hprod' : |a j| * |a k| ≤ ξ ^ 2 := by
      rw [pow_two]
      exact mul_le_mul (ha_le j) (ha_le k) (abs_nonneg _) hξ.le
    change |(163 * (a j ^ 2 + a k ^ 2) + 43 * a j * a k) / 960| ≤ _
    rw [abs_div, abs_of_nonneg (by norm_num : 0 ≤ (960 : ℝ))]
    apply (div_le_iff₀ (by norm_num : 0 < (960 : ℝ))).2
    calc
      _ ≤ |163 * (a j ^ 2 + a k ^ 2)| + |43 * a j * a k| := abs_add_le _ _
      _ = 163 * (a j ^ 2 + a k ^ 2) + 43 * (|a j| * |a k|) := by
        rw [abs_of_nonneg (by positivity : 0 ≤ 163 * (a j ^ 2 + a k ^ 2)), abs_mul,
          abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (43 : ℝ)), mul_assoc 43]
      _ ≤ ξ ^ 2 * 960 := by linarith [hsq j, hsq k, sq_nonneg ξ]
  let F (i j : Fin 3) : ℂ := if i < j then (A i j : ℂ) * (L i - L j) ^ 2 else 0
  let T := 2 * (ξ ^ 2 / d) * (2 * H) ^ 2
  have hF (i j : Fin 3) : ‖F i j‖ ≤ T := by
    unfold F
    split
    · rename_i hij
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have hsub : ‖L i - L j‖ ≤ 2 * H := (norm_sub_le _ _).trans
        ((add_le_add (hL i) (hL j)).trans_eq (by ring))
      exact mul_le_mul (hA i j hij) (pow_le_pow_left₀ (norm_nonneg _) hsub 2)
        (sq_nonneg _) (by positivity)
    · simp only [norm_zero]
      dsimp only [T]
      positivity
  have hsumF : ‖∑ i : Fin 3, ∑ j : Fin 3, F i j‖ ≤ 9 * T := by
    calc
      _ ≤ ∑ i : Fin 3, ‖∑ j : Fin 3, F i j‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, T := Finset.sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hF i j)
      _ = _ := by norm_num [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  have hsumB : ‖∑ i : Fin 3, (B i : ℂ) * L i‖ ≤ 3 * (ξ ^ 2 * H) := by
    calc
      _ ≤ ∑ i : Fin 3, ‖(B i : ℂ) * L i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 3, ξ ^ 2 * H := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hB i) (hL i) (norm_nonneg _) (sq_nonneg _)
      _ = _ := by simp
  have hsumA : |∑ i : Fin 3, a i ^ 2| ≤ 3 * ξ ^ 2 := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc
      _ ≤ ∑ _i : Fin 3, ξ ^ 2 := Finset.sum_le_sum fun i _ => hsq i
      _ = _ := by simp
  change ‖(-16 : ℂ) * (∑ i : Fin 3, ∑ j : Fin 3, F i j) -
    32 * (∑ i : Fin 3, (B i : ℂ) * L i) + (contact : ℂ) * (∑ i : Fin 3, a i ^ 2 : ℝ)‖ ≤ _
  have hξd : ξ ^ 2 ≤ ξ ^ 2 / d :=
    (le_div_iff₀ hd).2 (mul_le_of_le_one_right (sq_nonneg _) hd₁)
  calc
    _ ≤ ‖(-16 : ℂ) * (∑ i : Fin 3, ∑ j : Fin 3, F i j)‖ +
        ‖32 * (∑ i : Fin 3, (B i : ℂ) * L i)‖ +
        ‖(contact : ℂ) * (∑ i : Fin 3, a i ^ 2 : ℝ)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ 16 * (9 * T) + 32 * (3 * (ξ ^ 2 * H)) + |contact| * (3 * ξ ^ 2) := by
      simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      gcongr
    _ ≤ 16 * (9 * T) + 32 * (3 * ((ξ ^ 2 / d) * H)) + |contact| * (3 * (ξ ^ 2 / d)) := by
      gcongr
    _ = _ := by dsimp only [T, H, d]; ring

end QG.Scalar.Scattering
