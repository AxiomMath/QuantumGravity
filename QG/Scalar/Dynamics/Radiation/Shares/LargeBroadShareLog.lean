import QG.Scalar.Fields.Newton.Profiles.NewtonProfileJets

/-! Weighted logarithmic continuity of the two colour-share profiles. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open Fields
open private logTransition logTransition_smooth logTransition_left logTransition_right
  logArgument logFactor_eventually_comp plateau_jets affineTransition_left affineFactor_eq
  from QG.Scalar.Fields.Newton.Profiles.NewtonProfileJets

set_option autoImplicit false

private theorem broad_share_weighted_log {q b : ℝ} (hq : 0 < q) (hb : 0 < b) :
    |Real.log (q/b^2)| * Real.sqrt q ≤ 2*(b+q/b) := by
  let s := Real.sqrt q
  let t := s/b
  have hs : 0 < s := Real.sqrt_pos.2 hq
  have hsq : s^2 = q := Real.sq_sqrt hq.le
  have ht : 0 < t := div_pos hs hb
  have hLog : |Real.log t| ≤ t + t⁻¹ := by
    have h := Real.log_le_sub_one_of_pos ht
    have hi := Real.log_le_sub_one_of_pos (inv_pos.2 ht)
    rw [Real.log_inv] at hi
    exact abs_le.2 ⟨by linarith [ht.le], by linarith [(inv_pos.2 ht).le]⟩
  have hRatio : q/b^2 = t^2 := by
    dsimp only [t]
    rw [div_pow, hsq]
  calc
    _ = 2 * |Real.log t| * s := by
      change |Real.log (q/b^2)| * s = _
      rw [hRatio, Real.log_pow, abs_mul]
      norm_num
    _ ≤ 2 * (t+t⁻¹) * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLog (by norm_num)) hs.le
    _ = 2 * (b+s^2/b) := by
      dsimp only [t]
      rw [inv_div]
      field_simp [hs.ne', hb.ne']
      ring
    _ = _ := by rw [hsq]

private theorem broad_share_stage {K : ℝ} (hK : 0 ≤ K)
    (hLip : ∀ x y, |logTransition x - logTransition y| ≤ K*|x-y|)
    {j n : ℝ} (hj : 2 ≤ j) (hn : 2 ≤ n) (hnj : n ≤ 2*j) (hjn : j ≤ 2*n)
    (x : ℝ) : |logTransition (x/Real.log j) - logTransition (x/Real.log n)| ≤ K/Real.log j := by
  have hj₀ : 0 < j := by linarith
  have hn₀ : 0 < n := by linarith
  have hlj : 0 < Real.log j := Real.log_pos (by linarith)
  have hln : 0 < Real.log n := Real.log_pos (by linarith)
  have h₂ : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn
  have hnj' : Real.log n ≤ Real.log 2 + Real.log j := by
    rw [← Real.log_mul (by norm_num) hj₀.ne']
    exact Real.log_le_log hn₀ hnj
  have hjn' : Real.log j ≤ Real.log 2 + Real.log n := by
    rw [← Real.log_mul (by norm_num) hn₀.ne']
    exact Real.log_le_log hj₀ hjn
  have hdiff : |Real.log n - Real.log j| ≤ Real.log 2 :=
    abs_le.2 ⟨by linarith only [hjn'], by linarith only [hnj']⟩
  have hlog₂ : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  by_cases hx : 0 ≤ x
  · rw [logTransition_right (show (-1/4 : ℝ) ≤ x/Real.log j from
      (by norm_num : (-1/4:ℝ) ≤ 0).trans (div_nonneg hx hlj.le)),
      logTransition_right (show (-1/4 : ℝ) ≤ x/Real.log n from
      (by norm_num : (-1/4:ℝ) ≤ 0).trans (div_nonneg hx hln.le)), sub_self, abs_zero]
    exact div_nonneg hK hlj.le
  by_cases hLeft : x/Real.log j ≤ -1/2 ∧ x/Real.log n ≤ -1/2
  · rw [logTransition_left hLeft.1, logTransition_left hLeft.2, sub_self, abs_zero]
    exact div_nonneg hK hlj.le
  have hActive : |x| ≤ Real.log n := by
    rw [abs_of_neg (lt_of_not_ge hx)]
    by_cases hjLeft : x/Real.log j ≤ -1/2
    · have hnRight := lt_of_not_ge (fun hnLeft => hLeft ⟨hjLeft, hnLeft⟩)
      have h := (lt_div_iff₀ hln).mp hnRight
      linarith only [h,hln]
    · have h := (lt_div_iff₀ hlj).mp (lt_of_not_ge hjLeft)
      linarith only [h,hjn',h₂]
  have hArg : |x/Real.log j - x/Real.log n| ≤ 1/Real.log j := by
    have hForm : x/Real.log j - x/Real.log n =
        x*(Real.log n-Real.log j)/(Real.log j*Real.log n) := by
      field_simp [hlj.ne',hln.ne']
    rw [hForm, abs_div, abs_mul, abs_of_pos (mul_pos hlj hln)]
    calc
      _ ≤ Real.log n * Real.log 2 / (Real.log j * Real.log n) :=
        div_le_div_of_nonneg_right (mul_le_mul hActive hdiff (abs_nonneg _) hln.le) (by positivity)
      _ = Real.log 2 / Real.log j := by field_simp [hlj.ne', hln.ne']
      _ ≤ _ := div_le_div_of_nonneg_right hlog₂ hlj.le
  calc
    _ ≤ K * |x/Real.log j-x/Real.log n| := hLip _ _
    _ ≤ K * (1/Real.log j) := mul_le_mul_of_nonneg_left hArg hK
    _ = _ := by ring

/-- Close stage indices and small affine occupations preserve the colour share
up to the indicated weighted logarithmic price. -/
theorem broad_share_log {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) :
    ∃ C ≥ (0:ℝ), ∀ {j n q y b : ℝ}, 2 ≤ j → 2 ≤ n → n ≤ 2*j → j ≤ 2*n →
      0 ≤ q → 0 < b → 0 ≤ y → j^(1/64:ℝ)*y ≤ δ^2/4 →
      let P := newtonColourCut δ a j q y
      let k := newtonColourLogFactor δ a n (b^2)
      |P^2-k^2| * Real.sqrt q ≤ (C/Real.log j) * (b + q/b) := by
  obtain ⟨K,hK,hDeriv⟩ := plateau_jets 1 logTransition_smooth
    (show (-1/2 : ℝ) ≤ -1/4 by norm_num) (fun {_} => logTransition_left)
    (fun {_} => logTransition_right)
  have hK₀ := zero_le_one.trans hK
  have hLip (x y : ℝ) : |logTransition x - logTransition y| ≤ K * |x-y| := by
    have hBound (z : ℝ) (hz : z ∈ (Set.univ : Set ℝ)) : ‖deriv logTransition z‖ ≤ K := by
      simpa only [iteratedDeriv_one] using hDeriv 1 le_rfl z
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _ => logTransition_smooth.differentiable (by simp) z)
      hBound (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ y) (Set.mem_univ x)
  refine ⟨6*K, by positivity, ?_⟩
  intro j n q y b hj hn hnj hjn hq hb _hy hPlateau P k
  have hlj : 0 < Real.log j := Real.log_pos (by linarith)
  have hC : 0 ≤ (6*K)/Real.log j := by positivity
  rcases hq.eq_or_lt with rfl | hq
  · simpa only [Real.sqrt_zero, mul_zero, zero_div, add_zero] using mul_nonneg hC hb.le
  have hδ₂ : 0 < δ^2 := pow_pos hδ 2
  have hAffine (z : ℝ) (hz : j^(1/64:ℝ)*z ≤ δ^2/4) :
      newtonColourAffineFactor δ j z = 1 := by
    rw [affineFactor_eq]
    apply affineTransition_left
    change j^(1/64:ℝ) / δ^2 * z ≤ 1/4
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hδ₂).2 (by linarith only [hz])
  have hAffY := hAffine y hPlateau
  have hAffZero := hAffine 0 (by rw [mul_zero]; positivity)
  unfold newtonColourAffineFactor newtonColourCut at hAffY hAffZero
  rw [ite_eq_left (rfl : (0:ℝ) = 0), one_mul] at hAffY hAffZero
  have hP : P = newtonColourLogFactor δ a j q := by
    dsimp only [P, newtonColourLogFactor, newtonColourCut]
    rw [hAffY, hAffZero]
  have hEval (u : ℝ) {v : ℝ} (hv : 0 < v) :
      newtonColourLogFactor δ a u v = logTransition (Real.log (a*v/δ^2)/Real.log u) :=
    (logFactor_eventually_comp hv.ne').eq_of_nhds
  have hb₂ : 0 < b^2 := pow_pos hb 2
  have hLogDiff : Real.log (a*q/δ^2) - Real.log (a*b^2/δ^2) = Real.log (q/b^2) := by
    rw [Real.log_div (mul_ne_zero ha.ne' hq.ne') hδ₂.ne',
      Real.log_div (mul_ne_zero ha.ne' hb₂.ne') hδ₂.ne', Real.log_div hq.ne' hb₂.ne',
      Real.log_mul ha.ne' hq.ne', Real.log_mul ha.ne' hb₂.ne']
    ring
  let w := newtonColourLogFactor δ a j (b^2)
  have hCharge : |P-w| ≤ (K/Real.log j)*|Real.log (q/b^2)| := by
    rw [hP, hEval j hq, show w = _ from hEval j hb₂]
    refine (hLip _ _).trans_eq ?_
    rw [← sub_div, hLogDiff, abs_div, abs_of_pos hlj]
    ring
  have hStage : |w-k| ≤ K/Real.log j := by
    change |newtonColourLogFactor δ a j (b^2) - newtonColourLogFactor δ a n (b^2)| ≤ _
    rw [hEval j hb₂, hEval n hb₂]
    exact broad_share_stage hK₀ hLip hj hn hnj hjn _
  have hPBound := abs_le.1 (show |P| ≤ 1 from newtonColourCut_bound δ a j q y)
  have hkBound := abs_le.1 (show |k| ≤ 1 from newtonColourCut_bound δ a n (b^2) 0)
  have hSum : |P+k| ≤ 2 := abs_le.2 ⟨by linarith only [hPBound.1,hkBound.1],
    by linarith only [hPBound.2,hkBound.2]⟩
  have hSquare : |P^2-k^2| ≤ 2*|P-k| := by
    rw [show P^2-k^2 = (P-k)*(P+k) by ring, abs_mul, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hSum (abs_nonneg _)
  have hSqrt : Real.sqrt q ≤ b+q/b := by
    rw [show b+q/b = (b^2+q)/b by field_simp [hb.ne']]
    apply (le_div_iff₀ hb).2
    nlinarith [Real.sq_sqrt hq.le, sq_nonneg (Real.sqrt q-b),
      mul_nonneg (Real.sqrt_nonneg q) hb.le]
  have hScale : 0 ≤ K/Real.log j := div_nonneg hK₀ hlj.le
  calc
    _ ≤ (2*(|P-w|+|w-k|))*Real.sqrt q :=
      mul_le_mul_of_nonneg_right (hSquare.trans (mul_le_mul_of_nonneg_left
        (abs_sub_le P w k) (by norm_num))) (Real.sqrt_nonneg _)
    _ ≤ 2 * (((K/Real.log j)*|Real.log (q/b^2)|)*Real.sqrt q +
          (K/Real.log j)*Real.sqrt q) := by
      rw [← add_mul, mul_assoc 2]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (add_le_add hCharge hStage) (Real.sqrt_nonneg q))
        (by norm_num : (0:ℝ) ≤ 2)
    _ ≤ 2 * ((K/Real.log j)*(2*(b+q/b)) + (K/Real.log j)*(b+q/b)) := by
      rw [mul_assoc (K/Real.log j)]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (broad_share_weighted_log hq hb) hScale)
        (mul_le_mul_of_nonneg_left hSqrt hScale)) (by norm_num)
    _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
