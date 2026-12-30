import QG.Scalar.Dynamics.Einstein.Response.ResponseActiveAdmittedMiddle

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH
open private cappedKernel cappedKernel_sum cappedKernel_symm
  from QG.Scalar.Dynamics.Einstein.Response.ResponseActiveAdmittedMiddle

set_option autoImplicit false

/-- A dyadic upper transfer cutoff preserves the weighted square bound
under contractive extractions of a convergent retained series. -/
theorem response_group_schur {H : Hilbert} {D : ℝ} (hD : 1 ≤ D) :
    ∃ K ≥ (0 : ℝ), ∀ (T : ℕ → Op H) (z : ℕ → H.E) {u : H.E} {P : ℝ},
      HasSum z u →
      (∀ I : Finset ℕ, ∑ j ∈ I, (r j ^ (23/15 : ℝ) * ‖z j‖)^2 ≤ P^2) →
      (∀ k v, ‖T k v‖ ≤ ‖v‖) →
      (∀ k j, D * r j < r k → T k (z j) = 0) →
      ∀ I : Finset ℕ, ∑ k ∈ I, (r k ^ (23/15 : ℝ) * ‖T k u‖)^2 ≤ (K*P)^2 := by
  let p : ℝ := 23/15
  let C := D ^ (1 + p)
  let w (k : ℕ) := r k ^ p
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hp : 1 ≤ p := by norm_num [p]
  have hp₀ := zero_le_one.trans hp
  have hC : 1 ≤ C := Real.one_le_rpow hD (by positivity)
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hr (k : ℕ) : 0 < r k := by dsimp only [r]; positivity
  have hw (k : ℕ) : 0 ≤ w k := Real.rpow_nonneg (hr k).le _
  have hK (k j : ℕ) : 0 ≤ cappedKernel k j := by unfold cappedKernel; positivity
  have hK₁ (k j : ℕ) : cappedKernel k j ≤ 1 := by
    unfold cappedKernel
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hRadius (i j : ℕ) (hij : i ≤ j) : cappedKernel i j * r j = r i := by
    have hj : r j = r i * (2 : ℝ)^(j-i) := by
      change (2 : ℝ)^j = (2 : ℝ)^i * (2 : ℝ)^(j-i)
      rw [← pow_add, Nat.add_sub_of_le hij]
    have hKInv : cappedKernel i j = ((2 : ℝ)^(j-i))⁻¹ := by
      simp only [cappedKernel, Nat.sub_eq_zero_of_le hij, Nat.zero_add, one_div, inv_pow]
    rw [hKInv, hj, mul_comm (r i), ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hWeight (k j : ℕ) (hkj : r k ≤ D * r j) : w k ≤ C * cappedKernel k j * w j := by
    rcases le_total k j with h | h
    · calc
        w k = (cappedKernel k j) ^ p * w j := by
          dsimp only [w]
          rw [← Real.mul_rpow (hK k j) (hr j).le, hRadius k j h]
        _ ≤ cappedKernel k j * w j := mul_le_mul_of_nonneg_right
          (Real.rpow_le_self_of_le_one (hK k j) (hK₁ k j) hp) (hw j)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (hK k j) hC) (hw j)
    · have hRatio : 1 ≤ D * cappedKernel k j := by
        apply (mul_le_mul_iff_of_pos_right (hr k)).mp
        rw [one_mul, mul_assoc, cappedKernel_symm k j, hRadius j k h]
        exact hkj
      have hPow : D ^ p * D = C := by
        dsimp only [C]
        rw [Real.rpow_add hD₀, Real.rpow_one, mul_comm]
      calc
        w k ≤ (D * r j) ^ p := Real.rpow_le_rpow (hr k).le hkj hp₀
        _ = D ^ p * w j := Real.mul_rpow hD₀.le (hr j).le
        _ ≤ (D ^ p * (D * cappedKernel k j)) * w j :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Real.rpow_nonneg hD₀.le _) hRatio) (hw j)
        _ = _ := by rw [← mul_assoc, hPow]
  refine ⟨4*C, mul_nonneg (by norm_num) hC₀, ?_⟩
  intro T z u P hSum hSquare hContract hCut I
  let a (j : ℕ) := w j * ‖z j‖
  have ha (j : ℕ) : 0 ≤ a j := mul_nonneg (hw j) (norm_nonneg _)
  have hTerm (k j : ℕ) : w k * ‖T k (z j)‖ ≤ C * (cappedKernel k j * a j) := by
    by_cases h : D * r j < r k
    · rw [hCut k j h, norm_zero, mul_zero]
      exact mul_nonneg hC₀ (mul_nonneg (hK k j) (ha j))
    · calc
        _ ≤ w k * ‖z j‖ := mul_le_mul_of_nonneg_left (hContract k (z j)) (hw k)
        _ ≤ (C * cappedKernel k j * w j) * ‖z j‖ :=
          mul_le_mul_of_nonneg_right (hWeight k j (le_of_not_gt h)) (norm_nonneg _)
        _ = _ := by dsimp only [a]; ring
  have hRow (J : Finset ℕ) (k : ℕ) :
      w k * ‖T k (∑ j ∈ J, z j)‖ ≤ C * ∑ j ∈ J, cappedKernel k j * a j := by
    rw [map_sum]
    calc
      _ ≤ w k * ∑ j ∈ J, ‖T k (z j)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le J _) (hw k)
      _ ≤ ∑ j ∈ J, C * (cappedKernel k j * a j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => hTerm k j
      _ = _ := (Finset.mul_sum ..).symm
  have hCauchy (J : Finset ℕ) (k : ℕ) :
      (∑ j ∈ J, cappedKernel k j * a j)^2 ≤ 4 * ∑ j ∈ J, cappedKernel k j * (a j)^2 := by
    calc
      _ ≤ (∑ j ∈ J, cappedKernel k j) * (∑ j ∈ J, cappedKernel k j * (a j)^2) :=
        Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul J (fun j _ => hK k j)
          (fun j _ => mul_nonneg (hK k j) (sq_nonneg _)) (fun j _ => le_of_eq (by ring))
      _ ≤ _ := mul_le_mul_of_nonneg_right (cappedKernel_sum J k)
        (Finset.sum_nonneg fun j _ => mul_nonneg (hK k j) (sq_nonneg _))
  let read (v : H.E) := ∑ k ∈ I, (w k * ‖T k v‖)^2
  have hRead : Continuous read := by dsimp only [read]; fun_prop
  apply le_of_tendsto' ((hRead.tendsto u).comp hSum)
  intro J
  change ∑ k ∈ I, (w k * ‖T k (∑ j ∈ J, z j)‖)^2 ≤ (4*C*P)^2
  calc
    _ ≤ ∑ k ∈ I, C^2 * (4 * ∑ j ∈ J, cappedKernel k j * (a j)^2) := by
      apply Finset.sum_le_sum
      intro k _
      refine (pow_le_pow_left₀ (mul_nonneg (hw k) (norm_nonneg _)) (hRow J k) 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (hCauchy J k) (sq_nonneg C)
    _ = C^2 * (4 * ∑ k ∈ I, ∑ j ∈ J, cappedKernel k j * (a j)^2) := by
      simp only [Finset.mul_sum]
    _ = C^2 * (4 * ∑ j ∈ J, (∑ k ∈ I, cappedKernel k j) * (a j)^2) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ C^2 * (4 * (4 * P^2)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      calc
        _ ≤ ∑ j ∈ J, 4 * (a j)^2 := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (by simpa only [cappedKernel_symm _ j] using cappedKernel_sum I j)
            (sq_nonneg _)
        _ = 4 * ∑ j ∈ J, (a j)^2 := (Finset.mul_sum ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hSquare J) (by norm_num)
    _ = _ := by ring

end QG.Scalar.Fields
