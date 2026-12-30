import QG.Scalar.BlackHoles.Records.Memory.Tensor
import QG.Witness.Apparatus

/-! Control the swap comparison on finitely many central columns. -/

noncomputable section

open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Records

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Normalized vacuum columns transfer a vacuum swap estimate to the specified
unitary translates, with the column approximation measured in square sum. -/
theorem stationCentralError {H R : Hilbert} {ι : Type} [Fintype ι]
    (J : Split H H R) (o : H.E) (ho : ‖o‖ = 1)
    (P : ι → Op H) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∃ a : ι → H.E, (∀ j, ‖a j‖ = 1) ∧
      ∀ (W : Unitary R R) (z : ℂ), ‖z‖ = 1 →
      ‖W (J.pair o o) - z • J.pair o o‖ ≤ δ →
      (∀ j, Commute (unitaryOp W) (J.left.pull (P j)) ∧
             Commute (unitaryOp W) (J.right.pull (P j))) →
      ∀ (D C : Unitary H H),
      unitaryOp W * J.left.pull (unitaryOp D) = J.right.pull (unitaryOp D) * unitaryOp W →
      (∀ j, Commute (unitaryOp D) (P j)) → (∀ j, Commute (unitaryOp C) (P j)) →
      ∀ q : ι → ℂ, (∀ j, ‖q j‖ = 1) →
      (∑ j, ‖C (P j o) - q j • P j o‖ ^ 2) ≤ ε ^ 2 →
      Real.sqrt (∑ j, ‖W (J.pair (P j (D (C o))) (a j)) -
        J.pair (z • a j) (P j (D (C o)))‖ ^ 2) ≤ 4 * ε := by
  classical
  let v (j : ι) := P j o
  let c (j : ι) : ℂ := if v j = 0 then 0 else (‖v j‖ : ℂ)⁻¹
  let a (j : ι) : H.E := if v j = 0 then o else c j • v j
  have ha (j : ι) : ‖a j‖ = 1 := by
    by_cases hv : v j = 0
    · simpa only [a, ite_eq_left hv] using ho
    · simp only [a, c, ite_eq_right hv, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg (v j))]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  let B (j : ι) : Op R := c j • (J.left.pull (P j) * J.right.pull (P j))
  have hPair (j : ι) :
      J.pair (v j) (a j) = B j (J.pair o o) ∧ J.pair (a j) (v j) = B j (J.pair o o) := by
    have hB : B j (J.pair o o) = c j • J.pair (v j) (v j) := by
      simp only [B, smul_apply, mul_apply_eq_comp, J.second, J.first, v]
    rw [hB]
    by_cases hv : v j = 0
    · have hc : c j = 0 := ite_eq_left hv
      rw [hc, zero_smul]
      constructor
      · change pairWith J (a j) (v j) = 0
        rw [hv, map_zero]
      · change pairWith (swapLegs J) (a j) (v j) = 0
        rw [hv, map_zero]
    · have hae : a j = c j • v j := ite_eq_right hv
      rw [hae]
      constructor
      · exact map_smul (pairWith (swapLegs J) (v j)) (c j) (v j)
      · exact map_smul (pairWith J (v j)) (c j) (v j)
  let s : ℝ := ∑ j, ‖B j‖ ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg fun j _ => sq_nonneg ‖B j‖
  have hs1 : 0 < 1 + s := by linarith
  let δ := ε / Real.sqrt (1 + s)
  have hδ : 0 < δ := div_pos hε (Real.sqrt_pos.2 hs1)
  have hScale : (1 + s) * δ ^ 2 = ε ^ 2 := by
    change (1 + s) * (ε / Real.sqrt (1 + s)) ^ 2 = ε ^ 2
    rw [div_pow, Real.sq_sqrt hs1.le, mul_div_cancel₀ _ hs1.ne']
  refine ⟨δ, hδ, a, ha, ?_⟩
  intro W z hz hVac hComm D C hSwap hD hC q hq hApprox
  let E (j : ι) : Between H R :=
    (unitaryOp W).comp (pairWith J (a j)) - pairWith (swapLegs J) (z • a j)
  have hE (j : ι) (x : H.E) : E j x = W (J.pair x (a j)) - J.pair (z • a j) x := rfl
  have hZa (j : ι) : ‖z • a j‖ = 1 := by rw [norm_smul, hz, ha, one_mul]
  have hBound (j : ι) (x : H.E) : ‖E j x‖ ≤ 2 * ‖x‖ := calc
    _ ≤ ‖W (J.pair x (a j))‖ + ‖J.pair (z • a j) x‖ := norm_sub_le _ _
    _ = _ := by rw [W.norm_map, pairNorm, pairNorm, ha, hZa, mul_one, one_mul, two_mul]
  have hBase (j : ι) : ‖E j (v j)‖ ≤ ‖B j‖ * δ := by
    have hW : Commute (unitaryOp W) (B j) :=
      ((hComm j).1.mul_right (hComm j).2).smul_right (c j)
    have hEval : W (B j (J.pair o o)) = B j (W (J.pair o o)) :=
      DFunLike.congr_fun hW.eq (J.pair o o)
    have hZ : J.pair (z • a j) (v j) = z • J.pair (a j) (v j) :=
      map_smul (pairWith J (v j)) z (a j)
    rw [hE, hZ, (hPair j).1, (hPair j).2, hEval, ← map_smul, ← map_sub]
    exact ((B j).le_opNorm _).trans (mul_le_mul_of_nonneg_left hVac (norm_nonneg _))
  have hBaseSq : (∑ j, ‖E j (v j)‖ ^ 2) ≤ ε ^ 2 := calc
    _ ≤ ∑ j, ‖B j‖ ^ 2 * δ ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (hBase j)
    _ = s * δ ^ 2 := by rw [Finset.sum_mul]
    _ ≤ (1 + s) * δ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = _ := hScale
  let A := J.right.pull (unitaryOp D)
  have hA : ‖A‖ ≤ 1 := by
    refine (pullNorm J.right.toOperation (unitaryOp D)).trans ?_
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖D x‖ ≤ 1 * ‖x‖
    rw [D.norm_map, one_mul]
  have hMove (j : ι) (x : H.E) : E j (D x) = A (E j x) := by
    have hFirst : W (J.pair (D x) (a j)) = A (W (J.pair x (a j))) := by
      have he := DFunLike.congr_fun hSwap (J.pair x (a j))
      change W (J.left.pull (unitaryOp D) (J.pair x (a j))) =
        A (W (J.pair x (a j))) at he
      rwa [J.first] at he
    rw [hE, hE, map_sub, hFirst]
    change _ = _ - J.right.pull (unitaryOp D) (J.pair (z • a j) x)
    rw [J.second]
    rfl
  have hInput (j : ι) : P j (D (C o)) = D (C (v j)) := calc
    _ = D (P j (C o)) := (DFunLike.congr_fun (hD j).eq (C o)).symm
    _ = _ := congrArg D (DFunLike.congr_fun (hC j).eq o).symm
  have hColumn (j : ι) : ‖E j (P j (D (C o)))‖ ≤
      ‖E j (v j)‖ + 2 * ‖C (v j) - q j • v j‖ := calc
    _ = ‖A (E j (C (v j)))‖ := by rw [hInput, hMove]
    _ ≤ ‖E j (C (v j))‖ := (A.le_of_opNorm_le hA _).trans_eq (one_mul _)
    _ = ‖E j (C (v j) - q j • v j) + q j • E j (v j)‖ := by
      rw [← map_smul (E j) (q j) (v j), ← map_add (E j), sub_add_cancel]
    _ ≤ ‖E j (C (v j) - q j • v j)‖ + ‖q j • E j (v j)‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_smul, hq, one_mul, add_comm ‖E j (v j)‖]
      exact add_le_add (hBound j _) le_rfl
  apply (Real.sqrt_le_left (by positivity : 0 ≤ 4 * ε)).2
  simp_rw [← hE]
  calc
    _ ≤ ∑ j, (‖E j (v j)‖ + 2 * ‖C (v j) - q j • v j‖) ^ 2 :=
      Finset.sum_le_sum fun j _ => (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (hColumn j)
    _ ≤ ∑ j, (2 * ‖E j (v j)‖ ^ 2 + 8 * ‖C (v j) - q j • v j‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro j _
      nlinarith only [sq_nonneg (‖E j (v j)‖ - 2 * ‖C (v j) - q j • v j‖)]
    _ = 2 * (∑ j, ‖E j (v j)‖ ^ 2) + 8 * (∑ j, ‖C (v j) - q j • v j‖ ^ 2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * ε ^ 2 + 8 * ε ^ 2 := add_le_add
      (mul_le_mul_of_nonneg_left hBaseSq (by norm_num))
      (mul_le_mul_of_nonneg_left hApprox (by norm_num))
    _ ≤ _ := by nlinarith only [sq_nonneg ε]

end QG.Scalar.Measurements.Stations
