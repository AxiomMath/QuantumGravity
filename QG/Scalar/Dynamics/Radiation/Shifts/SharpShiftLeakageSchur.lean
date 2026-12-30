import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftSynthesis

/-! A square-sum estimate for a geometric matrix of spectral blocks. -/

noncomputable section
open Filter
open scoped BigOperators Classical Topology

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

private def leakageKernel (r : ℝ) (k j : ℕ) : ℝ :=
  r ^ max (k - j) (j - k)

private theorem leakageKernel_sum {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (k : ℕ) (J : Finset ℕ) : ∑ j ∈ J, leakageKernel r k j ≤ 2 / (1 - r) := by
  have hGeom (I : Finset ℕ) : ∑ j ∈ I, r^j ≤ (1 - r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr hr']
    exact (summable_geometric_of_lt_one hr hr').sum_le_tsum _ (fun j _ => pow_nonneg hr j)
  let L := J.filter (· ≤ k)
  let U := J.filter (fun j => ¬ j ≤ k)
  have hL : ∑ j ∈ L, leakageKernel r k j ≤ (1 - r)⁻¹ := by
    calc
      _ = ∑ j ∈ L, r ^ (k - j) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjk := (Finset.mem_filter.mp hj).2
        simp [leakageKernel, Nat.sub_eq_zero_of_le hjk]
      _ = ∑ i ∈ L.image (k - ·), r ^ i := by
        rw [Finset.sum_image]
        intro i hi j hj hij
        have hik := (Finset.mem_filter.mp hi).2
        have hjk := (Finset.mem_filter.mp hj).2
        dsimp only at hij
        omega
      _ ≤ _ := hGeom _
  have hU : ∑ j ∈ U, leakageKernel r k j ≤ (1 - r)⁻¹ := by
    calc
      _ = ∑ j ∈ U, r ^ (j - k) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hkj := Nat.le_of_not_ge (Finset.mem_filter.mp hj).2
        simp [leakageKernel, Nat.sub_eq_zero_of_le hkj]
      _ = ∑ i ∈ U.image (· - k), r ^ i := by
        rw [Finset.sum_image]
        intro i hi j hj hij
        have hik := (Finset.mem_filter.mp hi).2
        have hjk := (Finset.mem_filter.mp hj).2
        dsimp only at hij
        omega
      _ ≤ _ := hGeom _
  rw [← Finset.sum_filter_add_sum_filter_not J (· ≤ k)]
  exact (add_le_add hL hU).trans_eq (by ring)

private theorem leakage_schur {X : Type*} [NormedAddCommGroup X]
    {r A B : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (a w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hB : ∀ J : Finset ℕ, ∑ j ∈ J, (a j)^2 ≤ B)
    (f : ℕ → ℕ → X) (b : ℕ → X) (hb : ∀ k, HasSum (f k) (b k))
    (hf : ∀ k j, w k * ‖f k j‖ ≤ A * (leakageKernel r k j * a j)) :
    (∀ I : Finset ℕ, ∑ k ∈ I, (w k * ‖b k‖)^2 ≤ (A * (2 / (1-r)))^2 * B) := by
  let M := 2 / (1 - r)
  have hM : 0 ≤ M := div_nonneg (by norm_num) (sub_nonneg.mpr hr'.le)
  let W := leakageKernel r
  have hW (k j : ℕ) : 0 ≤ W k j := pow_nonneg hr _
  have haSum : Summable (fun j => (a j)^2) := summable_of_sum_le (fun j => sq_nonneg _) hB
  have hEntry (k : ℕ) : Summable (fun j => W k j * (a j)^2) := by
    apply Summable.of_nonneg_of_le (fun j => mul_nonneg (hW k j) (sq_nonneg _)) _ haSum
    intro j
    have hj : W k j ≤ 1 := pow_le_one₀ hr hr'.le
    exact mul_le_of_le_one_left (sq_nonneg _) hj
  have hFin (k : ℕ) (J : Finset ℕ) :
      (w k * ‖∑ j ∈ J, f k j‖)^2 ≤ A^2 * M * (∑' j, W k j * (a j)^2) := by
    have hTriangle : w k * ‖∑ j ∈ J, f k j‖ ≤ A * (∑ j ∈ J, W k j * a j) := by
      calc
        _ ≤ w k * (∑ j ∈ J, ‖f k j‖) :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hw k)
        _ ≤ _ := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_le_sum (fun j _ => hf k j)
    have hCS : (∑ j ∈ J, W k j * a j)^2 ≤
        (∑ j ∈ J, W k j) * (∑ j ∈ J, W k j * (a j)^2) := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul J
        (fun j _ => hW k j) (fun j _ => mul_nonneg (hW k j) (sq_nonneg _))
      intro j _
      exact le_of_eq (by ring)
    have hRow : ∑ j ∈ J, W k j ≤ M := leakageKernel_sum hr hr' k J
    have hPartial : (∑ j ∈ J, W k j * (a j)^2) ≤ ∑' j, W k j * (a j)^2 :=
      (hEntry k).sum_le_tsum _ (fun j _ => mul_nonneg (hW k j) (sq_nonneg _))
    calc
      _ ≤ (A * (∑ j ∈ J, W k j * a j))^2 :=
        pow_le_pow_left₀ (mul_nonneg (hw k) (norm_nonneg _)) hTriangle 2
      _ ≤ A^2 * ((∑ j ∈ J, W k j) * (∑ j ∈ J, W k j * (a j)^2)) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc (A^2)]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact mul_le_mul hRow hPartial
          (Finset.sum_nonneg (fun j _ => mul_nonneg (hW k j) (sq_nonneg _))) hM
  have hLimit (k : ℕ) : (w k * ‖b k‖)^2 ≤ A^2 * M * (∑' j, W k j * (a j)^2) :=
    le_of_tendsto (((hb k).norm.const_mul (w k)).pow 2)
      (Eventually.of_forall (hFin k))
  intro I
  calc
    _ ≤ ∑ k ∈ I, A^2 * M * (∑' j, W k j * (a j)^2) :=
      Finset.sum_le_sum (fun k _ => hLimit k)
    _ = A^2 * M * ∑' j, (∑ k ∈ I, W k j) * (a j)^2 := by
      rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun k _ => hEntry k)]
      simp_rw [Finset.sum_mul]
    _ ≤ A^2 * M * (∑' j, M * (a j)^2) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) hM)
      have hCol (j : ℕ) : (∑ k ∈ I, W k j) * (a j)^2 ≤ M * (a j)^2 := by
        have hSym (k : ℕ) : W k j = W j k := by simp [W, leakageKernel, max_comm]
        simp_rw [hSym]
        exact mul_le_mul_of_nonneg_right (leakageKernel_sum hr hr' j I) (sq_nonneg (a j))
      have hMajor := haSum.mul_left M
      have hMinor := Summable.of_nonneg_of_le
        (fun j => mul_nonneg (Finset.sum_nonneg (fun k _ => hW k j)) (sq_nonneg (a j)))
        hCol hMajor
      exact hMinor.tsum_le_tsum hCol hMajor
    _ ≤ _ := by
      rw [tsum_mul_left, show (A * M)^2 * B = A^2 * M * (M * B) by ring]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (haSum.tsum_le_of_sum_le hB) hM)
        (mul_nonneg (sq_nonneg _) hM)

end QG.Scalar.Dynamics.Radiation
