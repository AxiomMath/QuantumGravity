import QG.Scalar.Geometry.Spacetime.HarmonicDifference

/-! Pointwise bounds for the forcing of the reduced difference system. -/

noncomputable section
open QG.ScalarModel Matrix
open scoped NNReal Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.Gauge

private theorem norm_matrix_entry_le (A : Tensor) (i j : Index) : ‖A i j‖ ≤ ‖A‖ := by
  let rows := WithLp.toLp 2 (fun k : Index => WithLp.toLp 2 (A k))
  exact (PiLp.norm_apply_le (rows i) j).trans (PiLp.norm_apply_le rows i)

theorem abs_contract_le (A B : Tensor) : |contract A B| ≤ 16 * ‖A‖ * ‖B‖ := by
  unfold contract
  calc
    _ ≤ ∑ i : Index, |∑ j : Index, A i j * B i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Index, ∑ _ : Index, ‖A‖ * ‖B‖ := by
      apply Finset.sum_le_sum
      intro i _
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
      exact mul_le_mul (norm_matrix_entry_le A i j) (norm_matrix_entry_le B i j)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by
      norm_num [Finset.sum_const, mul_assoc]
      ring

theorem inverse_difference_le {A B : Tensor} {R : ℝ} (hR : 0 ≤ R)
    (hA : IsUnit A.det) (hB : IsUnit B.det) (hAi : ‖A⁻¹‖ ≤ R) (hBi : ‖B⁻¹‖ ≤ R) :
    ‖A⁻¹ - B⁻¹‖ ≤ R ^ 2 * ‖A - B‖ := by
  have hU : IsUnit A ↔ IsUnit B := ⟨fun _ => (Matrix.isUnit_iff_isUnit_det _).mpr hB,
    fun _ => (Matrix.isUnit_iff_isUnit_det _).mpr hA⟩
  calc
    ‖A⁻¹ - B⁻¹‖ = ‖A⁻¹ * (B - A) * B⁻¹‖ := by rw [Matrix.inv_sub_inv hU]
    _ ≤ (‖A⁻¹‖ * ‖B - A‖) * ‖B⁻¹‖ :=
      (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right
        (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
    _ ≤ (R * ‖B - A‖) * R := mul_le_mul
      (mul_le_mul_of_nonneg_right hAi (norm_nonneg _)) hBi (norm_nonneg _) (by positivity)
    _ = R ^ 2 * ‖A - B‖ := by rw [norm_sub_rev B A]; ring

def metricScalarDifference (g k : Metric4) (φ ψ : Function4) (p : Four) : ℝ :=
  ‖g p - k p‖ + ‖fun a => matrixD g a p - matrixD k a p‖ +
    ‖fun a => d4 φ a p - d4 ψ a p‖

private theorem scalarProductDifference_le {φ ψ : Function4} {p : Four} {R : ℝ}
    (hφ : ∀ a, |d4 φ a p| ≤ R) (hψ : ∀ a, |d4 ψ a p| ≤ R) (i j : Index) :
    |d4 φ i p * d4 φ j p - d4 ψ i p * d4 ψ j p| ≤
      2 * R * ‖fun a => d4 φ a p - d4 ψ a p‖ := by
  have h (a : Index) : |d4 φ a p - d4 ψ a p| ≤ ‖fun a => d4 φ a p - d4 ψ a p‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm (fun a => d4 φ a p - d4 ψ a p) a
  rw [show d4 φ i p * d4 φ j p - d4 ψ i p * d4 ψ j p =
    d4 φ i p * (d4 φ j p - d4 ψ j p) + (d4 φ i p - d4 ψ i p) * d4 ψ j p by ring]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ R * ‖fun a => d4 φ a p - d4 ψ a p‖ + ‖fun a => d4 φ a p - d4 ψ a p‖ * R := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul (hφ i) (h j) (abs_nonneg _) ((abs_nonneg _).trans (hφ i)))
        (mul_le_mul (h i) (hψ j) (abs_nonneg _) (norm_nonneg _))
    _ = _ := by ring

/-- The reduced forcing is bounded by zeroth and first differences,
with one coefficient on a fixed bounded set of metric and scalar jets.
The second derivatives occur only as bounded coefficients from the
second solution. -/
theorem harmonic_forcing_bound (c : Constants) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∀ (g k : Metric4) (φ ψ : Function4) (p : Four),
      IsUnit (g p).det → IsUnit (k p).det →
      ‖((g p)⁻¹, fun a => matrixD g a p)‖ ≤ R →
      ‖((k p)⁻¹, fun a => matrixD k a p)‖ ≤ R →
      (∀ a, |d4 φ a p| ≤ R) → (∀ a, |d4 ψ a p| ≤ R) →
      (∀ i j, ‖secondDerivative (fun z => k z i j) p‖ ≤ R) →
      ‖secondDerivative ψ p‖ ≤ R →
      (∀ i j, |harmonicMetricSource c g φ i j p - harmonicMetricSource c k ψ i j p +
          contract ((k p)⁻¹ - (g p)⁻¹) (secondDerivative (fun z => k z i j) p)| ≤
        C * metricScalarDifference g k φ ψ p) ∧
      |contract ((k p)⁻¹ - (g p)⁻¹) (secondDerivative ψ p)| ≤
        C * metricScalarDifference g k φ ψ p := by
  choose L hL using harmonicRicciRemainder_lipschitzOn_closedBall R
  let M : ℝ := ∑ i : Index, ∑ j : Index, (L i j : ℝ)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hLM (i j : Index) : (L i j : ℝ) ≤ M := by
    have hj : (L i j : ℝ) ≤ ∑ b : Index, (L i b : ℝ) :=
      Finset.single_le_sum (f := fun b => (L i b : ℝ)) (fun _ _ => by positivity) (Finset.mem_univ j)
    exact hj.trans (Finset.single_le_sum (f := fun a => ∑ b : Index, (L a b : ℝ))
      (fun _ _ => by positivity) (Finset.mem_univ i))
  let C := 2 * M * (R ^ 2 + 1) + |c.gamma| * (2 * R) + 16 * R ^ 3
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro g k φ ψ p hg hk hgN hkN hφ hψ hk₂ hψ₂
  let E := metricScalarDifference g k φ ψ p
  let U := fun a => matrixD g a p
  let V := fun a => matrixD k a p
  let A := (g p)⁻¹
  let B := (k p)⁻¹
  have hE₁ : ‖g p - k p‖ ≤ E := by
    dsimp [E, metricScalarDifference]
    linarith only [norm_nonneg (fun a => matrixD g a p - matrixD k a p),
      norm_nonneg (fun a => d4 φ a p - d4 ψ a p)]
  have hE₂ : ‖U - V‖ ≤ E := by
    change ‖fun a => matrixD g a p - matrixD k a p‖ ≤ E
    dsimp [E, metricScalarDifference]
    linarith only [norm_nonneg (g p - k p), norm_nonneg (fun a => d4 φ a p - d4 ψ a p)]
  have hE₃ : ‖fun a => d4 φ a p - d4 ψ a p‖ ≤ E := by
    dsimp [E, metricScalarDifference]
    linarith only [norm_nonneg (g p - k p), norm_nonneg (fun a => matrixD g a p - matrixD k a p)]
  have hE : 0 ≤ E := (norm_nonneg _).trans hE₁
  have hA : ‖A‖ ≤ R := (le_max_left ‖A‖ ‖U‖).trans hgN
  have hB : ‖B‖ ≤ R := (le_max_left ‖B‖ ‖V‖).trans hkN
  have hInv : ‖A - B‖ ≤ R ^ 2 * E :=
    (inverse_difference_le hR hg hk hA hB).trans (mul_le_mul_of_nonneg_left hE₁ (sq_nonneg _))
  have hJet : ‖(A,U) - (B,V)‖ ≤ (R ^ 2 + 1) * E := by
    change max ‖A - B‖ ‖U - V‖ ≤ _
    apply max_le
    · linarith only [hInv, hE, show (R ^ 2 + 1) * E = R ^ 2 * E + E by ring]
    · linarith only [hE₂, mul_nonneg (sq_nonneg R) hE,
        show (R ^ 2 + 1) * E = R ^ 2 * E + E by ring]
  have hCont (D : Tensor) (hD : ‖D‖ ≤ R) :
      |contract (B - A) D| ≤ (16 * R ^ 3) * E := by
    calc
      _ ≤ 16 * ‖B - A‖ * ‖D‖ := abs_contract_le _ _
      _ ≤ (16 * (R ^ 2 * E)) * R := by
        rw [norm_sub_rev B A]
        gcongr
      _ = _ := by ring
  refine ⟨fun i j => ?_, (hCont _ hψ₂).trans ?_⟩
  · have hD := hCont _ (hk₂ i j)
    have hRic : |harmonicRicciRemainder A U i j - harmonicRicciRemainder B V i j| ≤
        M * ((R ^ 2 + 1) * E) := by
      have h₁ : (A,U) ∈ Metric.closedBall (0 : Tensor × (Index → Tensor)) R := by
        rwa [Metric.mem_closedBall, dist_zero_right]
      have h₂ : (B,V) ∈ Metric.closedBall (0 : Tensor × (Index → Tensor)) R := by
        rwa [Metric.mem_closedBall, dist_zero_right]
      have h := (lipschitzOnWith_iff_dist_le_mul.mp (hL i j)) (A,U) h₁ (B,V) h₂
      rw [Real.dist_eq, dist_eq_norm] at h
      exact h.trans (mul_le_mul (hLM i j) hJet (norm_nonneg _) hM)
    have hSc := (scalarProductDifference_le hφ hψ i j).trans (mul_le_mul_of_nonneg_left hE₃ (by positivity))
    let Y := harmonicRicciRemainder A U i j - harmonicRicciRemainder B V i j
    let Z := d4 φ i p * d4 φ j p - d4 ψ i p * d4 ψ j p
    have he : harmonicMetricSource c g φ i j p - harmonicMetricSource c k ψ i j p =
        2 * Y - c.gamma * Z := by unfold harmonicMetricSource Y Z A B U V; ring
    rw [he]
    calc
      _ ≤ |2 * Y - c.gamma * Z| + |contract (B - A) (secondDerivative (fun z => k z i j) p)| :=
        abs_add_le _ _
      _ ≤ (2 * |Y| + |c.gamma| * |Z|) + |contract (B - A) (secondDerivative (fun z => k z i j) p)| := by
        have h := abs_add_le (2 * Y) (-(c.gamma * Z))
        rw [← sub_eq_add_neg, abs_neg, abs_mul, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)] at h
        exact add_le_add_left h _
      _ ≤ (2 * (M * ((R ^ 2 + 1) * E)) + |c.gamma| * ((2 * R) * E)) + (16 * R ^ 3) * E := by
        gcongr
      _ = C * E := by dsimp [C]; ring
  · have h1 : 0 ≤ 2 * M * (R ^ 2 + 1) := by positivity
    have h2 : 0 ≤ |c.gamma| * (2 * R) := by positivity
    exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith only [h1, h2]) hE

end QG.Scalar.Geometry.Gauge
