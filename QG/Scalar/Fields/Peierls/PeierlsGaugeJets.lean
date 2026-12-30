import QG.Scalar.Geometry.Dirichlet.CompactHamiltonian

/-! Exact differentiated-cutoff terms in the ADM Hamiltonian gauge generator. -/

noncomputable section

open Matrix
open scoped ContDiff

namespace QG.Scalar.Fields

open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian

def cutoffMetricTerm (h : Metric3) (Y : Vector3) (α : Axis → ℝ) (x : Space3) : Mat3 :=
  Matrix.of fun i j => ∑ k, (h x k j * Y k x * α i + h x i k * Y k x * α j)

def cutoffLieMomentumTerm (P : Metric3) (Y : Vector3) (α : Axis → ℝ) (x : Space3) : Mat3 :=
  Matrix.of fun i j => ∑ k, (Y k x * P x i j - P x k j * Y i x -
    P x i k * Y j x) * α k

def cutoffLapseHessian (h : Metric3) (m : Function3) (α : Axis → ℝ) (β : Mat3)
    (x : Space3) : Mat3 :=
  Matrix.of fun i j => m x * β i j + α i * partialD m j x + α j * partialD m i x -
    ∑ k, gamma3 h x k i j * m x * α k

def cutoffCurvatureTerm (c : Constants) (h : Metric3) (H : Mat3) (x : Space3) : Mat3 :=
  let B := (h x)⁻¹
  (Real.sqrt (h x).det / c.gamma) • (dot3 B H • B - raised B H)

private theorem weighted_partialD₂ {χ m : Function3} (hχ : ContDiff ℝ 2 χ)
    (hm : ContDiff ℝ 2 m) (i j : Axis) (x : Space3) :
    partialD (partialD (fun y => χ y * m y) j) i x =
      χ x * partialD (partialD m j) i x + m x * partialD (partialD χ j) i x +
        partialD χ i x * partialD m j x + partialD χ j x * partialD m i x := by
  have hχ₁ := (hχ.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero
  have hm₁ := (hm.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero
  have hχd := (partialD_smooth (m := 1) hχ j).differentiable one_ne_zero
  have hmd := (partialD_smooth (m := 1) hm j).differentiable one_ne_zero
  rw [show partialD (fun y => χ y * m y) j =
      (fun y => χ y * partialD m j y) + (fun y => m y * partialD χ j y) from
    funext fun y => partialD_mul (hχ₁ y) (hm₁ y) j]
  have he : partialD ((fun y => χ y * partialD m j y) +
      (fun y => m y * partialD χ j y)) i x =
      partialD (fun y => χ y * partialD m j y) i x +
        partialD (fun y => m y * partialD χ j y) i x := by
    let a : Function3 := fun y => χ y * partialD m j y
    let b : Function3 := fun y => m y * partialD χ j y
    have ha : DifferentiableAt ℝ a x := (hχ₁ x).mul (hmd x)
    have hb : DifferentiableAt ℝ b x := (hm₁ x).mul (hχd x)
    change fderiv ℝ (a + b) x (axis i) = fderiv ℝ a x (axis i) + fderiv ℝ b x (axis i)
    rw [fderiv_add ha hb, _root_.add_apply]
  rw [he, partialD_mul (hχ₁ x) (hmd x), partialD_mul (hm₁ x) (hχd x)]
  ring

theorem cutoff_hessian_eq {h : Metric3} {χ m : Function3}
    (hχ : ContDiff ℝ 2 χ) (hm : ContDiff ℝ 2 m) (x : Space3) :
    CurvatureChange.hessian h (fun y => χ y * m y) x =
      χ x • CurvatureChange.hessian h m x +
      cutoffLapseHessian h m (fun i => partialD χ i x)
        (Matrix.of fun i j => partialD (partialD χ j) i x) x := by
  have hχ₁ := (hχ.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero
  have hm₁ := (hm.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero
  ext i j
  simp only [CurvatureChange.hessian, cutoffLapseHessian, covHess, Matrix.of_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, weighted_partialD₂ hχ hm, partialD_mul (hχ₁ x) (hm₁ x),
    mul_add, Finset.sum_add_distrib, mul_sub, Finset.mul_sum]
  ring_nf

theorem cutoff_metricLie_eq {h : Metric3} {χ : Function3} {Y : Vector3}
    (hχ : Differentiable ℝ χ) (hY : ∀ i, Differentiable ℝ (Y i)) (x : Space3) :
    metricLie h (fun i y => χ y * Y i y) x =
      χ x • metricLie h Y x + cutoffMetricTerm h Y (fun i => partialD χ i x) x := by
  ext i j
  simp only [metricLie, lieMetric, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    cutoffMetricTerm, Finset.mul_sum, ← Finset.sum_add_distrib, partialD_mul (hχ x) (hY _ x)]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem cutoff_momentumLie_eq {P : Metric3} {χ : Function3} {Y : Vector3}
    (hχ : Differentiable ℝ χ) (hY : ∀ i, Differentiable ℝ (Y i)) (x : Space3) :
    momentumLie P (fun i y => χ y * Y i y) x =
      χ x • momentumLie P Y x + cutoffLieMomentumTerm P Y (fun i => partialD χ i x) x := by
  ext i j
  simp only [momentumLie, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    cutoffLieMomentumTerm, Finset.mul_sum, ← Finset.sum_add_distrib, partialD_mul (hχ x) (hY _ x)]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem cutoff_scalarFlow_eq {h : Metric3} {χ m : Function3} {Y : Vector3}
    (z : QG.Geometry.Fields) (i : Axis) :
    scalarFlow h z (fun y => χ y * m y) (fun k y => χ y * Y k y) i =
      fun y => χ y * scalarFlow h z m Y i y := by
  funext x
  simp only [scalarFlow]
  ring

theorem cutoff_scalarDivergence_eq {c : Constants} {z : QG.Geometry.Fields} {p : Potentials}
    {χ m : Function3} {Y : Vector3} (hR : RegularState c z p) (hχ : Differentiable ℝ χ)
    (hm : ContDiff ℝ 2 m) (hY : Current Y) (x : Space3) :
    divergence (scalarFlow (z.metric c p) z (fun y => χ y * m y) (fun i y => χ y * Y i y)) x =
      χ x * divergence (scalarFlow (z.metric c p) z m Y) x +
      ∑ i, scalarFlow (z.metric c p) z m Y i x * partialD χ i x := by
  simp only [divergence, cutoff_scalarFlow_eq z, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    partialD_mul (hχ x) ((scalarFlow_smooth hR hm hY i).differentiable one_ne_zero x) i

private theorem cutoff_stress_eq {c : Constants} {z : QG.Geometry.Fields} {p : Potentials}
    {χ m : Function3} (hχ : ContDiff ℝ 2 χ) (hm : ContDiff ℝ 2 m) (x : Space3) :
    stress c z p (fun y => χ y * m y) x = χ x • stress c z p m x +
      cutoffCurvatureTerm c (z.metric c p)
        (cutoffLapseHessian (z.metric c p) m (fun i => partialD χ i x)
          (Matrix.of fun i j => partialD (partialD χ j) i x) x) x := by
  ext i j
  simp only [QG.Geometry.Hamiltonian.stress, cutoffCurvatureTerm, CurvatureChange.load, cutoff_hessian_eq hχ hm,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, raised, Matrix.of_apply,
    dot3, mul_add, mul_sub, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  ring_nf
  simp_rw [mul_assoc, ← Finset.mul_sum]
  ring

/-- The gauge generator applied to the cut smearings differs from the cut
uncorrected generator only in the explicit first and second cutoff derivatives. -/
theorem gauge_pairing_cutoff_eq {c : Constants} {z : QG.Geometry.Fields} {p : Potentials}
    {χ m : Function3} {Y : Vector3} (hR : RegularState c z p)
    (hχ : ContDiff ℝ 2 χ) (hm : ContDiff ℝ 2 m) (hY : Current Y)
    (U : Direction) (x : Space3) :
    let h := z.metric c p
    let P := z.momentum c p
    let α := fun i => partialD χ i x
    let β := Matrix.of fun i j => partialD (partialD χ j) i x
    pairing (generator c z p (fun y => χ y * m y) (fun i y => χ y * Y i y) x) U -
      χ x * pairing (generator c z p m Y x) U =
      dot3 (cutoffMetricTerm h Y α x) U.momentum -
        dot3 (cutoffLieMomentumTerm P Y α x -
          cutoffCurvatureTerm c h (cutoffLapseHessian h m α β x) x) U.metric -
        (∑ i, scalarFlow h z m Y i x * α i) * U.phi := by
  dsimp only
  have hχ₁ := (hχ.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero
  have hY₁ (i : Axis) := (hY i).differentiable one_ne_zero
  simp only [pairing, generator, cutoff_metricLie_eq hχ₁ hY₁, cutoff_momentumLie_eq hχ₁ hY₁,
    cutoff_stress_eq hχ hm, cutoff_scalarDivergence_eq hR hχ₁ hm hY,
    dot3_add_left, dot3_sub_left, dot3_scale]
  have hsum : ∑ i, (χ x * Y i x) * partialD z.phi i x =
      χ x * ∑ i, Y i x * partialD z.phi i x := by simp [Finset.mul_sum, mul_assoc]
  rw [hsum]
  ring

end QG.Scalar.Fields
