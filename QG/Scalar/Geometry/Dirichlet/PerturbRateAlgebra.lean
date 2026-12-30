import QG.Scalar.Geometry.Dirichlet.PerturbAffine

/-! Affine algebra in each of the rate arguments of the Hamiltonian density. -/

noncomputable section
open Matrix
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian

set_option maxHeartbeats 1000000

private theorem sum_affine {ι : Type*} [Fintype ι] {f g h : ι → ℝ} {t : ℝ}
    (he : ∀ i, f i = g i + t * h i) :
    ∑ i, f i = (∑ i, g i) + t * (∑ i, h i) := by
  simp only [he, Finset.sum_add_distrib, Finset.mul_sum]

private theorem connection_affine (A : Mat3) (D E : DensityRates) (t : ℝ) (a i j : Axis) :
    connectionOfRates A (D.shiftBy E t) a i j =
      connectionOfRates A D a i j + t * connectionOfRates A E a i j := by
  unfold connectionOfRates
  apply sum_affine
  intro b
  simp only [DensityRates.shiftBy]
  ring

private theorem metricLie_affine (H : DensityValues) (D E : DensityRates) (t : ℝ) :
    metricLieOfRates H (D.shiftBy E t) = metricLieOfRates H D + t • metricLieOfRates H E := by
  ext i j
  simp only [metricLieOfRates, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  apply sum_affine
  intro k
  simp only [DensityRates.shiftBy]
  ring

private theorem connectionPair_affine_left (C A : Mat3) (D E : DensityRates)
    (J : Axis → Axis → Axis → ℝ) (t : ℝ) :
    connectionPair C (connectionOfRates A (D.shiftBy E t)) J =
      connectionPair C (connectionOfRates A D) J + t * connectionPair C (connectionOfRates A E) J := by
  unfold connectionPair
  apply sum_affine
  intro i
  apply sum_affine
  intro j
  have he : (∑ k, ∑ l, (connectionOfRates A (D.shiftBy E t) k j l * J l i k -
      connectionOfRates A (D.shiftBy E t) k k l * J l i j)) =
        (∑ k, ∑ l, (connectionOfRates A D k j l * J l i k - connectionOfRates A D k k l * J l i j)) +
        t * (∑ k, ∑ l, (connectionOfRates A E k j l * J l i k - connectionOfRates A E k k l * J l i j)) := by
    apply sum_affine
    intro k
    apply sum_affine
    intro l
    rw [connection_affine, connection_affine]
    ring
  rw [he]
  ring

private theorem connectionPair_affine_right (C A : Mat3) (D E : DensityRates)
    (G : Axis → Axis → Axis → ℝ) (t : ℝ) :
    connectionPair C G (connectionOfRates A (D.shiftBy E t)) =
      connectionPair C G (connectionOfRates A D) + t * connectionPair C G (connectionOfRates A E) := by
  unfold connectionPair
  apply sum_affine
  intro i
  apply sum_affine
  intro j
  have he : (∑ k, ∑ l, (G k j l * connectionOfRates A (D.shiftBy E t) l i k -
      G k k l * connectionOfRates A (D.shiftBy E t) l i j)) =
        (∑ k, ∑ l, (G k j l * connectionOfRates A D l i k - G k k l * connectionOfRates A D l i j)) +
        t * (∑ k, ∑ l, (G k j l * connectionOfRates A E l i k - G k k l * connectionOfRates A E l i j)) := by
    apply sum_affine
    intro k
    apply sum_affine
    intro l
    rw [connection_affine, connection_affine]
    ring
  rw [he]
  ring

private theorem connFlux_affine (C A : Mat3) (D E : DensityRates) (t : ℝ) (i : Axis) :
    connFlux C (connectionOfRates A (D.shiftBy E t)) i =
      connFlux C (connectionOfRates A D) i + t * connFlux C (connectionOfRates A E) i := by
  unfold connFlux
  have h₁ : (∑ j, ∑ k, C j k * connectionOfRates A (D.shiftBy E t) i j k) =
      (∑ j, ∑ k, C j k * connectionOfRates A D i j k) +
        t * (∑ j, ∑ k, C j k * connectionOfRates A E i j k) := by
    apply sum_affine
    intro _
    apply sum_affine
    intro _
    rw [connection_affine]
    ring
  have h₂ : (∑ j, ∑ k, C j i * connectionOfRates A (D.shiftBy E t) k j k) =
      (∑ j, ∑ k, C j i * connectionOfRates A D k j k) +
        t * (∑ j, ∑ k, C j i * connectionOfRates A E k j k) := by
    apply sum_affine
    intro _
    apply sum_affine
    intro _
    rw [connection_affine]
    ring
  rw [h₁,h₂]
  ring

private theorem dot3_affine_left (A B C : Mat3) (t : ℝ) :
    dot3 (A + t • B) C = dot3 A C + t * dot3 B C := by
  unfold dot3
  apply sum_affine
  intro i
  apply sum_affine
  intro j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem dot3_affine_right (A B C : Mat3) (t : ℝ) :
    dot3 A (B + t • C) = dot3 A B + t * dot3 A C := by
  unfold dot3
  apply sum_affine
  intro i
  apply sum_affine
  intro j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring


theorem densityRatePair_affine_left (c : Constants) (H : DensityValues)
    (D E R : DensityRates) (t : ℝ) :
    densityRatePair c H (D.shiftBy E t) R =
      densityRatePair c H D R + t * densityRatePair c H E R := by
  let A := H.metric⁻¹
  let C := Real.sqrt H.metric.det • A
  have hphi : (∑ i, ∑ j, A i j * (D.shiftBy E t).scalarGrad i * R.scalarGrad j) =
      (∑ i, ∑ j, A i j * D.scalarGrad i * R.scalarGrad j) +
        t * (∑ i, ∑ j, A i j * E.scalarGrad i * R.scalarGrad j) := by
    apply sum_affine
    intro _
    apply sum_affine
    intro _
    simp only [DensityRates.shiftBy]
    ring
  have hflux : (∑ i, connFlux C (connectionOfRates A (D.shiftBy E t)) i * R.lapseGrad i) =
      (∑ i, connFlux C (connectionOfRates A D) i * R.lapseGrad i) +
        t * (∑ i, connFlux C (connectionOfRates A E) i * R.lapseGrad i) := by
    apply sum_affine
    intro i
    rw [connFlux_affine]
    ring
  have hV : (∑ i, H.shift i * ((D.shiftBy E t).scalarMomentum * R.scalarGrad i)) =
      (∑ i, H.shift i * (D.scalarMomentum * R.scalarGrad i)) +
        t * (∑ i, H.shift i * (E.scalarMomentum * R.scalarGrad i)) := by
    apply sum_affine
    intro _
    simp only [DensityRates.shiftBy]
    ring
  unfold densityRatePair
  dsimp only
  rw [hphi, hflux, hV, connectionPair_affine_left, metricLie_affine, dot3_affine_left]
  simp only [DensityRates.shiftBy, dot3_affine_left, dot3_affine_right]
  ring

theorem densityRatePair_affine_right (c : Constants) (H : DensityValues)
    (R D E : DensityRates) (t : ℝ) :
    densityRatePair c H R (D.shiftBy E t) =
      densityRatePair c H R D + t * densityRatePair c H R E := by
  let A := H.metric⁻¹
  let C := Real.sqrt H.metric.det • A
  have hphi : (∑ i, ∑ j, A i j * R.scalarGrad i * (D.shiftBy E t).scalarGrad j) =
      (∑ i, ∑ j, A i j * R.scalarGrad i * D.scalarGrad j) +
        t * (∑ i, ∑ j, A i j * R.scalarGrad i * E.scalarGrad j) := by
    apply sum_affine
    intro _
    apply sum_affine
    intro _
    simp only [DensityRates.shiftBy]
    ring
  have hflux : (∑ i, connFlux C (connectionOfRates A R) i * (D.shiftBy E t).lapseGrad i) =
      (∑ i, connFlux C (connectionOfRates A R) i * D.lapseGrad i) +
        t * (∑ i, connFlux C (connectionOfRates A R) i * E.lapseGrad i) := by
    apply sum_affine
    intro i
    simp only [DensityRates.shiftBy]
    ring
  have hV : (∑ i, H.shift i * (R.scalarMomentum * (D.shiftBy E t).scalarGrad i)) =
      (∑ i, H.shift i * (R.scalarMomentum * D.scalarGrad i)) +
        t * (∑ i, H.shift i * (R.scalarMomentum * E.scalarGrad i)) := by
    apply sum_affine
    intro _
    simp only [DensityRates.shiftBy]
    ring
  unfold densityRatePair
  dsimp only
  rw [hphi, hflux, hV, connectionPair_affine_right]
  simp only [DensityRates.shiftBy, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    dot3_affine_right]
  ring

end QG.Scalar.Geometry
