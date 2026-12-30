import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestWaveContinuity

/-! Bounded matrix entries of fixed-total spin transport. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private continuousAt_componentTransport_boost from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestWaveContinuity
open private measurable_occupationScreenTransport
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationTransportSpin

private theorem norm_screenMap_apply_le_one (L : Lorentz) {k : Space3} (hk : k ≠ 0)
    (a b : Axis) : ‖screenMap L k a b‖ ≤ 1 := by
  have hgram := screenMap_gram L hk a a
  rw [ite_eq_left rfl] at hgram
  have hh := Finset.single_le_sum (f := fun l => screenMap L k a l * screenMap L k a l)
    (fun l _ => mul_self_nonneg _) (Finset.mem_univ b)
  rw [hgram] at hh
  have hnonneg : 0 ≤ k a * k a / ‖k‖ ^ 2 := div_nonneg (mul_self_nonneg _) (sq_nonneg _)
  rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1), sq_abs]
  nlinarith only [hh, hnonneg]

private theorem norm_componentTransport_le_one (L : Lorentz) {p : Space3} (hp : p ≠ 0)
    (i j : Component) : ‖componentTransport L.L p i j‖ ≤ 1 := by
  rcases i with ⟨a,b⟩ | i <;> rcases j with ⟨d,e⟩ | j
  · change ‖((screenMap L p a d * screenMap L p b e : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_screenMap_apply_le_one L hp b e)).trans
      (norm_screenMap_apply_le_one L hp a d)
  all_goals norm_num [componentTransport]

/-- Coefficient of one incoming rest spin in one outgoing physical spin. -/
def fixedTotalSpinCoeff (P : Four) {r : ℕ} (p : Shell r) (i j : Spins r) : ℂ :=
  ∏ l, componentTransport (boostTo P) (p l) (i l) (j l)

theorem norm_fixedTotalSpinCoeff_le_one {P : Four} (hP : P ∈ futureCone)
    {r : ℕ} {p : Shell r} (hp : ∀ l, p l ≠ 0) (i j : Spins r) :
    ‖fixedTotalSpinCoeff P p i j‖ ≤ 1 := by
  unfold fixedTotalSpinCoeff
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun l _ =>
    norm_componentTransport_le_one (pairBoost P hP) (hp l) (i l) (j l)

theorem continuousAt_fixedTotalSpinCoeff {P : Four} (hP : P ∈ futureCone)
    {r : ℕ} {p : Shell r} (hp : ∀ l, p l ≠ 0) (i j : Spins r) :
    ContinuousAt (fun Q => fixedTotalSpinCoeff Q p i j) P := by
  unfold fixedTotalSpinCoeff
  exact tendsto_finsetProd _ fun l _ => continuousAt_componentTransport_boost (p l) (hp l) (i l) (j l) hP

theorem measurable_fixedTotalSpinCoeff {P : Four} (hP : P ∈ futureCone) {r : ℕ} (i j : Spins r) :
    Measurable (fun p : Shell r => fixedTotalSpinCoeff P p i j) := by
  unfold fixedTotalSpinCoeff
  apply Finset.measurable_prod
  intro l _
  let L := pairBoost P hP
  change Measurable (fun p : Shell r => componentTransport L.L (p l) (i l) (j l))
  rcases hi : i l with ⟨a,b⟩ | u <;> rcases hj : j l with ⟨d,e⟩ | v <;>
    simp only [componentTransport, measurable_const]
  exact Complex.continuous_ofReal.measurable.comp
    (((measurable_occupationScreenTransport L a d).mul (measurable_occupationScreenTransport L b e)).comp
      (measurable_pi_apply l))

end QG.Scalar.Scattering
