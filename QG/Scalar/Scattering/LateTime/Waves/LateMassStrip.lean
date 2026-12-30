import QG.Scalar.Scattering.LateTime.Angles.LatePairStrip
import QG.Scalar.Scattering.PhaseSpace.SpectatorWeights

/-! A small invariant-mass strip for any distinct pair of momentum slots. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

private theorem late_mass_direction_sq {p q : Space3} (hp : p ≠ 0) (hq : q ≠ 0) :
    invariantMass (nullVec p + nullVec q) ^ 2 =
      ‖p‖ * ‖q‖ * ‖unitDirection p - unitDirection q‖ ^ 2 := by
  have hu (v : Space3) (hv : v ≠ 0) : ‖unitDirection v‖ = 1 := by
    rw [unitDirection, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hInner : (‖p‖ * ‖q‖) * ⟪unitDirection p,unitDirection q⟫_ℝ = ⟪p,q⟫_ℝ := by
    rw [unitDirection, unitDirection, real_inner_smul_left, real_inner_smul_right]
    field_simp [norm_ne_zero_iff.mpr hp, norm_ne_zero_iff.mpr hq]
  calc
    _ = 2 * (‖p‖ * ‖q‖) - 2 * ((‖p‖ * ‖q‖) * ⟪unitDirection p,unitDirection q⟫_ℝ) := by
      rw [hInner, null_pair_mass_sq, minkowski, nullVec, nullVec]
      ring
    _ = _ := by
      rw [norm_sub_sq_real, hu p hp, hu q hq, real_inner_comm (unitDirection q) (unitDirection p)]
      ring

private theorem late_mass_small_leg (n : ℕ) : ∃ A ≥ (0 : ℝ),
    ∀ (i : Fin n) (ε : ℝ), ε ∈ Ioc (0 : ℝ) 1 →
      (volume : Measure (Shell n)) {p | ‖p‖ ≤ 1 ∧ ‖p i‖ ≤ ε} ≤ ENNReal.ofReal (A * ε) := by
  cases n with
  | zero =>
    exact ⟨0, le_rfl, fun i => Fin.elim0 i⟩
  | succ n =>
    let ν : Measure (Shell n) := volume
    let μ : Measure Space3 := volume
    let B := Metric.closedBall (0 : Shell n) 1
    let A := (Real.pi * 4 / 3) * (ν B).toReal
    have hA : 0 ≤ A := by dsimp only [A]; positivity
    have hBfinite : ν B ≠ ⊤ := measure_closedBall_lt_top.ne
    refine ⟨A, hA, ?_⟩
    intro i ε hε
    let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Space3) i
    have hSplit : MeasurePreserving split volume (μ.prod ν) :=
      volume_preserving_piFinSuccAbove _ i
    let T := Metric.closedBall (0 : Space3) ε ×ˢ B
    have hT : MeasurableSet T := measurableSet_closedBall.prod measurableSet_closedBall
    have hSubset : {p : Shell (n+1) | ‖p‖ ≤ 1 ∧ ‖p i‖ ≤ ε} ⊆ split ⁻¹' T := by
      rintro p ⟨hp, hpi⟩
      change p i ∈ Metric.closedBall (0 : Space3) ε ∧
        (fun j => p (i.succAbove j)) ∈ B
      exact ⟨mem_closedBall_zero_iff.mpr hpi,
        mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr
          fun j => (norm_le_pi_norm p (i.succAbove j)).trans hp)⟩
    have hεcube : ε ^ 3 ≤ ε := by
      calc
        ε ^ 3 = ε ^ 2 * ε := by ring
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right (pow_le_one₀ hε.1.le hε.2) hε.1.le
        _ = ε := one_mul _
    calc
      _ ≤ (volume : Measure (Shell (n+1))) (split ⁻¹' T) := measure_mono hSubset
      _ = (μ.prod ν) T := hSplit.measure_preimage hT.nullMeasurableSet
      _ = ENNReal.ofReal (A * ε ^ 3) := by
        dsimp only [T, μ]
        rw [Measure.prod_prod, EuclideanSpace.volume_closedBall_fin_three,
          ← ENNReal.ofReal_pow hε.1.le, ← ENNReal.ofReal_mul (pow_nonneg hε.1.le _),
          ← ENNReal.ofReal_toReal hBfinite, ← ENNReal.ofReal_mul (by positivity [hε.1])]
        congr 1
        dsimp only [A]
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hεcube hA)

theorem late_mass_strip (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
    (volume : Measure (Shell n)) {p | ‖p‖ ≤ 1 ∧ ∃ i j : Fin n, i ≠ j ∧
      invariantMass (nullVec (p i) + nullVec (p j)) ≤ 2 * ε^2}
        ≤ ENNReal.ofReal (C * ε) := by
  classical
  obtain ⟨A, hA, hLeg⟩ := late_mass_small_leg n
  obtain ⟨B, hB, hPair⟩ := late_pair_strip n
  let I := {ij : Fin n × Fin n // ij.1 ≠ ij.2}
  let K := 2 * A + 2 * B
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨(Fintype.card I : ℝ) * K, by positivity, ?_⟩
  intro ε hε
  let μ : Measure (Shell n) := volume
  let L (i : Fin n) : Set (Shell n) := {p | ‖p‖ ≤ 1 ∧ ‖p i‖ ≤ ε}
  let D (ij : I) : Set (Shell n) := {p | ‖p‖ ≤ 1 ∧
    ‖unitDirection (p ij.val.1) - unitDirection (p ij.val.2)‖ ≤ 2 * ε}
  let S (ij : I) := (L ij.val.1 ∪ L ij.val.2) ∪ D ij
  have hS (ij : I) : μ (S ij) ≤ ENNReal.ofReal (K * ε) := by
    calc
      _ ≤ (μ (L ij.val.1) + μ (L ij.val.2)) + μ (D ij) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ ≤ (ENNReal.ofReal (A * ε) + ENNReal.ofReal (A * ε)) +
          ENNReal.ofReal (B * (2 * ε)) :=
        add_le_add (add_le_add (hLeg _ _ hε) (hLeg _ _ hε))
          (hPair _ _ ij.property _ (by positivity [hε.1]))
      _ = _ := by
        rw [← ENNReal.ofReal_add (mul_nonneg hA hε.1.le) (mul_nonneg hA hε.1.le),
          ← ENNReal.ofReal_add (by positivity [hε.1]) (by positivity [hε.1])]
        congr 1
        dsimp only [K]
        ring
  have hSubset : {p : Shell n | ‖p‖ ≤ 1 ∧ ∃ i j : Fin n, i ≠ j ∧
      invariantMass (nullVec (p i) + nullVec (p j)) ≤ 2 * ε^2} ⊆ ⋃ ij, S ij := by
    rintro p ⟨hp, i, j, hij, hMass⟩
    let ij : I := ⟨(i, j), hij⟩
    apply mem_iUnion.mpr
    refine ⟨ij, ?_⟩
    by_cases hi : ‖p i‖ ≤ ε
    · exact Or.inl (Or.inl ⟨hp, hi⟩)
    by_cases hj : ‖p j‖ ≤ ε
    · exact Or.inl (Or.inr ⟨hp, hj⟩)
    apply Or.inr
    refine ⟨hp, ?_⟩
    change ‖unitDirection (p i) - unitDirection (p j)‖ ≤ 2 * ε
    let d := ‖unitDirection (p i) - unitDirection (p j)‖
    have hi' := hε.1.trans (lt_of_not_ge hi)
    have hj' := hε.1.trans (lt_of_not_ge hj)
    have hDir := late_mass_direction_sq (norm_pos_iff.mp hi') (norm_pos_iff.mp hj')
    have hLegs : ε ^ 2 ≤ ‖p i‖ * ‖p j‖ := by
      rw [pow_two]
      exact mul_le_mul (le_of_not_ge hi) (le_of_not_ge hj) hε.1.le hi'.le
    have hSq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hMass 2
    change invariantMass (nullVec (p i) + nullVec (p j)) ^ 2 ≤ _ at hSq
    rw [hDir] at hSq
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity [hε.1])).mp
    apply le_of_mul_le_mul_left _ (pow_pos hε.1 2)
    change ε^2 * d^2 ≤ ε^2 * (2 * ε)^2
    calc
      _ ≤ (‖p i‖ * ‖p j‖) * d^2 := mul_le_mul_of_nonneg_right hLegs (sq_nonneg _)
      _ ≤ (2 * ε^2)^2 := hSq
      _ = _ := by ring
  calc
    _ ≤ μ (⋃ ij, S ij) := measure_mono hSubset
    _ ≤ ∑' ij, μ (S ij) := measure_iUnion_le _
    _ ≤ ∑' _ : I, ENNReal.ofReal (K * ε) := ENNReal.tsum_le_tsum hS
    _ = ENNReal.ofReal ((Fintype.card I : ℝ) * K * ε) := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]

end QG.Scalar.Scattering
