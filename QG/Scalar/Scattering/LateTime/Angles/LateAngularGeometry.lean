import QG.Scalar.Scattering.Collision.Occupation.FixedTotalPairInvariantAngle
import QG.Scalar.Scattering.PairComparison.PairBandSupport

/-! The fixed-total pair angle controls the virtualities and its laboratory secants. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.ActiveBands

theorem late_angular_transfer_floor (p q : Shell 2)
    (hp : total p ∈ futureCone) (ht : total p = total q) (i j : Spins 2)
    (A : Finset (PairIndex 2 2)) (ha : A ∈ internal (PairIndex 2 2)) :
    invariantMass (total p)^2 * (pairDistance p q i j / 4) ≤
      |squareMass (signedLegs p q) A| := by
  let P := total p
  let m := invariantMass P
  obtain ⟨x, hx⟩ := pair_has_restAngle p hp
  obtain ⟨y, hy⟩ := pair_has_restAngle q (ht ▸ hp)
  have hy' : q = boostedRestPair P y := hy.trans (congrArg (boostedRestPair · y) ht.symm)
  have hDistance : pairDistance p q i j = 4 * pairFraction x y := by
    rw [hx, hy', pairDistance_boostedRestPair P hp]
  have hFloor : m^2 * pairFraction x y ≤ |squareMass (signedLegs p q) A| := by
    rw [hx, hy', signedLegs_boostedRestPair P hp, squareMass_lorentz]
    exact opposite_internal m (invariantMass_pos_of_future P hp) x y A ha
  rw [hDistance, show 4 * pairFraction x y / 4 = pairFraction x y by ring]
  exact hFloor

private theorem lateAngularGeometry_minkowski_sub (a b c : Space3) :
    |minkowski (nullVec a) (nullVec c) - minkowski (nullVec b) (nullVec c)| ≤
      2 * ‖a - b‖ * ‖c‖ := by
  have h :
      minkowski (nullVec a) (nullVec c) - minkowski (nullVec b) (nullVec c) =
        -(‖a‖ - ‖b‖) * ‖c‖ + ⟪a-b,c⟫_ℝ := by
    simp only [minkowski, nullVec, inner_sub_left]
    ring
  rw [h]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_neg, abs_of_nonneg (norm_nonneg c)]
  exact (add_le_add
    (mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le a b) (norm_nonneg c))
    (abs_real_inner_le_norm (a-b) c)).trans_eq (by ring)

theorem late_angular_cos_secant {δ : ℝ} (hδ : 0 < δ) (p q v : Shell 2)
    (ht : total p = total q) (hv : total v = total q) (hq : total q ∈ futureCone)
    (he : (total q).1 ≤ 1) (hm : δ ≤ invariantMass (total q)) (i j : Spins 2) :
    |pairCos p q i j - pairCos v q i j| ≤ (8/δ^2)*‖p-v‖ := by
  let M := invariantMass (total q)
  let m (w : Shell 2) := minkowski (nullVec (w (lead i))) (nullVec (q (lead j)))
  have hLeg (l : Fin 2) : ‖q l‖ ≤ 1 := by
    calc
      _ ≤ ∑ a, ‖q a‖ := Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ l)
      _ = (total q).1 := by simp only [total, Prod.fst_sum, nullVec]
      _ ≤ 1 := he
  have hCoord : ‖p (lead i) - v (lead i)‖ ≤ ‖p - v‖ := norm_le_pi_norm (p - v) (lead i)
  have hEq : pairCos p q i j - pairCos v q i j = (4 / M^2) * (m p - m v) := by
    rw [pairCos_eq_invariant_transfer p q (ht.symm ▸ hq) ht,
      pairCos_eq_invariant_transfer v q (hv.symm ▸ hq) hv, ht, hv]
    change (1 + 4 * m p / M^2) - (1 + 4 * m v / M^2) = _
    ring
  have hFactor : 0 ≤ 4 / M^2 := div_nonneg (by norm_num) (sq_nonneg _)
  have hDiff : |m p - m v| ≤ 2 * ‖p - v‖ := by
    calc
      _ ≤ 2 * ‖p (lead i) - v (lead i)‖ * ‖q (lead j)‖ := lateAngularGeometry_minkowski_sub _ _ _
      _ ≤ 2 * ‖p (lead i) - v (lead i)‖ :=
        mul_le_of_le_one_right (by positivity) (hLeg (lead j))
      _ ≤ _ := mul_le_mul_of_nonneg_left hCoord (by norm_num)
  rw [hEq, abs_mul, abs_of_nonneg hFactor]
  calc
    _ ≤ (4 / M^2) * (2 * ‖p - v‖) := mul_le_mul_of_nonneg_left hDiff hFactor
    _ = (8 / M^2) * ‖p - v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (pow_pos hδ 2) (pow_le_pow_left₀ hδ.le hm 2))
      (norm_nonneg _)

end QG.Scalar.Scattering
