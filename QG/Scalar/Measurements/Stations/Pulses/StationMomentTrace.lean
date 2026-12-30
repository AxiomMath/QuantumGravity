import QG.Scalar.Measurements.Stations.Pulses.StationMomentBracket
import QG.Scalar.Measurements.Stations.Pulses.StationMomentBare
import QG.Scalar.Measurements.Stations.Pulses.StationMomentQuadratic
import QG.Scalar.Measurements.Stations.Pulses.StationMomentRankCost

/-! The scalar centre of a symmetric quadratic and its rank bound. -/

noncomputable section
open scoped Classical Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical.StationFlags

set_option autoImplicit false

variable {ι : Type} [Fintype ι] {H : Hilbert}

def stationMomentWeight (a : ℕ) (q : ι → Option Bit) :
    Matrix (ι × Bool) (ι × Bool) ℝ :=
  Matrix.diagonal fun i => if (q i.1).isSome then 2*(a:ℝ)+1 else 1

omit [Fintype ι] in
private theorem stationMomentTrace_entry {a : ℕ} (ha : 14 ≤ a) (q : ι → Option Bit)
    (i j : ι × Bool) :
    (if j.1 = i.1 then stationMomentBase a q j.1 [j.2,i.2] else 0) =
      (stationMomentWeight a q i j : ℂ) + Complex.I * (symplecticMatrix ι i j : ℂ) := by
  rcases i with ⟨i,s⟩
  rcases j with ⟨j,t⟩
  by_cases hij : i = j
  · subst j
    simp only [eq_self, ite_true, stationMomentBase, (stationMomentEntry_low ha (q i)).2.2]
    cases s <;> cases t <;> cases hq : q i <;>
      simp [stationMomentCov, stationMomentWeight, symplecticMatrix, hq]
  · have hp : (i,s) ≠ (j,t) := fun h => hij (congrArg Prod.fst h)
    simp [stationMomentWeight, symplecticMatrix, hij, Ne.symm hij, hp]

theorem stationMomentTrace {a : ℕ} (ha : 14 ≤ a) (q : ι → Option Bit)
    (R : ι × Bool → Module.End ℂ H.E) (M : Matrix (ι × Bool) (ι × Bool) ℝ)
    (hM : Mᵀ = M) :
    let W := stationMomentWeight a q
    stationMomentQuadratic R (stationMomentBase a q) M =
      stationMomentRaw R M - ((M*W).trace : ℂ) • (1 : Module.End ℂ H.E) ∧
    ‖W‖ ≤ 2*(a:ℝ)+1 ∧ |(M*W).trace| ≤ (M.rank:ℝ) * ‖M‖ * (2*(a:ℝ)+1) := by
  let W := stationMomentWeight a q
  let J := symplecticMatrix ι
  change stationMomentQuadratic R (stationMomentBase a q) M =
    stationMomentRaw R M - ((M*W).trace : ℂ) • (1 : Module.End ℂ H.E) ∧
    ‖W‖ ≤ 2*(a:ℝ)+1 ∧ |(M*W).trace| ≤ (M.rank:ℝ) * ‖M‖ * (2*(a:ℝ)+1)
  have hskew : (∑ i, ∑ j, M i j * J i j) = 0 := by
    have hneg : (∑ i, ∑ j, M i j * J i j) = -(∑ i, ∑ j, M i j * J i j) := by
      calc
        _ = ∑ i, ∑ j, M j i * J j i := Finset.sum_comm
        _ = ∑ i, ∑ j, -(M i j * J i j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hm : M j i = M i j := congrFun (congrFun hM i) j
          have hj : J j i = -J i j :=
            congrFun (congrFun (station_symplectic_transpose ι) i) j
          rw [hm, hj, mul_neg]
        _ = _ := by simp only [Finset.sum_neg_distrib]
    linarith only [hneg]
  have htrace : (∑ i, ∑ j, M i j * W i j) = (M*W).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    by_cases hij : i = j
    · subst j
      rfl
    · simp [W, stationMomentWeight, hij, Ne.symm hij]
  have hcentre :
      (∑ i, ∑ j, (M i j : ℂ) * ((W i j : ℂ) + Complex.I * (J i j : ℂ))) =
        ((M*W).trace : ℂ) := by
    calc
      _ = ((∑ i, ∑ j, M i j * W i j : ℝ) : ℂ) +
          Complex.I * ((∑ i, ∑ j, M i j * J i j : ℝ) : ℂ) := by
        simp only [Complex.ofReal_sum, Complex.ofReal_mul, mul_add, Finset.sum_add_distrib,
          Finset.mul_sum, mul_left_comm (M _ _ : ℂ) Complex.I]
      _ = _ := by rw [htrace, hskew, Complex.ofReal_zero, mul_zero, add_zero]
  have hweight : ‖W‖ ≤ 2*(a:ℝ)+1 := by
    change ‖stationMomentWeight a q‖ ≤ _
    rw [stationMomentWeight, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    by_cases hi : (q i.1).isSome
    · rw [ite_eq_left hi, Real.norm_of_nonneg (by positivity)]
    · rw [ite_eq_right hi, norm_one]
      linarith only [Nat.cast_nonneg (α := ℝ) a]
  refine ⟨?_, hweight, ?_⟩
  · simp only [W, J] at hcentre
    simp only [stationMomentQuadratic, stationMomentRaw, stationMomentTrace_entry ha q,
      smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul, hcentre, W]
  · calc
      _ ≤ ((M*W).rank:ℝ) * ‖M*W‖ := stationMomentTraceCost (M*W)
      _ ≤ (M.rank:ℝ) * (‖M‖ * ‖W‖) := by
        exact mul_le_mul (by exact_mod_cast Matrix.rank_mul_le_left M W)
          (Matrix.l2_opNorm_mul M W) (norm_nonneg _) (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hweight (norm_nonneg M)) (Nat.cast_nonneg _)

end QG.Scalar.Measurements.Stations
