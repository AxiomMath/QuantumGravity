import QG.Scalar.Measurements.Stations.AngularModes.StationAngularEntries
import QG.Scalar.Measurements.Stations.AngularModes.StationOddCoefficients
import QG.Scalar.Measurements.Stations.AngularModes.StationOddMoment

/-! Transfer a per-disk moment bound through angular correction and radial synthesis. -/

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.Canonical.StationPlacement QG.Canonical.StationRows
open scoped BigOperators Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Synthesizing mixed potentials applies the mixing matrix to the coefficients. -/
theorem stationPotentialSum_mix {ι : Type} [Fintype ι] (g : ι → Function3)
    (R : Matrix ι ι ℝ) (a : ι → ℝ) :
    stationPotentialSum (stationAngularMix g R) a = stationPotentialSum g (R.mulVec a) := by
  funext x
  simp only [stationPotentialSum, stationAngularMix, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The full array moment costs at most the per-disk bound times the squared
operator norm bound for the correction. -/
theorem StationOddMenu.moment_bound {N : ℕ} {k : Scale N} {O : Fin 5 → Disk}
    (M : StationOddMenu k O) (hO : Pairwise fun i j => Disjoint (O i).region (O j).region)
    {g : Fin 5 → Fin k.cols × Fin k.s → Function3}
    {R : Fin 5 → Matrix (Fin k.cols × Fin k.s) (Fin k.cols × Fin k.s) ℝ}
    (hm : ∀ d, M.test d = stationAngularMix (g d) (R d))
    {K C : ℝ} (hK : 0 ≤ K) (hC : ∀ d, ‖R d‖ ≤ C) (P : Polynomial ℝ)
    (h : ∀ d a, stationOddMoment P (stationPotentialSum (g d) a) ≤ K * ∑ i, (a i)^2)
    (A : Layout k) (a : A.Ports → Bool → ℝ) :
    (∑' m, P.eval (angular m) * M.modeMass A a m) ≤ K*C^2 * ∑ i, ∑ s, (a i s)^2 := by
  have hFiber (v : Fin k.cols × Fin k.s × Fin 5 → ℝ) :
      (∑ d : Fin 5, stationOddMoment P
        (stationPotentialSum (M.test d) (fun i => v (i.1, i.2, d)))) ≤ K*C^2 * ∑ j, (v j)^2 := by
    let w (d : Fin 5) (i : Fin k.cols × Fin k.s) := v (i.1, i.2, d)
    have hDisk (d : Fin 5) :
        stationOddMoment P (stationPotentialSum (M.test d) (w d)) ≤ K*C^2 * ∑ i, (w d i)^2 := by
      rw [hm d, stationPotentialSum_mix]
      calc
        _ ≤ K * ∑ i, ((R d).mulVec (w d) i)^2 := h d _
        _ ≤ K * (‖R d‖^2 * ∑ i, (w d i)^2) :=
          mul_le_mul_of_nonneg_left (stationAngularAction (R d) (w d)) hK
        _ ≤ K*C^2 * ∑ i, (w d i)^2 := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hC d) 2)
            (Finset.sum_nonneg fun i _ => sq_nonneg (w d i))) hK
    have hReindex : (∑ j, (v j)^2) = ∑ d, ∑ i, (w d i)^2 := by
      calc
        _ = ∑ i : (Fin k.cols × Fin k.s) × Fin 5, (v (i.1.1, i.1.2, i.2))^2 :=
          ((Equiv.prodAssoc (Fin k.cols) (Fin k.s) (Fin 5)).sum_comp (fun j => (v j)^2)).symm
        _ = _ := Fintype.sum_prod_type_right _
    calc
      _ ≤ ∑ d, K*C^2 * ∑ i, (w d i)^2 := Finset.sum_le_sum fun d _ => hDisk d
      _ = _ := by rw [← Finset.mul_sum, hReindex]
  obtain ⟨z, hz, hle⟩ := M.modeMass_weighted A a (fun m => P.eval (angular m)) fun v =>
    ⟨_, M.moment hO v P, hFiber v⟩
  rw [hz.tsum_eq]
  exact hle

end QG.Scalar.Measurements.Stations
