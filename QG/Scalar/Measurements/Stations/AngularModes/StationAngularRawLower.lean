import QG.Scalar.Measurements.Stations.AngularModes.StationAngularAxial
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularLattice
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularRaw

/-! Uniform axial lower bound on the raw N⁻²-scaled synthesis. -/

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- One lower constant works for all disks at the common scale p and
all subsets of the grid, with no loss in the number of bands. -/
theorem StationAngularCutoff.raw_axial {O : Disk} {p : ℕ} (T : StationAngularCutoff O p)
    {L A u D : ℝ} {N : ℕ} {k : Scale N} (G : StationAngularLattice k p L A u D)
    (a : Fin k.cols × Fin k.s → ℝ) :
    let f := stationPotentialSum (fun i => T.raw N (G.m i)) a
    (2*Real.pi^2/((p:ℝ)*p)*u^2)/(N:ℝ)^2 * (∑ i, (a i)^2) ≤
      ∫ n : Angle, (n.val 0 * partialD f 1 n.val - n.val 1 * partialD f 0 n.val)^2 ∂solid := by
  dsimp only
  rw [T.raw_sum]
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr G.scale
  have hu := G.aperture.2.2.1
  have h := T.axial_lower G.m.injective G.positive 0 (fun i => a i / (N:ℝ)^2)
    (stationAngularWave_smooth T.bump_smooth T.bump_nonzero_first _ _ _ _)
  refine le_trans ?_ h
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc
    _ = 2*Real.pi^2/((p:ℝ)*p) * ((a i/(N:ℝ)^2)^2 * (u*N)^2) := by
      field_simp
    _ ≤ 2*Real.pi^2/((p:ℝ)*p) * ((a i/(N:ℝ)^2)^2 * ((p:ℝ)*(G.m i).2)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (G.lower i).le 2) (sq_nonneg _)) (by positivity)
    _ = _ := by rw [mul_pow (a i / (N:ℝ)^2)]

end QG.Scalar.Measurements.Stations
