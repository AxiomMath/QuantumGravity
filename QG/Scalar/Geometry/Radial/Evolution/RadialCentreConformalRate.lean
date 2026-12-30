import QG.Scalar.Geometry.Radial.Evolution.RadialTemporalWeight
import QG.Scalar.Geometry.Radial.Evolution.RadialBase

/-! Compact-date bounds for the actual conformal temporal derivative. -/

noncomputable section
open Matrix MeasureTheory Set

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Geometry QG.Geometry.Hamiltonian

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

open private scalarOnly_tensor_fields from QG.Canonical.RadialFields

private theorem metric_eq_smul_one {y : Amp} (hy : ScalarOnly y) (z : Aux) :
    (Energy.data y).metric units (Energy.potentials z) =
      fun x => (1 + z.1.1 x) • (1 : Mat3) := by
  funext x i j
  rw [Energy.metric_data]
  simp [spatialMetric, (scalarOnly_tensor_fields hy i j).1, kr, Matrix.one_apply]

private theorem trace_speed_conformal {P : Mat3} (hP : P.trace = 0) (u : ℝ) :
    (Hamiltonian.speed units.gamma (u • (1 : Mat3)) P).trace = 0 := by
  unfold Hamiltonian.speed
  simp [dot3_trace, Matrix.transpose_smul, Matrix.trace_smul, hP]

private theorem trace_conformal_lie (u : Function3) (V : Vector3) (x : Space3) :
    (metricLie (fun y => u y • (1 : Mat3)) V x).trace =
      3 * (∑ k, V k x * partialD u k x) + 2 * u x * divergence V x := by
  have hD (k i : Axis) : entryD (fun y => u y • (1 : Mat3)) k i i = partialD u k := by
    unfold entryD
    simp [Matrix.smul_apply]
  simp only [metricLie, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, lieMetric, hD,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    divergence, eq_comm]
  ring

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The temporal conformal trace is pure shift transport and compression
on the scalar-only radial centre. Its normal term has zero trace. -/
theorem radial_centre_conformal_temporal_rate_eq_shift (A : Canonical.BH.Continuation g J)
    (t : ℝ) (x : Space3) :
    let z := A.a t
    HasDerivAt (fun s => (A.a s).1.1 x)
      ((∑ k, z.2.2 k x * partialD z.1.1 k x) +
        (2 / 3) * (1 + z.1.1 x) * divergence z.2.2 x) t := by
  dsimp only
  let z := A.a t
  have hy : ScalarOnly (A.y t) := (A.lift t).1
  have h := radial_centre_conformal_temporal_rate A t x
  dsimp only at h
  change HasDerivAt _ ((generator units (Energy.data (A.y t)) (Energy.potentials z)
    (1 + z.2.1) z.2.2 x).metric.trace / 3) t at h
  refine h.congr_deriv ?_
  change (((1 + z.2.1 x) • Hamiltonian.speed units.gamma
    ((Energy.data (A.y t)).metric units (Energy.potentials z) x)
    ((Energy.data (A.y t)).momentum units (Energy.potentials z) x) +
    metricLie ((Energy.data (A.y t)).metric units (Energy.potentials z)) z.2.2 x).trace / 3) = _
  rw [Matrix.trace_add, Matrix.trace_smul, metric_eq_smul_one hy,
    trace_speed_conformal (by rw [Energy.momentum_data]; exact scalar_momentum_trace units hy z x),
    trace_conformal_lie]
  have hDu (k : Axis) : partialD (fun y => 1 + z.1.1 y) k x = partialD z.1.1 k x := by
    unfold partialD
    rw [fderiv_const_add 1]
  simp only [hDu]
  ring

/-- Uniform spatial sup bound on the actual conformal time derivative,
on each compact date set. The constant depends on the continuation
and that compact set through first spatial auxiliary bounds. -/
theorem radial_centre_conformal_temporal_rate_bound (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ x : Space3, |deriv (fun s => (A.a s).1.1 x) t| ≤ C := by
  obtain ⟨B, hB, hAux⟩ := continuation_centre_auxiliary_spatialDerivative_norms_on_compact A hK 1
  let n : ℝ := Fintype.card Axis
  refine ⟨n * B * B + (2 / 3) * (1 + B) * (n * B), by positivity, fun t ht x => ?_⟩
  let z := A.a t
  have hBound (q : AuxiliarySlot) (l : List Axis) (hl : l.length ≤ 1) :
      |spatialDerivative (auxiliarySlot z q) l x| ≤ B :=
    Real.norm_eq_abs _ ▸ (hAux t ht q l hl).1 x
  have hX : |1 + z.1.1 x| ≤ 1 + B := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]
    exact add_le_add_right (show |z.1.1 x| ≤ B from hBound (false, none) [] (by simp)) 1
  have hV (k : Axis) : |z.2.2 k x| ≤ B := hBound (true, some k) [] (by simp)
  have hGrad (k : Axis) : |partialD z.1.1 k x| ≤ B := hBound (false, none) [k] (by simp)
  have hDiv : |divergence z.2.2 x| ≤ n * B := by
    unfold divergence
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun k _ => hBound (true, some k) [k] (by simp)).trans
        (by simp [n, nsmul_eq_mul]))
  have hTrans : |∑ k, z.2.2 k x * partialD z.1.1 k x| ≤ n * B * B := by
    calc
      _ ≤ ∑ k : Axis, |z.2.2 k x * partialD z.1.1 k x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Axis, B * B := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (hV k) (hGrad k) (abs_nonneg _) hB
      _ = n * B * B := by simp [n, nsmul_eq_mul, mul_assoc]
  rw [(radial_centre_conformal_temporal_rate_eq_shift A t x).deriv]
  apply (abs_add_le _ _).trans (add_le_add hTrans ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 / 3 : ℝ))]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hX (by norm_num)) hDiv (abs_nonneg _) (by positivity)

end QG.Scalar.Geometry.Dirichlet
