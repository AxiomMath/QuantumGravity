import QG.Scalar.Measurements.Stations.Writing.StationWriterPolynomial

/-! Norm transfer for a writer polynomial along simultaneous strong
limits of unitary conjugates of its generators. -/

noncomputable section

open Filter
open scoped Topology
open QG.ScalarModel QG.Recognition

namespace QG.Scalar.Measurements.Stations

open private amplify_idleAxis from QG.Scalar.Integration.Calibration.NormalWeylState

set_option autoImplicit false

/-- Strong convergence of each conjugated generator bounds the norm of
the limiting writer polynomial by the norm of the original one. -/
theorem stationWriterPolynomial_norm_le {H : Hilbert} {ι : Type} [Fintype ι]
    (W W' : Amp → Op H) (r : ι → ℕ) (f : ι → Amp) (a : ι → ℂ)
    (U : ℕ → Unitary H H)
    (hU : ∀ i v, Tendsto (fun n => U n (W' (f i) ((U n).symm v)))
      atTop (𝓝 (W (f i) v))) :
    ‖stationWriterPolynomial W r f a‖ ≤ ‖stationWriterPolynomial W' r f a‖ := by
  let A := stationWriterPolynomial W r f a
  let B := stationWriterPolynomial W' r f a
  let L (n : ℕ) := amplify ℕ (U n).toLinearIsometry.toContinuousLinearMap
  apply A.opNorm_le_bound (norm_nonneg B)
  intro v
  have hLimit : Tendsto (fun n => L n (B ((U n).symm v))) atTop (𝓝 (A v)) := by
    simp only [L, A, B, stationWriterPolynomial, sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, map_sum, map_smul, amplify_idleAxis]
    exact tendsto_finsetSum _ fun i _ =>
      (((idleAxis H (r i)).continuous.tendsto _).comp (hU i v)).const_smul (a i)
  apply le_of_tendsto hLimit.norm
  exact Eventually.of_forall fun n => calc
    ‖L n (B ((U n).symm v))‖ = ‖B ((U n).symm v)‖ := amplifyUnit (U n) _
    _ ≤ ‖B‖ * ‖(U n).symm v‖ := B.le_opNorm _
    _ = ‖B‖ * ‖v‖ := by rw [(U n).symm.norm_map]

end QG.Scalar.Measurements.Stations
