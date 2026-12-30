import QG.Scalar.Scattering.Collision.Occupation.PairEnergyCountBound
import QG.Scalar.Scattering.PairComparison.PairLiftClosure

/-! The normalized two-body Schur estimates suffice for both closure premises. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

/-- On a bounded-energy fibre the normalized row and column bounds also
control the original kernel. -/
theorem pairFibreSchurBound_of_energy_normalized {M : KernelRS 2 2} {D : ℝ}
    (h : PairFibreSchurBound (pairEnergyNormalizedKernel M) D) : PairFibreSchurBound M D := by
  intro i j
  obtain ⟨C, hC, hrow⟩ := h i j
  let E := max D 0
  have hE : 0 ≤ E := le_max_right _ _
  refine ⟨E * C, mul_nonneg hE hC, ?_⟩
  intro P hP hD a
  have hp : 0 < P.1 := (norm_nonneg _).trans_lt hP
  have hPE : P.1 ≤ E := hD.trans (le_max_left _ _)
  have hnorm (b d : Angle) :
      ‖M (boostedRestPair P b) (boostedRestPair P d) i j‖ₑ =
        ENNReal.ofReal P.1 * ‖pairEnergyNormalizedKernel M (boostedRestPair P b)
          (boostedRestPair P d) i j‖ₑ := by
    have hmul :
        (P.1 : ℂ) * pairEnergyNormalizedKernel M (boostedRestPair P b) (boostedRestPair P d) i j =
          M (boostedRestPair P b) (boostedRestPair P d) i j := by
      unfold pairEnergyNormalizedKernel
      rw [total_boostedRestPair P hP b]
      exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne'))
    rw [← hmul, enorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hp.le]
  have hb := hrow P hP hD a
  simp_rw [hnorm, lintegral_const_mul' (ENNReal.ofReal P.1) _ ENNReal.ofReal_ne_top]
  rw [ENNReal.ofReal_mul hE]
  exact ⟨mul_le_mul (ENNReal.ofReal_le_ofReal hPE) hb.1 (by positivity) (by positivity),
    mul_le_mul (ENNReal.ofReal_le_ofReal hPE) hb.2 (by positivity) (by positivity)⟩

/-- Normalized pair Schur bounds and the original choice of soft ratio imply
self-adjoint closure of the auxiliary signed pair-and-mark prescription. -/
theorem pairPrescription_selfAdjoint_of_energy_schur (p : Packets x) (A : CollisionData)
    (hA : A.ratio = ratio)
    (hSchur : ∀ D, PairFibreSchurBound (pairEnergyNormalizedKernel (pairKernel A c false)) D) :
    IsSelfAdjoint (collisionLiftCoreOperator (symmetric_prescription A c false)
      (pairPrescription_liftIntegrable p A hA (fun D => pairFibreSchurBound_of_energy_normalized (hSchur D)))
      (signed_count_bound_of_pair_energy_schur p A hA hSchur)).closure :=
  pairPrescription_selfAdjoint p A hA (fun D => pairFibreSchurBound_of_energy_normalized (hSchur D))
    (signed_count_bound_of_pair_energy_schur p A hA hSchur)

end QG.Scalar.Scattering
