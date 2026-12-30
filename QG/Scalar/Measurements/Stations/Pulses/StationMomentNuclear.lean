import QG.Scalar.Measurements.Stations.Pulses.StationMomentRank
import QG.Scalar.Measurements.NullFaces.Operators.RealNuclear

/-! Nuclear expansion from finite moment estimates on a dense linear range. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open InnerProductSpace QG.Scalar.Laboratory

set_option autoImplicit false

/-- Moment counts of order `N³` and bounds of order `N⁻⁵` on their
kernels give an absolutely summable rank-one expansion in the given norms. -/
theorem stationMomentNuclear_of_kernel
    {X E F : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (H : X →ₗ[ℝ] E) (hH : DenseRange H) (T : E →L[ℝ] F) {D : ℝ} (hD : 0 ≤ D)
    (hMoment : ∀ N : ℕ, 0 < N → ∃ (ι : Type) (_ : Fintype ι) (M : X →ₗ[ℝ] (ι → ℝ)),
      Fintype.card ι ≤ 36 * N ^ 3 ∧ ∀ x, M x = 0 → ‖T (H x)‖ ≤ D / (N : ℝ) ^ 5 * ‖H x‖) :
    ∃ (r : ℕ → ℕ) (u : (Σ j, Fin (r j)) → F) (v : (Σ j, Fin (r j)) → E),
      (∀ i, ‖u i‖ = 1) ∧ Summable (fun i => ‖v i‖) ∧
      (∑' i, ‖v i‖) ≤ 36 * (‖T‖ + 25 * D) ∧
      HasSum (fun i => rankOne ℝ (u i) (v i)) T := by
  classical
  have hApprox (j : ℕ) : ∃ A : E →L[ℝ] F, FiniteDimensional ℝ A.toLinearMap.range ∧
      Module.finrank ℝ A.toLinearMap.range ≤ 36 * 8 ^ j ∧
      ‖T - A‖ ≤ D * ((1 : ℝ) / 32) ^ j := by
    obtain ⟨ι, hι, M, hCard, hKernel⟩ := hMoment (2 ^ j) (by positivity)
    let := hι
    obtain ⟨A, hFinite, hRank, hError⟩ :=
      stationMomentRank_of_kernel H hH M T (by positivity [hD]) hKernel
    refine ⟨A, hFinite, ?_, ?_⟩
    · rw [Module.finrank_fintype_fun_eq_card] at hRank
      have hPower : ((2 : ℕ) ^ j) ^ 3 = 8 ^ j := by
        rw [← pow_mul, Nat.mul_comm j 3, pow_mul]
        norm_num
      exact (hRank.trans hCard).trans_eq (congrArg (36 * ·) hPower)
    · have hPower : ((↑(2 ^ j : ℕ) : ℝ) ^ 5) = (32 : ℝ) ^ j := by
        push_cast
        rw [← pow_mul, Nat.mul_comm j 5, pow_mul]
        norm_num
      simpa only [hPower, div_eq_mul_inv, one_mul, inv_pow] using hError
  choose A hFinite hRank hError using hApprox
  let _ (j : ℕ) : FiniteDimensional ℝ (A j).toLinearMap.range := hFinite j
  obtain ⟨r, u, v, _, _, hUnit, hSummable, hCost, hSum⟩ :=
    realNuclearExpansion_of_dyadic T A 36 hD hRank hError
  exact ⟨r, u, v, hUnit, hSummable, by simpa only [Nat.cast_ofNat] using hCost, hSum⟩

end QG.Scalar.Measurements.Stations
