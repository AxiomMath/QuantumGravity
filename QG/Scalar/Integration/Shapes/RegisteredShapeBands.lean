import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonDyadColours

/-! The pre-fit shape bands on all settings in the prescribed mass window. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (reserve)

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Scalar.Microscopic.PhysicalPolygonDyadColours (colour dyadBand dyadScale exists_residue_dyad_disjoint ttBand)
open private eventually_scalar_small reserve_comparison from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonDyadColours

set_option autoImplicit false

/-- One floor gives the reserve cap, TT band containment and disjoint
bands at distinct dyads of the same residue. -/
theorem exists_bands :
    ∃ period : ℕ, ∃ hp : 0 < period, ∃ N : ℕ,
      (∀ t : ScalarModel.BH.IdleLaw.Setting, N ≤ t.1 → t.2.1 ∈ Icc (0.45 * r t.1) (2.1 * r t.1) →
        reserve t ≤ 6 * r t.1 ∧ ttBand 1 1 t ⊆ dyadBand 1 1 t.1) ∧
      ∀ j k : ℕ, N ≤ j → N ≤ k → j ≠ k → colour hp j = colour hp k →
        Disjoint (dyadBand 1 1 j) (dyadBand 1 1 k) := by
  obtain ⟨period, hp, hdisjoint⟩ :=
    exists_residue_dyad_disjoint (lo := 1) (hi := 1) (by norm_num)
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hlog := (Real.tendsto_log_atTop.comp hr).eventually_ge_atTop (1 : ℝ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hr.eventually_ge_atTop (9 : ℝ)).and (hlog.and eventually_scalar_small))
  refine ⟨period, hp, max 1 N, ?_, ?_⟩
  · intro t ht hmass
    obtain ⟨hR, hLog, hScalar⟩ := hN t.1 ((le_max_right _ _).trans ht)
    obtain ⟨hlo, hhi⟩ := reserve_comparison t hR hmass
    have hroot : 1 ≤ Real.sqrt (Real.log (r t.1)) := by
      apply Real.le_sqrt_of_sq_le
      rw [one_pow]
      exact hLog
    have hScale : dyadScale t.1 ≤ r t.1 := div_le_self (by unfold r; positivity) hroot
    refine ⟨hhi.trans (mul_le_mul_of_nonneg_left hScale (by norm_num)), ?_⟩
    intro z hz
    simp only [ttBand, dyadBand, mem_Icc, one_mul, mul_one] at hz ⊢
    exact ⟨by linarith only [hlo, hScalar, hz.1], by linarith only [hhi, hz.2]⟩
  · intro j k hj hk hne hcolour
    exact hdisjoint j k ((le_max_left _ _).trans hj) ((le_max_left _ _).trans hk) hne hcolour

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
