import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalExitWeight

/-! The cubic physical-exit bound with a positive occupation weight. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel

open private spinWeight spinWeight_pos spinWeight_eq physicalColumn_norm_le
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedColumn

set_option maxHeartbeats 1000000 in
/-- The same positive antitone ceilings work for every nonnegative fixed
occupation weight. At small positive mass the encoded bare exit obeys the
cubic mass bound on the exact measured angular and outgoing spaces. -/
theorem exists_fixedTotalWeightedPhysicalMixedColumn_bound
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (c : Constants) (α : ℝ), 0 ≤ α → ∃ C ≥ (0 : ℝ), ∃ b : ℕ,
        ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) → A.Rs ≤ 1/2 → ∀ (P : futureCone),
          let z := c.vertex * invariantMass P
          z < 1 →
            Summable (fun n : ℕ => ‖(Real.exp (α*n) : ℂ) •
              fixedTotalPhysicalOrdinaryColumnTerm A c P n‖) ∧
            ‖fixedTotalWeightedPhysicalMixedColumn A c α P‖ ≤
              C * z^3 * (1 + Real.log (1/z))^b := by
  obtain ⟨R, hRa, hRp, hRc, hBudget⟩ := exists_ordinaryMixedRestColumnLp_weighted_sum cap hcap
  refine ⟨R, hRa, hRp, hRc, ?_⟩
  intro c α hα
  let θ := α + 2 * Real.log 10
  have hθ : 0 ≤ θ := add_nonneg hα (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  obtain ⟨C, hC, hOrd⟩ := hBudget θ hθ
  obtain ⟨D, hD, b, hMark⟩ := exists_markedPhysicalRestColumnLp_cubic c
  let M := Real.exp α * (spinWeight 1 * D)
  have hM : 0 ≤ M := mul_nonneg (Real.exp_nonneg _) (mul_nonneg (spinWeight_pos 1).le hD)
  refine ⟨2*C+M, add_nonneg (mul_nonneg (by norm_num) hC) hM, max 15 b, ?_⟩
  intro A hA hRs P z hz
  let L := 1 + Real.log (1/z)
  have hzPos : 0 < z := mul_pos (vertex_pos c) (invariantMass_pos_of_future P P.property)
  have hL : 1 ≤ L := le_add_of_nonneg_right
    (Real.log_nonneg ((le_div_iff₀ hzPos).mpr (by simpa using hz.le)))
  let g (n : ℕ) := (Real.exp (α*n) : ℂ) • fixedTotalPhysicalOrdinaryColumnTerm A c P n
  let w (n : ℕ) := Real.exp (θ * ((n+2 : ℕ) : ℝ)) * ‖ordinaryMixedRestColumnLp A c n P‖
  obtain ⟨hSum, hPow⟩ : Summable w ∧ (∑' n, w n) ≤ C * z^3 * L^15 :=
    hOrd A hA c P.property hz.le
  have hTerm (n : ℕ) : ‖g n‖ ≤ 2 * w n := by
    have hSpin := physicalColumn_norm_le n P (ordinaryMixedRestColumnLp A c n P)
    change ‖fixedTotalPhysicalOrdinaryColumnTerm A c P n‖ ≤ _ at hSpin
    have he : α * (n : ℝ) + (2 * Real.log 10) * ((n+2 : ℕ) : ℝ) ≤
        θ * ((n+2 : ℕ) : ℝ) := by
      dsimp only [θ]
      rw [add_mul]
      exact add_le_add_left
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show n ≤ n+2 by omega)) hα) _
    dsimp only [g]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine (mul_le_mul_of_nonneg_left hSpin (Real.exp_nonneg _)).trans ?_
    rw [spinWeight_eq, show Real.exp (α * (n : ℝ)) *
        (2 * Real.exp (2 * Real.log 10 * ((n+2 : ℕ) : ℝ)) * ‖ordinaryMixedRestColumnLp A c n P‖) =
        2 * (Real.exp (α * (n : ℝ) + 2 * Real.log 10 * ((n+2 : ℕ) : ℝ)) *
          ‖ordinaryMixedRestColumnLp A c n P‖) by rw [Real.exp_add]; ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (norm_nonneg _)) (by norm_num)
  have hGs : Summable (fun n => ‖g n‖) :=
    (hSum.mul_left 2).of_nonneg_of_le (fun _ => norm_nonneg _) hTerm
  have hG : ‖∑' n, g n‖ ≤ (2*C) * z^3 * L^15 := by
    refine (norm_tsum_le_tsum_norm hGs).trans ((hGs.tsum_le_tsum hTerm (hSum.mul_left 2)).trans ?_)
    rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left hPow (by norm_num)).trans_eq (by ring)
  have hAdded : ‖(Real.exp α : ℂ) • fixedTotalPhysicalAddedColumnTerm A c P‖ ≤ M * z^3 * L^b := by
    have hSpin := physicalColumn_norm_le 1 P (markedPhysicalRestColumnLp A c P)
    change ‖fixedTotalPhysicalAddedColumnTerm A c P‖ ≤ _ at hSpin
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hm := hMark A P hRs P.property hz
    refine (mul_le_mul_of_nonneg_left
      (hSpin.trans (mul_le_mul_of_nonneg_left hm (spinWeight_pos 1).le)) (Real.exp_nonneg _)).trans_eq ?_
    dsimp only [M, L]
    ring
  refine ⟨hGs, ?_⟩
  calc
    _ ≤ (2*C) * z^3 * L^15 + M * z^3 * L^b := (norm_add_le _ _).trans (add_le_add hG hAdded)
    _ ≤ (2*C) * z^3 * L^(max 15 b) + M * z^3 * L^(max 15 b) := by
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    _ = _ := by ring

end QG.Scalar.Scattering
