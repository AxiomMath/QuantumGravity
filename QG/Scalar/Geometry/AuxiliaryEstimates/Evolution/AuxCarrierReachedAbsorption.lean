import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighCoefficient

/-! The exact time and space rows inherit the common configuration price.
The actual time row then satisfies the order-nine absorption threshold. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 2500
set_option maxHeartbeats 800000

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

/-- At the manuscript scaling, the tenth-order configuration bounds for
the uncut entrance and cutoff increment supply a common tenth-order
coefficient price for the exact undivided rows and absorb the time
commutator. The small harmonic fit is an explicit separate input. -/
theorem eventually_reached_cylinderUndividedRows_absorb {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ)
    {KT : ℝ≥0∞} (hKT : KT < ∞) {C : ℝ} (hC : 0 ≤ C) :
    ∃ δ D : ℝ, 0 < δ ∧ 0 ≤ D ∧
      ∀ᶠ S : ℝ in atTop,
        let ε := S ^ (-1/2000 : ℝ)
        let H := S ^ (1/100 : ℝ) * weakScale S ^ 2
        let HT := D * H
        (2 : ℝ≥0∞)^9 * (KT * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) * ENNReal.ofReal HT *
          (Fintype.card (Fin 8 → Option Index) : ℝ≥0∞)) ≤ ENNReal.ofReal (1/16) ∧
        ∀ (n : ℕ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState),
          let Z := configurationSources s n a u
          ‖Z‖ < δ →
          (∀ j, carrierRescaledNorm ε 5 (sourceDensity s (a j)) ≤ ENNReal.ofReal (C * H)) →
          (∀ j, carrierRescaledNorm ε 5 (fun l ξ => u (.inl j) (l,ξ)) ≤ ENNReal.ofReal (C * H)) →
          (∀ k, carrierRescaledNorm ε 5 (fun l ξ =>
            cylinderUndividedCoefficient P M s Z k (l,ξ)) ≤ ENNReal.ofReal HT) ∧
          (∀ b k, carrierRescaledNorm ε 5 (fun l ξ =>
            cylinderUndividedTimeTail P M s Z b k (l,ξ)) ≤ ENNReal.ofReal HT) ∧
          (∀ i b k, carrierRescaledNorm ε 5 (fun l ξ =>
            cylinderUndividedSpaceTail P M s Z i b k (l,ξ)) ≤ ENNReal.ofReal HT) := by
  obtain ⟨δ,hδ,K,hK,hBound⟩ := exists_reached_cylinderUndividedCoefficient_rescaled_le P M s 5
  let D := 2 * K.toReal * C
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) hC
  refine ⟨δ,D,hδ,hD,?_⟩
  filter_upwards [eventually_carrierTimeComm_absorption_small hKT hD,
    eventually_gt_atTop (1 : ℝ)] with S hAbs hS
  intro ε H HT
  refine ⟨hAbs,?_⟩
  intro n a u Z hZ ha hu
  have hH : 0 ≤ H := mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans hS).le _) (sq_nonneg _)
  have hCH : 0 ≤ C * H := mul_nonneg hC hH
  have hPrice :
      K * (ENNReal.ofReal (C * H) + ENNReal.ofReal (C * H)) = ENNReal.ofReal HT := by
    rw [← ENNReal.ofReal_add hCH hCH, ← ENNReal.ofReal_toReal hK.ne,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    congr 1
    dsimp [HT,D]
    ring
  have hCoeff k := (hBound n a u hZ ε ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top ha hu k).trans_eq hPrice
  have hZero : carrierRescaledNorm ε 5 (fun l ξ => (0 : CylinderL1) (l,ξ)) ≤ ENNReal.ofReal HT := by
    have hz : (fun p : PhaseFrequency => cylinderRescaledMode ε 5
        (fun l ξ => (0 : CylinderL1) (l,ξ)) p) =ᵐ[phaseFrequencyMeasure] 0 := by
      filter_upwards [Lp.coeFn_zero ℂ 1 phaseFrequencyMeasure] with p hp
      change (0 : CylinderL1) p = 0 at hp
      change (_ : ℂ) * (0 : CylinderL1) p = 0
      rw [hp, mul_zero]
    unfold carrierRescaledNorm
    rw [eLpNorm_congr_ae hz, eLpNorm_zero]
    exact zero_le
  refine ⟨hCoeff,?_,?_⟩
  · intro b k
    induction b using Fin.cases <;> induction k using Fin.cases
    · exact hCoeff none
    · exact hZero
    · exact hZero
    · exact hCoeff (some (.inl (_, _)))
  · intro i b k
    induction b using Fin.cases with
    | zero => exact hCoeff (some (.inl (i,k)))
    | succ b =>
      induction k using Fin.cases with
      | zero => exact hCoeff (some (.inl (i,b.succ)))
      | succ k => exact hZero

end QG.Scalar.Geometry.AuxiliaryPrice
