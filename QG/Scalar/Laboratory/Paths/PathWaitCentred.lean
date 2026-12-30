import QG.Scalar.Laboratory.Paths.PathResidual
import QG.Spectral.Core
import QG.Recognition.TimeAverage

/-! The cut half-energy bound for the signed wait on a centered operator graph. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Recognition QG.Spectral
open private phase_graph_bound phase_wait from QG.Scalar.Laboratory.Paths.PathResidual

/-- On a loaded column, inverse graph transport is needed only for the
difference between the physical wait and the centered scalar phase. The
constant is uniform in the vectors, real scales and signed waits shown. -/
theorem pathWait_centred_half {c : Constants} (x : Realized c) {A T K : ℝ}
    (hA : 0 ≤ A) (hT : 0 ≤ T) (hK : 0 ≤ K)
    (inv : ∀ v y : x.H.E, Graph (x.D.energy.power 1) v y →
      x.F.energy.graphBound (1/2) (x.J.symm v) (K * ‖y‖)) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ (a t : ℝ), |a| ≤ A * L → |t| * L ≤ T →
      ∀ {v u y : x.H.E}, Graph x.D.energy.operator v u →
      Graph (x.F.energy.power (1/2)) (x.J.symm v) y →
      x.F.energy.graphBound (1/2) (x.J.symm (x.wait t v)) (‖y‖ + C * ‖u - a • v‖) := by
  let B := (A + 1) / c.hbar * T + 2
  have hRate : 0 ≤ (A + 1) / c.hbar := div_nonneg (by positivity) c.quantum.le
  have hB : 0 ≤ B := add_nonneg (mul_nonneg hRate hT) (by norm_num)
  refine ⟨K * B, mul_nonneg hK hB, ?_⟩
  intro L hL a t ha ht v u y hu hy
  let U := x.wait t
  let β := forward c.hbar t a
  let d := u - a • v
  let δ := U v - β • v
  have hβ : ‖β‖ = 1 := forwardNorm _ _ _
  have hδ : ‖δ‖ ≤ (|t| / c.hbar) * ‖d‖ := by
    dsimp only [δ, U, β, d]
    rw [phase_wait, Realized.wait, x.D.wait, forwardWave]
    simpa only [abs_div, abs_neg, abs_of_pos c.quantum] using
      phase_graph_bound x.D.energy hu (-t / c.hbar) a
  have hWait : Graph x.D.energy.operator (U v) (U u) := by
    simp only [U, Realized.wait, x.D.wait]
    exact boundedPreserves freqMeas (forwardBB _ _) hu
  have hPhase : Graph x.D.energy.operator (β • v) (β • u) :=
    graphMem.mpr (x.D.energy.operator.graph.smul_mem β (graphMem.mp hu))
  have hShift : Graph (x.D.energy.power 1) δ ((U u - β • u) + δ) :=
    (powerOne _ _ _).mpr (graphSub hWait hPhase)
  have hSplit : U u - β • u = a • δ + (U d - β • d) := by
    dsimp only [δ, d]
    rw [map_sub, LinearMapClass.map_smul_of_tower, smul_sub, smul_sub, smul_comm a β]
    abel
  have hDiff : ‖U d - β • d‖ ≤ 2 * ‖d‖ := by
    simpa only [U.norm_map, norm_smul, hβ, one_mul, two_mul] using norm_sub_le (U d) (β • d)
  have hScale : |a| + 1 ≤ (A + 1) * L := by
    rw [add_mul, one_mul]
    exact add_le_add ha hL
  have hPrice : ‖(U u - β • u) + δ‖ ≤ B * ‖d‖ := by
    rw [hSplit]
    calc
      _ ≤ ‖a • δ‖ + ‖U d - β • d‖ + ‖δ‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (|a| + 1) * ‖δ‖ + 2 * ‖d‖ := by
        rw [norm_smul, Real.norm_eq_abs, add_mul, one_mul]
        exact (add_le_add (add_le_add le_rfl hDiff) le_rfl).trans_eq (add_right_comm _ _ _)
      _ ≤ ((A + 1) * L) * ((|t| / c.hbar) * ‖d‖) + 2 * ‖d‖ :=
        add_le_add (mul_le_mul hScale hδ (norm_nonneg _) (by positivity)) le_rfl
      _ = ((A + 1) / c.hbar * (|t| * L) + 2) * ‖d‖ := by ring
      _ ≤ B * ‖d‖ :=
        mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left ht hRate) le_rfl)
          (norm_nonneg _)
  obtain ⟨z, hz, hzPrice⟩ := inv δ _ hShift
  have hyPhase : Graph (x.F.energy.power (1/2)) (β • x.J.symm v) (β • y) :=
    graphMem.mpr ((x.F.energy.power (1/2)).graph.smul_mem β (graphMem.mp hy))
  refine ⟨β • y + z, ?_, ?_⟩
  · have hAdd : Graph (x.F.energy.power (1/2)) (β • x.J.symm v + x.J.symm δ) (β • y + z) :=
      graphMem.mpr ((x.F.energy.power (1/2)).graph.add_mem (graphMem.mp hyPhase) (graphMem.mp hz))
    have he : β • x.J.symm v + x.J.symm δ = x.J.symm (U v) := by
      dsimp only [δ]
      rw [map_sub, map_smul]
      abel
    rwa [he] at hAdd
  · calc
      _ ≤ ‖β • y‖ + ‖z‖ := norm_add_le _ _
      _ ≤ ‖y‖ + (K * B) * ‖d‖ := by
        rw [norm_smul, hβ, one_mul, mul_assoc]
        exact add_le_add le_rfl (hzPrice.trans (mul_le_mul_of_nonneg_left hPrice hK))

end QG.Scalar.Laboratory
