import QG.Scalar.Measurements.Area.Modular.AreaWickJointRemovalModes

/-! The weighted coefficient sum for an arbitrary complex displacement label. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Boson
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open private pair_move_weight from QG.Scalar.Fields.Probes.Moments.ResponseEnergyModeParseval

/-- The squared sum of coherent coefficients uses only the square-root
multiplier on the label. The bound holds for complex labels. -/
theorem areaWick_joint_label_rows (b : WhiteBasis) {g : Amp}
    (hg : Amplitude (weightAmp (fun k => Real.sqrt (areaWickJointLeg k)) g)) :
    ∃ G ≤ 2 * normAmp (weightAmp (fun k => Real.sqrt (areaWickJointLeg k)) g)^2,
      HasSum (fun i => ‖pairAmp (areaWickJointMode b i) g‖^2) G := by
  let a := weightAmp (fun k => Real.sqrt (areaWickJointLeg k)) g
  let R := shift (Complex.I • a)
  let I := shift a
  let G := (‖R‖^2 + ‖I‖^2) / 4
  have hI (i : ℕ) : ⟪b i, I⟫_ℝ = 2 * (pairAmp (areaWickJointMode b i) g).im := by
    rw [shift_inner _ hg, areaWickJointMode, pair_move_weight]
  have hR (i : ℕ) : ⟪b i, R⟫_ℝ = 2 * (pairAmp (areaWickJointMode b i) g).re := by
    rw [shift_inner _ (amplitude_smul Complex.I hg), pair_smul_right, Complex.mul_im]
    simp [areaWickJointMode, pair_move_weight]
  have hSum (d : realFrameSpace) : HasSum (fun i => ⟪b i, d⟫_ℝ ^ 2) (‖d‖^2) := by
    rw [← real_inner_self_eq_norm_sq]
    exact (b.hasSum_inner_mul_inner d d).congr_fun fun i => by
      rw [real_inner_comm d (b i), pow_two]
  have hNorm : normAmp (Complex.I • a) = normAmp a := by
    unfold normAmp
    rw [pair_smul_left, pair_smul_right, Complex.conj_I, ← mul_assoc, neg_mul,
      Complex.I_mul_I, neg_neg, one_mul]
  have hRN : ‖R‖ ≤ 2 * normAmp a := (shift_bound (amplitude_smul Complex.I hg)).trans_eq
    (congrArg (2 * ·) hNorm)
  have hIN : ‖I‖ ≤ 2 * normAmp a := shift_bound hg
  refine ⟨G, ?_, ?_⟩
  · dsimp only [G]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hRN 2,
      pow_le_pow_left₀ (norm_nonneg _) hIN 2]
  · apply (((hSum R).add (hSum I)).div_const 4).congr_fun
    intro i
    rw [hR i, hI i, Complex.sq_norm, Complex.normSq_apply]
    ring

end QG.Scalar.Laboratory
