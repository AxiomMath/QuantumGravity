import QG.Scalar.Measurements.Area.Modular.AreaWickColumnRegular
import QG.Scalar.Measurements.Area.Modular.AreaWickColumnLimit
import QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist

/-! Closing the literal joint graph estimate under the manuscript's cubic budget. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Scalar.Fields
open scoped Topology

namespace QG.Scalar.Laboratory

open private areaWick_xWeight_zero areaWick_regular_approximation areaWick_comoving_column_tendsto
  areaWick_halfGraph_of_uniform_limit from QG.Scalar.Measurements.Area.Modular.AreaWickColumnLimit
open private response_annular_label_weight from QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency

/-- The literal nonlinear-minus-ordinary vacuum column in the original
joint half graph. The sole weighted label premise is ordinary order two. -/
theorem areaWick_comoving_column_momentum_rate {H : Hilbert} {c : Constants}
    (A : Shear c) (S : Sectors H) (B : WhiteBasis) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f →
      X 2 f → normAmp (xWeight 2 f) ≤ M →
      (S.jointEnergy 1 1).graphBound (1/2) (areaComovingWeylDefect A S B L f)
        (C * (Real.sqrt ((1 + Real.log L)^5) / L)) := by
  obtain ⟨C, hC, hRate⟩ := areaWick_comoving_column_regular_rate A S B (M+1) (by positivity)
  refine ⟨C, hC, ?_⟩
  intro L hL f hf hX hfN
  obtain ⟨g, hg, hLim⟩ := areaWick_regular_approximation hf hX
  have hCol := areaWick_comoving_column_tendsto A S B (zero_lt_one.trans_le hL) hf
    (fun i => (hg i).1.1) hLim
  apply areaWick_halfGraph_of_uniform_limit (S.jointEnergy 1 1)
    (S.joint_nonnegative zero_lt_one zero_le_one) hCol
  intro i
  exact hRate hL (hg i).1.1 (hg i).2.1 ((hg i).2.2.trans (add_le_add_left hfN 1))
    (response_annular_label_weight (hg i).1)

/-- The manuscript's cubic momentum budget implies the literal
`(1 + N + dΓ(|k|))^(1/2)` Weyl vacuum-column estimate. The rate is uniform
in every label in the specified ball and every length at least one. -/
theorem areaWick_comoving_column_cubic_rate {H : Hilbert} {c : Constants}
    (A : Shear c) (S : Sectors H) (B : WhiteBasis) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp},
      Amplitude (weightAmp (fun k => (1 + ‖k‖)^3) f) →
      normAmp (weightAmp (fun k => (1 + ‖k‖)^3) f) ≤ M →
      (S.jointEnergy 1 1).graphBound (1/2) (areaComovingWeylDefect A S B L f)
        (C * (Real.sqrt ((1 + Real.log L)^5) / L)) := by
  obtain ⟨C, hC, hRate⟩ := areaWick_comoving_column_momentum_rate A S B M hM
  refine ⟨C, hC, ?_⟩
  intro L hL f hCubic hNorm
  let kWeight (k : Space3) := (1 + ‖k‖)^3
  have hWpos (k : Space3) : 0 < kWeight k := by unfold kWeight; positivity
  have hPoint (k : Space3) (i : Component) :
      ‖xWeight 2 f k i‖ ≤ ‖weightAmp kWeight f k i‖ := by
    change ‖(bracket k^2 : ℝ) • f k i‖ ≤ ‖(kWeight k : ℂ) • f k i‖
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real,
      Real.norm_of_nonneg (hWpos k).le, bracket, Real.sq_sqrt (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    dsimp only [kWeight]
    nlinarith only [norm_nonneg k, sq_nonneg ‖k‖, pow_nonneg (norm_nonneg k) 3]
  let ratio (k : Space3) := bracket k ^ 2 / kWeight k
  have hRatio : Measurable ratio := by unfold ratio bracket kWeight; fun_prop
  have hEq (k : Space3) : xWeight 2 f k = (ratio k : ℂ) • weightAmp kWeight f k := by
    change ((bracket k ^ 2 : ℝ) : ℂ) • f k = (ratio k : ℂ) • ((kWeight k : ℂ) • f k)
    rw [smul_smul, ← Complex.ofReal_mul]
    congr 2
    exact (div_mul_cancel₀ _ (hWpos k).ne').symm
  have hX : X 2 f := by
    refine ⟨fun i => (hCubic.1 i).mono ?_ (ae_of_all _ fun k => hPoint k i), ?_⟩
    · simp only [hEq, Pi.smul_apply]
      exact hRatio.aestronglyMeasurable.smul (hCubic.1 i).aestronglyMeasurable
    · filter_upwards [hCubic.2] with k hk
      rw [hEq]
      exact screen_smul _ hk
  have hf : Amplitude f := by
    have hZero := (QG.Scalar.Geometry.lower_X (by decide : (0 : ℕ) ≤ 2) hX).1
    simpa only [X, areaWick_xWeight_zero] using hZero
  exact hRate hL hf hX ((normAmp_le_of_component_le hX hCubic hPoint).trans hNorm)

end QG.Scalar.Laboratory
