import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.MetricSpace.Contracting

/-! Quantitative correction of a real symmetric Gram matrix in Euclidean operator norm. -/

open scoped Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

/-- A symmetric perturbation of the identity of norm at most `1/16` admits an exact
congruence correction whose distance from the identity is at most twice the perturbation norm. -/
theorem stationAngularCorrect {ι : Type} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι ℝ) (hE : Eᵀ = E) (hSmall : ‖E‖ ≤ 1 / 16) :
    ∃ R : Matrix ι ι ℝ, Rᵀ * (1 + E) * R = 1 ∧ ‖R - 1‖ ≤ 2 * ‖E‖ := by
  let A := 1 + E
  let r := 2 * ‖E‖
  let rem (X : Matrix ι ι ℝ) := E + Xᵀ * E + E * X + Xᵀ * A * X
  let F (X : Matrix ι ι ℝ) := (-(1 / 2) : ℝ) • rem X
  let U := Metric.closedBall (0 : Matrix ι ι ℝ) r
  have hOne : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def, map_one]
    exact ContinuousLinearMap.norm_id_le
  have hA : ‖A‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
  have hr : 0 ≤ r := mul_nonneg (by norm_num) (norm_nonneg E)
  have hTranspose (X : Matrix ι ι ℝ) : ‖Xᵀ‖ = ‖X‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose X
  have hTriple (X Y Z : Matrix ι ι ℝ) : ‖X * Y * Z‖ ≤ ‖X‖ * ‖Y‖ * ‖Z‖ :=
    (norm_mul_le (X * Y) Z).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le X Y) (norm_nonneg Z))
  have hScalar : ‖(-(1 / 2) : ℝ)‖ = 1 / 2 := by norm_num [Real.norm_eq_abs]
  have hLip {X Y : Matrix ι ι ℝ} (hX : ‖X‖ ≤ r) (hY : ‖Y‖ ≤ r) :
      ‖F X - F Y‖ ≤ (1 / 2 : ℝ) * ‖X - Y‖ := by
    have hDiff : rem X - rem Y =
        ((X - Y)ᵀ * E + E * (X - Y)) +
          ((X - Y)ᵀ * A * X + Yᵀ * A * (X - Y)) := by
      simp only [rem, Matrix.transpose_sub]
      noncomm_ring
    have hLin := (norm_add_le ((X - Y)ᵀ * E) (E * (X - Y))).trans
      (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    have hQuad := (norm_add_le ((X - Y)ᵀ * A * X) (Yᵀ * A * (X - Y))).trans
      (add_le_add (hTriple _ _ _) (hTriple _ _ _))
    have hRem : ‖rem X - rem Y‖ ≤ (2 * ‖E‖ + 2 * r * 2) * ‖X - Y‖ := by
      rw [hDiff]
      refine ((norm_add_le _ _).trans (add_le_add hLin hQuad)).trans ?_
      simp only [hTranspose]
      calc
        _ ≤ (‖X - Y‖ * ‖E‖ + ‖E‖ * ‖X - Y‖) +
            (‖X - Y‖ * 2 * r + r * 2 * ‖X - Y‖) := by gcongr
        _ = _ := by ring
    change ‖(-(1 / 2) : ℝ) • rem X - (-(1 / 2) : ℝ) • rem Y‖ ≤ _
    rw [← smul_sub, norm_smul, hScalar]
    calc
      _ ≤ (1 / 2 : ℝ) * ((2 * ‖E‖ + 2 * r * 2) * ‖X - Y‖) := by gcongr
      _ = (5 * ‖E‖) * ‖X - Y‖ := by dsimp only [r]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hF0 : ‖F 0‖ ≤ (1 / 2 : ℝ) * r := by
    simp only [F, rem, Matrix.transpose_zero, zero_mul, mul_zero, add_zero, norm_smul, hScalar]
    dsimp only [r]
    linarith [norm_nonneg E]
  have hmem {X : Matrix ι ι ℝ} : X ∈ U ↔ ‖X‖ ≤ r := by
    simp only [U, Metric.mem_closedBall, dist_zero_right]
  have hz : (0 : Matrix ι ι ℝ) ∈ U := hmem.mpr (by simpa only [norm_zero] using hr)
  have hMap : Set.MapsTo F U U := by
    intro X hX
    apply hmem.mpr
    calc
      ‖F X‖ ≤ ‖F 0‖ + ‖F X - F 0‖ := norm_le_insert' _ _
      _ ≤ (1 / 2 : ℝ) * r + (1 / 2 : ℝ) * ‖X‖ :=
        add_le_add hF0 (by simpa only [sub_zero] using hLip (hmem.mp hX) (hmem.mp hz))
      _ ≤ r := by linarith [hmem.mp hX]
  have hContract : ContractingWith (1 / 2 : NNReal) (hMap.restrict F U U) := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun X Y => ?_⟩
    change dist (F X.val) (F Y.val) ≤ ((1 / 2 : NNReal) : ℝ) * dist X.val Y.val
    simpa only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
      hLip (hmem.mp X.property) (hmem.mp Y.property)
  obtain ⟨X, hXu, hFix, _, _⟩ :=
    hContract.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hMap hz (edist_ne_top _ _)
  have hAT : Aᵀ = A := by simp only [A, Matrix.transpose_add, Matrix.transpose_one, hE]
  have hRemT : (rem X)ᵀ = rem X := by
    simp only [rem, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hE, hAT]
    noncomm_ring
  have hXT : Xᵀ = X := by
    calc
      Xᵀ = (F X)ᵀ := congrArg Matrix.transpose hFix.eq.symm
      _ = F X := by simp only [F, Matrix.transpose_smul, hRemT]
      _ = X := hFix.eq
  have hCancel : X + X + rem X = 0 := by
    calc
      X + X + rem X = F X + F X + rem X :=
        congrArg (fun Y => Y + Y + rem X) hFix.eq.symm
      _ = 0 := by
        dsimp only [F]
        rw [← add_smul, show (-(1 / 2) : ℝ) + -(1 / 2) = -1 by norm_num,
          neg_one_smul, neg_add_cancel]
  refine ⟨1 + X, ?_, ?_⟩
  · calc
      (1 + X)ᵀ * A * (1 + X) = 1 + (Xᵀ + X + rem X) := by
        simp only [A, rem, Matrix.transpose_add, Matrix.transpose_one]
        noncomm_ring
      _ = 1 := by rw [hXT, hCancel, add_zero]
  · simpa only [add_sub_cancel_left] using hmem.mp hXu

end QG.Scalar.Measurements.Stations
