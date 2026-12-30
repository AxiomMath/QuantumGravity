import QG.Canonical.StationSources
import QG.Scalar.Measurements.Stations.Pulses.StationPortAlgebra
import Mathlib.Topology.MetricSpace.Contracting

/-! Quantitative correction of a real skew Gram matrix in Frobenius norm. -/

noncomputable section
open Set
open scoped Classical Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations
open QG.Canonical.StationFlags QG.Canonical.StationSources

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev SkewMat (ι : Type) := Matrix (AxisIndex ι) (AxisIndex ι) ℝ

theorem stationCanonicalSkew_eq (ι : Type) : canonicalSkew ι = symplecticMatrix ι := by
  ext ⟨i,s⟩ ⟨j,t⟩
  cases s <;> cases t <;> simp [canonicalSkew, symplecticMatrix]

variable {ι : Type} [Fintype ι]

private def skewCorrectionRemainder (J E X : SkewMat ι) : SkewMat ι :=
  E + Xᵀ * E + E * X + Xᵀ * (J + E) * X

private theorem skewCorrectionRemainder_transpose {J E X : SkewMat ι}
    (hJ : Jᵀ = -J) (hE : Eᵀ = -E) :
    (skewCorrectionRemainder J E X)ᵀ = -skewCorrectionRemainder J E X := by
  simp only [skewCorrectionRemainder, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, hJ, hE]
  noncomm_ring

private theorem frobenius_triple_le (X A Y : SkewMat ι) :
    ‖X * A * Y‖ ≤ ‖X‖ * ‖A‖ * ‖Y‖ :=
  (Matrix.frobenius_norm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))

private theorem skewCorrectionRemainder_lipschitz {J E X Y : SkewMat ι} {r P : ℝ}
    (hX : ‖X‖ ≤ r) (hY : ‖Y‖ ≤ r) (hA : ‖J + E‖ ≤ P) :
    ‖skewCorrectionRemainder J E X - skewCorrectionRemainder J E Y‖ ≤
      (2 * ‖E‖ + 2 * r * P) * ‖X - Y‖ := by
  have he : skewCorrectionRemainder J E X - skewCorrectionRemainder J E Y =
      (X - Y)ᵀ * E + E * (X - Y) +
        ((X - Y)ᵀ * (J + E) * X + Yᵀ * (J + E) * (X - Y)) := by
    simp only [skewCorrectionRemainder, Matrix.transpose_sub]
    noncomm_ring
  rw [he]
  have hLin := (norm_add_le ((X-Y)ᵀ * E) (E * (X-Y))).trans
    (add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _))
  have hQuad := (norm_add_le ((X-Y)ᵀ * (J+E) * X) (Yᵀ * (J+E) * (X-Y))).trans
    (add_le_add (frobenius_triple_le _ _ _) (frobenius_triple_le _ _ _))
  exact ((norm_add_le _ _).trans (add_le_add hLin hQuad)).trans (by
    simp only [Matrix.frobenius_norm_transpose]
    calc
      _ ≤ (‖X-Y‖ * ‖E‖ + ‖E‖ * ‖X-Y‖) + (‖X-Y‖ * P * r + r * P * ‖X-Y‖) := by
        have hr := (norm_nonneg X).trans hX
        have hP := (norm_nonneg (J + E)).trans hA
        gcongr
      _ = _ := by ring)

private theorem correction_fixedPoint_congruence {J E X : SkewMat ι}
    (hJ : Jᵀ = -J) (hJ2 : J * J = -1) (hE : Eᵀ = -E)
    (hX : X = (1/2 : ℝ) • (J * skewCorrectionRemainder J E X)) :
    (1 + X)ᵀ * (J + E) * (1 + X) = J := by
  let R := skewCorrectionRemainder J E X
  have hJX : J * X = (-(1/2) : ℝ) • R := by
    calc
      J * X = J * ((1/2 : ℝ) • (J * R)) := congrArg (J * ·) hX
      _ = _ := by rw [Matrix.mul_smul, ← mul_assoc, hJ2, neg_mul, one_mul, smul_neg, neg_smul]
  have hXJ : Xᵀ * J = (-(1/2) : ℝ) • R := by
    have he := congrArg Matrix.transpose hJX
    change (J * X)ᵀ = ((-(1/2) : ℝ) • skewCorrectionRemainder J E X)ᵀ at he
    simpa only [Matrix.transpose_mul, Matrix.transpose_smul, hJ,
      skewCorrectionRemainder_transpose hJ hE, Matrix.mul_neg, smul_neg, neg_inj] using he
  calc
    _ = J + (Xᵀ * J + J * X + R) := by
      simp only [Matrix.transpose_add, Matrix.transpose_one, R, skewCorrectionRemainder]
      noncomm_ring
    _ = J := by
      rw [hXJ, hJX, ← add_smul, show (-(1/2) : ℝ) + (-(1/2)) = -1 by norm_num,
        neg_one_smul, neg_add_cancel, add_zero]

/-- A quantitative local Darboux correction in the literal Frobenius norm. -/
theorem stationCanonicalSkew_correct (E : SkewMat ι) (hE : Eᵀ = -E)
    (hSmall : 8 * (1 + ‖canonicalSkew ι‖)^3 * ‖E‖ ≤ 1) :
    ∃ B : SkewMat ι, ‖B - 1‖ ≤ (1 + ‖canonicalSkew ι‖) * ‖E‖ ∧
      Bᵀ * (canonicalSkew ι + E) * B = canonicalSkew ι := by
  let J := canonicalSkew ι
  let P := 1 + ‖J‖
  let r := P * ‖E‖
  let F : SkewMat ι → SkewMat ι := fun X => (1/2 : ℝ) • (J * skewCorrectionRemainder J E X)
  let U : Set (SkewMat ι) := Metric.closedBall 0 r
  have hJ : Jᵀ = -J := by simpa only [J, stationCanonicalSkew_eq] using station_symplectic_transpose ι
  have hJ2 : J * J = -1 := by simpa only [J, stationCanonicalSkew_eq] using station_symplectic_sq ι
  have hP : 1 ≤ P := by dsimp [P]; linarith [norm_nonneg J]
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have hr : 0 ≤ r := mul_nonneg hP0 (norm_nonneg E)
  have hP3 : 1 ≤ P^3 := by simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hP 3
  have hE1 : ‖E‖ ≤ 1 := by
    refine le_trans ?_ hSmall
    calc
      ‖E‖ = 1 * ‖E‖ := (one_mul _).symm
      _ ≤ (8 * P^3) * ‖E‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hA : ‖J + E‖ ≤ P := (norm_add_le _ _).trans (by dsimp [P]; linarith)
  have hJbound : ‖J‖ ≤ P := by dsimp [P]; linarith
  have hCoeff : (1/2 : ℝ) * ‖J‖ * (2 * ‖E‖ + 2 * r * P) ≤ 1/2 := by
    have hp : P ≤ P^3 := by
      have hp2 : 1 ≤ P^2 := by simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hP 2
      calc
        P = P * 1 := (mul_one _).symm
        _ ≤ P * P^2 := mul_le_mul_of_nonneg_left hp2 hP0
        _ = _ := by ring
    calc
      _ ≤ (1/2 : ℝ) * P * (2 * ‖E‖ + 2 * r * P) := by gcongr
      _ = (P + P^3) * ‖E‖ := by dsimp [r]; ring
      _ ≤ (2 * P^3) * ‖E‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ 1/2 := by change 8 * P^3 * ‖E‖ ≤ 1 at hSmall; linarith
  have hLip {X Y : SkewMat ι} (hX : ‖X‖ ≤ r) (hY : ‖Y‖ ≤ r) :
      ‖F X - F Y‖ ≤ (1/2 : ℝ) * ‖X - Y‖ := by
    dsimp only [F]
    rw [← smul_sub, ← Matrix.mul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    calc
      _ ≤ (1/2 : ℝ) * (‖J‖ * ‖skewCorrectionRemainder J E X - skewCorrectionRemainder J E Y‖) :=
        mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) (by norm_num)
      _ ≤ (1/2 : ℝ) * (‖J‖ * ((2 * ‖E‖ + 2 * r * P) * ‖X-Y‖)) := by
        gcongr
        exact skewCorrectionRemainder_lipschitz hX hY hA
      _ = ((1/2 : ℝ) * ‖J‖ * (2 * ‖E‖ + 2 * r * P)) * ‖X-Y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCoeff (norm_nonneg _)
  have hF0 : ‖F 0‖ ≤ (1/2 : ℝ) * r := by
    simp only [F, skewCorrectionRemainder, Matrix.transpose_zero, zero_mul, mul_zero,
      add_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact mul_le_mul_of_nonneg_left ((Matrix.frobenius_norm_mul _ _).trans
      (mul_le_mul_of_nonneg_right hJbound (norm_nonneg _))) (by norm_num)
  have hz : (0 : SkewMat ι) ∈ U := by simpa [U] using hr
  have hmem {X : SkewMat ι} : X ∈ U ↔ ‖X‖ ≤ r := by
    simp only [U, Metric.mem_closedBall, dist_zero_right]
  have hMap : MapsTo F U U := by
    intro X hX
    apply hmem.mpr
    have h := hLip (hmem.mp hX) (hmem.mp hz)
    rw [sub_zero] at h
    calc
      ‖F X‖ ≤ ‖F 0‖ + ‖F X - F 0‖ := norm_le_insert' _ _
      _ ≤ (1/2 : ℝ) * r + (1/2 : ℝ) * ‖X‖ := add_le_add hF0 h
      _ ≤ r := by linarith [hmem.mp hX]
  have hContract : ContractingWith (1/2 : NNReal) (hMap.restrict F U U) := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun X Y => ?_⟩
    change dist (F X.val) (F Y.val) ≤ ((1/2 : NNReal) : ℝ) * dist X.val Y.val
    simpa only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
      hLip (hmem.mp X.property) (hmem.mp Y.property)
  have hComplete : IsComplete U := Metric.isClosed_closedBall.isComplete
  obtain ⟨X, hXu, hFix, _, _⟩ := hContract.exists_fixedPoint' hComplete hMap hz (edist_ne_top _ _)
  refine ⟨1 + X, ?_, correction_fixedPoint_congruence hJ hJ2 hE hFix.eq.symm⟩
  simpa only [add_sub_cancel_left] using hmem.mp hXu

end QG.Scalar.Measurements.Stations
