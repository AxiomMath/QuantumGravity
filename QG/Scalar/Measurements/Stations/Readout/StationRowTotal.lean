import QG.Scalar.Measurements.Stations.Readout.StationRowPrefix

/-! Uniform estimates for the combined field and recorded port coordinates. -/

noncomputable section

open QG.Canonical.StationFlags
open scoped Classical Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open private stationHilbertSchmidt_nonneg
  from QG.Scalar.Measurements.Stations.Readout.StationRowIdeal
open private stationRowSolve_hs_add
  from QG.Scalar.Measurements.Stations.Readout.StationRowSolve

set_option autoImplicit false

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

/-- The combined map, acting as the identity on unmodified coordinates. -/
def stationRowTotal (X : Matrix (AxisIndex γ) (AxisIndex α) ℝ)
    (Z : Matrix (AxisIndex γ) (AxisIndex β) ℝ)
    (F : Matrix (AxisIndex γ) (AxisIndex α) ℝ)
    (Y : Matrix (AxisIndex γ) (AxisIndex β) ℝ) (r : β → ℕ) (n : ℕ) :=
  1 + (F-X)*symplecticAdjoint X +
    (Y-Z)*Matrix.diagonal (fun i : AxisIndex β => if r i.1 < n then (1:ℝ) else 0)*symplecticAdjoint Z

/-- The field and recorded port estimates persist on the joined ambient space. -/
theorem stationRowTotal_bound {M : ℝ} (hM : 1 ≤ M) :
    ∃ C ≥ (1:ℝ), ∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
      (A G : Matrix (AxisIndex α) (AxisIndex β) ℝ)
      (Z : Matrix (AxisIndex γ) (AxisIndex β) ℝ),
    symplecticAdjoint A * A = 1 → ‖A‖ ≤ M → ‖G‖ ≤ M → ‖Z‖ ≤ M →
    ∀ (r : β → ℕ) (L k : ℕ), (∀ i, r i < L) → L ≤ 2^k →
    ∀ {δ ν : ℝ}, ‖G-A‖ ≤ δ → δ ≤ ν → (k:ℝ)*(2*M*δ) ≤ ν → ν ≤ 1/2 →
    ∀ (P : ℕ → Matrix (AxisIndex γ) (AxisIndex α) ℝ),
    ‖P 0‖ ≤ M → StationRowPath G Z r L P →
    ∀ n ≤ L,
      let X := P 0
      let Y := stationRowPorts G r P
      let Q := X + (Z-X*A) *
        Matrix.diagonal (fun i : AxisIndex β => if r i.1 < n then (1:ℝ) else 0) *
        symplecticAdjoint A
      let V := stationRowTotal X Z (P n) Y r n
      let W := stationRowTotal X Z Q (X*A) r n
      ‖V‖ ≤ C ∧ ‖W‖ ≤ C ∧ ‖V-W‖ ≤ C*ν ∧
        stationHilbertSchmidt (V-W) ≤ C*stationHilbertSchmidt (G-A) := by
  obtain ⟨B, hB, hPrefix⟩ := stationRowPrefix hM
  let K := 2 * B + M * M
  let C := 1 + 2 * (K + M) * M
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hBK : B ≤ K := by
    dsimp only [K]
    linarith [mul_nonneg hM0 hM0]
  have hMK : M * M ≤ K := by dsimp only [K]; linarith
  have hC : 1 ≤ C := by
    dsimp only [C]
    exact le_add_of_nonneg_right (by positivity)
  have hBC : 2 * B * M ≤ C := calc
    _ ≤ 2 * (K + M) * M := by
      apply mul_le_mul_of_nonneg_right _ hM0
      linarith
    _ ≤ C := le_add_of_nonneg_left zero_le_one
  refine ⟨C, hC, ?_⟩
  intro α β γ _ _ _ A G Z hA ha hg hz r L k hr hL δ ν hd hδ hk hν P hp hPath n hn X Y Q V W
  obtain ⟨hy, hyOp, hyHS, hpref⟩ := hPrefix A G Z hA ha hg hz r L k hr hL hd hδ hk hν P hp hPath
  obtain ⟨hf, hfOp, hfHS⟩ := hpref n hn
  let D : Matrix (AxisIndex β) (AxisIndex β) ℝ :=
    Matrix.diagonal (fun i : AxisIndex β => if r i.1 < n then 1 else 0)
  let R := D * symplecticAdjoint Z
  let S := symplecticAdjoint X
  have hν0 : 0 ≤ ν := ((norm_nonneg _).trans hd).trans hδ
  have hD : ‖D‖ ≤ 1 := by
    dsimp only [D]
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    split <;> simp
  have hS : ‖S‖ ≤ M := by simpa only [S, stationPulseSharpNorm] using hp
  have hR : ‖R‖ ≤ M := calc
    ‖R‖ ≤ ‖D‖ * ‖symplecticAdjoint Z‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖symplecticAdjoint Z‖ := mul_le_of_le_one_left (norm_nonneg _) hD
    _ ≤ M := by rwa [stationPulseSharpNorm]
  have hOne : ‖(1 : Matrix (AxisIndex γ) (AxisIndex γ) ℝ)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
    exact ContinuousLinearMap.norm_id_le
  have hFormula (F : Matrix (AxisIndex γ) (AxisIndex α) ℝ)
      (U : Matrix (AxisIndex γ) (AxisIndex β) ℝ) :
      stationRowTotal X Z F U r n = 1 + (F - X) * S + (U - Z) * R := by
    simp only [stationRowTotal, S, R, D, Matrix.mul_assoc]
  have hBound (F : Matrix (AxisIndex γ) (AxisIndex α) ℝ)
      (U : Matrix (AxisIndex γ) (AxisIndex β) ℝ) (hF : ‖F‖ ≤ K) (hU : ‖U‖ ≤ K) :
      ‖stationRowTotal X Z F U r n‖ ≤ C := by
    rw [hFormula]
    have hF' : ‖F-X‖ ≤ K+M := (norm_sub_le _ _).trans (add_le_add hF hp)
    have hU' : ‖U-Z‖ ≤ K+M := (norm_sub_le _ _).trans (add_le_add hU hz)
    have hKM : 0 ≤ K+M := add_nonneg (hB0.trans hBK) hM0
    calc
      _ ≤ ‖(1 : Matrix (AxisIndex γ) (AxisIndex γ) ℝ)‖ + ‖(F-X)*S‖ + ‖(U-Z)*R‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 1 + (K+M)*M + (K+M)*M := by
        apply add_le_add (add_le_add hOne _) _
        · exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hF' hS (norm_nonneg _) hKM)
        · exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hU' hR (norm_nonneg _) hKM)
      _ = C := by dsimp only [C]; ring
  have hY₀ : ‖X*A‖ ≤ K :=
    (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hp ha (norm_nonneg A) hM0).trans hMK)
  have hQ : ‖Q‖ ≤ K := calc
    ‖Q‖ = ‖P n - (P n-Q)‖ := by rw [sub_sub_cancel]
    _ ≤ B + B*ν := (norm_sub_le _ _).trans (add_le_add hf hfOp)
    _ ≤ K := by
      have hν₁ : B*ν ≤ B := mul_le_of_le_one_right hB0 (hν.trans (by norm_num))
      dsimp only [K]
      linarith [mul_nonneg hM0 hM0]
  have hDiff : V-W = (P n-Q)*S + (Y-X*A)*R := by
    dsimp only [V, W]
    rw [hFormula, hFormula]
    simp only [Matrix.sub_mul]
    abel
  refine ⟨hBound _ _ (hf.trans hBK) (hy.trans hBK), hBound _ _ hQ hY₀, ?_, ?_⟩
  · rw [hDiff]
    calc
      _ ≤ ‖(P n-Q)*S‖ + ‖(Y-X*A)*R‖ := norm_add_le _ _
      _ ≤ (B*ν)*M + (B*ν)*M := by
        apply add_le_add
        · exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hfOp hS (norm_nonneg _) (mul_nonneg hB0 hν0))
        · exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hyOp hR (norm_nonneg _) (mul_nonneg hB0 hν0))
      _ = (2*B*M)*ν := by ring
      _ ≤ C*ν := mul_le_mul_of_nonneg_right hBC hν0
  · rw [hDiff]
    let t := stationHilbertSchmidt (G-A)
    have ht : 0 ≤ t := stationHilbertSchmidt_nonneg _
    calc
      _ ≤ stationHilbertSchmidt ((P n-Q)*S) + stationHilbertSchmidt ((Y-X*A)*R) :=
        stationRowSolve_hs_add _ _
      _ ≤ (B*t)*M + (B*t)*M := by
        apply add_le_add
        · exact (stationRowIdeal (P n-Q) S).2.trans
            (mul_le_mul hfHS hS (norm_nonneg _) (mul_nonneg hB0 ht))
        · exact (stationRowIdeal (Y-X*A) R).2.trans
            (mul_le_mul hyHS hR (norm_nonneg _) (mul_nonneg hB0 ht))
      _ = (2*B*M)*t := by ring
      _ ≤ C*t := mul_le_mul_of_nonneg_right hBC ht

end QG.Scalar.Measurements.Stations
