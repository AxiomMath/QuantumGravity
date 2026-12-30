import QG.Scalar.Measurements.Stations.Pulses.StationPulseMomentScale
import QG.Scalar.Measurements.Stations.Pulses.StationPulseOddMatrix
import QG.Scalar.Measurements.Stations.Readout.StationRowMean

/-! Scaled costs after the two stationary pullbacks, including the odd coefficient. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open QG.Canonical.StationFlags
open scoped Classical Matrix Matrix.Norms.L2Operator

theorem stationPulsePullCost {B : ℝ} (hB : 1 ≤ B) :
    ∃ K ≥ (1:ℝ), ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (W : Matrix (AxisIndex ι) (AxisIndex ι) ℝ)
      (P : Bool → Matrix (AxisIndex ι) (AxisIndex κ) ℝ)
      (M D Q : Matrix (AxisIndex κ) (AxisIndex κ) ℝ) (μ : Bool → ℝ)
      {d σ ω ε : ℝ}, 1 ≤ d → 0 ≤ σ → 0 ≤ ω → 0 ≤ ε → 1 ≤ d*ε^2 →
      σ*ω*d ≤ B → ‖W‖ ≤ B → (∀ i, ‖P i‖ ≤ B) →
      Mᵀ = M → Dᵀ = D → Qᵀ = Q →
      (M.rank:ℝ) ≤ B*d → (D.rank:ℝ) ≤ B*d → (Q.rank:ℝ) ≤ B*d →
      ‖M‖ ≤ B*ω → ‖D‖ ≤ B*ω^2 → ‖Q‖ ≤ B*ω^3 →
      let C := fun i => P i*M*(P i)ᵀ
      let A := fun i => P i*D*(P i)ᵀ
      let T := fun i => P i*Q*(P i)ᵀ
      let Y := stationPulseOddMatrix (C false) (C true) (A false) (A true)
      (∀ i, |(C i*W).trace - μ i| ≤ B*d*ω*ε) →
      (∀ i, (C i)ᵀ = C i ∧ (A i)ᵀ = A i ∧ (T i)ᵀ = T i ∧
        σ * stationMomentCost W (C i) (μ i) ≤ K*ε ∧
        σ^2 * stationMomentCost W (A i) 0 ≤ K*ε^2 ∧
        σ^3 * stationMomentCost W (T i) 0 ≤ K*ε^4) ∧
      Yᵀ = Y ∧ σ^2 * stationMomentCost W Y 0 ≤ K*ε^2 ∧
      σ^2 * |(Y*W).trace| ≤ K*ε^2 ∧
      σ^2 * stationMomentCost W Y (Y*W).trace ≤ K*ε^3 := by
  let B' := 4*B + (B^3 + 2*B^6)
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hFour : 4*B ≤ B' := le_add_of_nonneg_right (by positivity)
  have hOdd : B^3 + 2*B^6 ≤ B' := le_add_of_nonneg_left (by positivity)
  have hBase : B ≤ B' := (show B ≤ 4*B by linarith).trans hFour
  have hCube : B^3 ≤ B' := (le_add_of_nonneg_right (by positivity : 0 ≤ 2*B^6)).trans hOdd
  obtain ⟨K, hK, hScale⟩ := stationPulseScale (hB.trans hBase)
  refine ⟨K, hK, ?_⟩
  intro ι κ instι instκ W P M D Q μ d σ ω ε hd hσ hω hε hDimension hSize hW hP
    hMs hDs hQs hMr hDr hQr hMn hDn hQn C A T Y hMean
  have hd₀ : 0 ≤ d := zero_le_one.trans hd
  have hBd : B*d ≤ B'*d := mul_le_mul_of_nonneg_right hBase hd₀
  have hPull (i : Bool) (N : Matrix (AxisIndex κ) (AxisIndex κ) ℝ)
      (hSym : Nᵀ = N) {a : ℝ} (hNorm : ‖N‖ ≤ B*a) :
      let X := P i*N*(P i)ᵀ
      Xᵀ = X ∧ X.rank ≤ N.rank ∧ ‖X‖ ≤ B^3*a := by
    intro X
    have hRow := stationRowMean W (P i) (P i) N N hW (hP i) (hP i) hNorm hNorm
      (le_refl ‖P i - P i‖) (le_refl ‖N - N‖) (le_refl N.rank) (le_refl N.rank)
    refine ⟨?_, hRow.1, hRow.2.1.trans_eq (by ring)⟩
    simp only [X, Matrix.transpose_mul, Matrix.transpose_transpose, hSym, Matrix.mul_assoc]
  have hC (i : Bool) : (C i)ᵀ = C i ∧ (C i).rank ≤ M.rank ∧ ‖C i‖ ≤ B^3*ω :=
    hPull i M hMs hMn
  have hA (i : Bool) : (A i)ᵀ = A i ∧ (A i).rank ≤ D.rank ∧ ‖A i‖ ≤ B^3*ω^2 :=
    hPull i D hDs hDn
  have hT (i : Bool) : (T i)ᵀ = T i ∧ (T i).rank ≤ Q.rank ∧ ‖T i‖ ≤ B^3*ω^3 :=
    hPull i Q hQs hQn
  have hRank {r s : ℕ} (hrs : r ≤ s) (hs : (s:ℝ) ≤ B*d) : (r:ℝ) ≤ B'*d :=
    ((Nat.cast_le.mpr hrs).trans hs).trans hBd
  have hNorm {a : ℝ} (ha : 0 ≤ a) : B^3*a ≤ B'*a := mul_le_mul_of_nonneg_right hCube ha
  have hGet (N : Matrix (AxisIndex ι) (AxisIndex ι) ℝ) (hNr : (N.rank:ℝ) ≤ B'*d) :=
    hScale W N hd hσ hω hε hDimension (hSize.trans hBase) (hW.trans hBase) hNr
  constructor
  · intro i
    have hCcost := (hGet (C i) (hRank (hC i).2.1 hMr)).1 (μ i)
      ((hC i).2.2.trans (hNorm hω))
      ((hMean i).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBd hω) hε))
    have hAcost := ((hGet (A i) (hRank (hA i).2.1 hDr)).2.1
      ((hA i).2.2.trans (hNorm (sq_nonneg ω)))).1
    have hTcost := (hGet (T i) (hRank (hT i).2.1 hQr)).2.2.1
      ((hT i).2.2.trans (hNorm (pow_nonneg hω _)))
    exact ⟨(hC i).1, (hA i).1, (hT i).1, hCcost, hAcost, hTcost⟩
  · let r := max M.rank D.rank
    have hMax : (r:ℝ) ≤ B*d := by
      simpa only [r, Nat.cast_max] using max_le hMr hDr
    have hCr (i : Bool) : (C i).rank ≤ r := (hC i).2.1.trans (le_max_left _ _)
    have hAr (i : Bool) : (A i).rank ≤ r := (hA i).2.1.trans (le_max_right _ _)
    have hY : Yᵀ = Y ∧ Y.rank ≤ 4*r ∧ ‖Y‖ ≤ B^3*ω^2 + 2*(B^3*ω)^2 :=
      stationPulseOddMatrix_cost (C false) (C true) (A false) (A true)
        (hC false).1 (hC true).1 (hA false).1 (hA true).1
        (hCr false) (hCr true) (hAr false) (hAr true)
        (hC false).2.2 (hC true).2.2 (hA false).2.2 (hA true).2.2
    have hYr : (Y.rank:ℝ) ≤ B'*d := calc
      _ ≤ 4*(r:ℝ) := by exact_mod_cast hY.2.1
      _ ≤ 4*(B*d) := mul_le_mul_of_nonneg_left hMax (by norm_num)
      _ = (4*B)*d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hFour hd₀
    have hYn : ‖Y‖ ≤ B'*ω^2 := calc
      _ ≤ B^3*ω^2 + 2*(B^3*ω)^2 := hY.2.2
      _ = (B^3 + 2*B^6)*ω^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hOdd (sq_nonneg ω)
    exact ⟨hY.1, (hGet Y hYr).2.1 hYn⟩

end QG.Scalar.Measurements.Stations
