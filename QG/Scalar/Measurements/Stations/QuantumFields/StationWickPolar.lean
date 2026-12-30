import QG.Scalar.Measurements.Stations.QuantumFields.StationWickStone
import QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

/-! Recover the linear and scalar Wick coefficients from bounded translates of a quadratic. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.Boson QG.Spectral

open private affinePart affine_poly from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

set_option autoImplicit false

/-- The Wick form with only a linear coefficient. -/
def stationWickLinear (L : WhiteLinear) : WickForm := affinePart L 0

theorem stationWickLinear_poly (L : WhiteLinear) (b : WhiteBasis) (n : ℕ) (x : Fin n → ℝ) :
    (stationWickLinear L).poly b n x = L (assemble b x) := by
  rw [stationWickLinear, affine_poly, add_zero]

private theorem stationWickPolar_normalize {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : E) : ∃ u : E, ‖u‖ ≤ 1 ∧ z = ‖z‖ • u := by
  refine ⟨‖z‖⁻¹ • z, ?_⟩
  by_cases hz : ‖z‖ = 0
  · simp [norm_eq_zero.mp hz]
  · constructor
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hz]
    · rw [smul_smul, mul_inv_cancel₀ hz, one_smul]

set_option maxHeartbeats 700000 in
/-- A bound for the quadratic translated by all unit inputs supplies the
quadratic graph, the homogeneous linear graph and the bilinear scalar bound
on the same vector. -/
theorem stationWickPolar {H : Hilbert} (S : Sectors H) (b : WhiteBasis)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (d : E →ₗ[ℝ] realFrameSpace)
    (P : WickForm) (v : H.E) {K : ℝ} (hK : 0 ≤ K) :
    let G := fun (Q : WickForm) (y : H.E) => Graph (Q.stoneSpectrum S b).operator v y
    (∀ z : E, ‖z‖ ≤ 1 → ∃ y, G (P.quadraticPart.translated (d z)) y ∧ ‖y‖ ≤ K) →
    (∃ y, G P.quadraticPart y ∧ ‖y‖ ≤ K) ∧
    (∀ z : E, ∃ y, G (stationWickLinear (P.B (d z))) y ∧ ‖y‖ ≤ K * ‖z‖) ∧
    (∀ z w : E, ‖P.B (d z) (d w) • v‖ ≤ 4 * K * ‖z‖ * ‖w‖) := by
  intro G hTranslate
  let Q := P.quadraticPart
  let T (z : E) := Q.translated (d z)
  let q (z : E) := P.B (d z) (d z)
  have hZero : T 0 = Q := by
    cases P
    simp only [T, Q, WickForm.translated, WickForm.quadraticPart, map_zero, smul_zero,
      add_zero, zero_apply]
  obtain ⟨y₀, hy₀, hNorm₀⟩ := hTranslate 0 (by simp)
  change G (T 0) y₀ at hy₀
  rw [hZero] at hy₀
  have hPoly (z : E) (n : ℕ) (x : Fin n → ℝ) :
      (T z).poly b n x = Q.poly b n x + 2 * P.B (d z) (assemble b x) + q z := by
    simp only [T, Q, q, WickForm.poly_eq, WickForm.translated, WickForm.quadraticPart,
      zero_apply, zero_add, add_zero,
      smul_apply, smul_eq_mul]
    ring
  have hLinearUnit (z : E) (hz : ‖z‖ ≤ 1) :
      ∃ y, G (stationWickLinear (P.B (d z))) y ∧ ‖y‖ ≤ K := by
    obtain ⟨yp, hyp, hnp⟩ := hTranslate z hz
    obtain ⟨ym, hym, hnm⟩ := hTranslate (-z) (by simpa only [norm_neg] using hz)
    have hDiff (n : ℕ) (x : Fin n → ℝ) :
        (stationWickLinear (P.B (d z))).poly b n x =
          (1 / 4 : ℝ) * (T z).poly b n x + (-1 / 4 : ℝ) * (T (-z)).poly b n x := by
      simp only [stationWickLinear_poly, hPoly, q, map_neg, neg_apply, neg_neg]
      ring
    refine ⟨_, stationWickStone_pair S b (T z) (T (-z)) _ _ _ hDiff hyp hym, ?_⟩
    apply (norm_add_le _ _).trans
    norm_num [norm_smul, Real.norm_eq_abs]
    linarith
  have hDiagonal (z : E) (hz : ‖z‖ ≤ 1) : ‖q z • v‖ ≤ 2 * K := by
    obtain ⟨yp, hyp, hnp⟩ := hTranslate z hz
    obtain ⟨ym, hym, hnm⟩ := hTranslate (-z) (by simpa only [norm_neg] using hz)
    let Qr : WickForm := { Q with r := q z }
    have hQr (n : ℕ) (x : Fin n → ℝ) : Qr.poly b n x = Q.poly b n x + q z := by
      simp only [Qr, Q, WickForm.poly_eq, WickForm.quadraticPart,
        zero_apply, add_zero]
      ring
    have hSum (n : ℕ) (x : Fin n → ℝ) :
        Qr.poly b n x = (1 / 2 : ℝ) * (T z).poly b n x + (1 / 2 : ℝ) * (T (-z)).poly b n x := by
      simp only [hQr, hPoly, q, map_neg, neg_apply, neg_neg]
      ring
    let y := (1 / 2 : ℝ) • yp + (1 / 2 : ℝ) • ym
    have hy : G Qr y := stationWickStone_pair S b (T z) (T (-z)) Qr _ _ hSum hyp hym
    have hNorm : ‖y‖ ≤ K := by
      apply (norm_add_le _ _).trans
      norm_num [norm_smul, Real.norm_eq_abs]
      linarith
    let C := affinePart 0 (q z)
    have hConst (n : ℕ) (x : Fin n → ℝ) : C.poly b n x = q z := by
      simp only [C, affine_poly, zero_apply, zero_add]
    have hDiff (n : ℕ) (x : Fin n → ℝ) :
        C.poly b n x = (1 : ℝ) * Qr.poly b n x + (-1 : ℝ) * Q.poly b n x := by
      rw [hConst, hQr]
      ring
    have hScalar := stationWickStone_scalar S b C (q z) hConst v
    have hPair := stationWickStone_pair S b Qr Q C _ _ hDiff hy hy₀
    rw [← graphUnique hPair hScalar, one_smul, neg_one_smul, ← sub_eq_add_neg]
    exact (norm_sub_le _ _).trans (by linarith)
  have hBilUnit (z w : E) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
      ‖P.B (d z) (d w) • v‖ ≤ 4 * K := by
    let p := (1 / 2 : ℝ) • (z + w)
    let m := (1 / 2 : ℝ) • (z - w)
    have hp : ‖p‖ ≤ 1 := by
      dsimp only [p]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith only [norm_add_le z w, hz, hw]
    have hm : ‖m‖ ≤ 1 := by
      dsimp only [m]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith only [norm_sub_le z w, hz, hw]
    have hDiff : q p - q m = P.B (d z) (d w) := by
      simp only [p, m, q, map_smul, map_add, map_sub, smul_apply,
        add_apply, sub_apply, smul_eq_mul,
        P.symm (d w) (d z)]
      ring
    rw [← hDiff, sub_smul]
    exact (norm_sub_le _ _).trans (by linarith [hDiagonal p hp, hDiagonal m hm])
  refine ⟨⟨y₀, hy₀, hNorm₀⟩, ?_, ?_⟩
  · intro z
    obtain ⟨u, hu, hzu⟩ := stationWickPolar_normalize z
    have hScale : d z = ‖z‖ • d u := by rw [← map_smul, ← hzu]
    obtain ⟨y, hy, hyNorm⟩ := hLinearUnit u hu
    have hMul (n : ℕ) (x : Fin n → ℝ) :
        (stationWickLinear (P.B (d z))).poly b n x =
          ‖z‖ * (stationWickLinear (P.B (d u))).poly b n x + (0 : ℝ) * Q.poly b n x := by
      simp only [stationWickLinear_poly, hScale, map_smul, smul_apply,
        smul_eq_mul, zero_mul, add_zero]
    refine ⟨‖z‖ • y, ?_, ?_⟩
    · simpa only [zero_smul, add_zero] using
        stationWickStone_pair S b (stationWickLinear (P.B (d u))) Q _ _ _ hMul hy hy₀
    · rw [norm_smul, Real.norm_of_nonneg (norm_nonneg z), mul_comm K]
      exact mul_le_mul_of_nonneg_left hyNorm (norm_nonneg _)
  · intro z w
    obtain ⟨u, hu, hzu⟩ := stationWickPolar_normalize z
    obtain ⟨t, ht, hwt⟩ := stationWickPolar_normalize w
    have hScaleZ : d z = ‖z‖ • d u := by rw [← map_smul, ← hzu]
    have hScaleW : d w = ‖w‖ • d t := by rw [← map_smul, ← hwt]
    have hB : P.B (d z) (d w) = (‖z‖ * ‖w‖) * P.B (d u) (d t) := by
      simp only [hScaleZ, hScaleW, map_smul, smul_apply, smul_eq_mul, mul_assoc]
      exact mul_left_comm _ _ _
    rw [hB, mul_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact (mul_le_mul_of_nonneg_left (hBilUnit u t hu ht)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)

end QG.Scalar.Measurements.Stations
