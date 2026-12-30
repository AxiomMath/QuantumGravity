import QG.Scalar.Measurements.Stations.QuantumFields.StationWickColumn
import QG.Scalar.Measurements.Stations.QuantumFields.StationWickStone
import QG.Scalar.Measurements.Stations.QuantumFields.StationWickPolar
import QG.Scalar.Measurements.NullFaces.Operators.FaceWickCubic

/-! Multilinear assembly of a difference of cubic Wick generators on a fixed vector. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.Boson QG.Scalar.Laboratory QG.Spectral

open private affinePart affine_poly from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

set_option autoImplicit false

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxSize 512 in
/-- A uniform translated quadratic graph estimate supplies all three
multilinear parts of the full Wick difference on the same input vector. -/
theorem stationWickParts {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Hilbert} (S : Sectors H) (b : WhiteBasis) (A B : FaceWickCubic)
    (d : E →ₗ[ℝ] realFrameSpace) (v : H.E) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ z w, ‖w‖ ≤ 1 → ∃ y, Graph
      ((((A.form (d z)).sub (B.form (d z))).quadraticPart.translated (d w)).stoneSpectrum S b).operator
      v y ∧ ‖y‖ ≤ K * ‖z‖) :
    ∃ Y : StationWickColumn E H.E, Y.Bound (4 * K) ∧ ∀ z,
      Graph (((A.form (d z)).sub (B.form (d z))).stoneSpectrum S b).operator v (Y.eval z) := by
  let P (z : E) := (A.form (d z)).sub (B.form (d z))
  let Q (z : E) := (P z).quadraticPart
  let L (z w : E) := stationWickLinear ((P z).B (d w))
  let C (u w : realFrameSpace) : WhiteLinear := A.A u w - B.A u w
  let G (U : WickForm) (y : H.E) := Graph (U.stoneSpectrum S b).operator v y
  have hB (z : E) (u w : realFrameSpace) : (P z).B u w = 3 * C (d z) u w := by
    change (A.form (d z)).B u w - (B.form (d z)).B u w = _
    simp only [C, A.form_B, B.form_B, sub_apply]
    ring
  have hL (z : E) (u : realFrameSpace) : (P z).L u = (P z).B (d z) u := by
    change (A.form (d z)).L u - (B.form (d z)).L u = _
    simp only [C, hB, A.form_L, B.form_L, sub_apply]
    ring
  have hR (z : E) : (P z).r = C (d z) (d z) (d z) := by
    change (A.form (d z)).r - (B.form (d z)).r = _
    simp only [C, A.form_r, B.form_r, sub_apply]
  have hPolar (z : E) := stationWickPolar S b d (P z) v
    (mul_nonneg hK (norm_nonneg z)) (h z)
  let q (z : E) := (hPolar z).1.choose
  let l (z w : E) := ((hPolar z).2.1 w).choose
  have hQGraph (z : E) : G (Q z) (q z) ∧ ‖q z‖ ≤ K * ‖z‖ := (hPolar z).1.choose_spec
  have hLGraph (z w : E) : G (L z w) (l z w) ∧ ‖l z w‖ ≤ K * ‖z‖ * ‖w‖ :=
    ((hPolar z).2.1 w).choose_spec
  have hCombine {U V W : WickForm} {u y z : H.E} (a e : ℝ)
      (hU : G U u) (hV : G V y) (hW : G W z)
      (hPoly : ∀ n x, W.poly b n x = a * U.poly b n x + e * V.poly b n x) :
      z = a • u + e • y :=
    graphUnique hW (stationWickStone_pair S b U V W a e hPoly hU hV)
  have hQPoly (z : E) (n : ℕ) (x : Fin n → ℝ) :
      (Q z).poly b n x = 3 * (C (d z) (assemble b x) (assemble b x) -
        ∑ i : Fin n, C (d z) (b i.val) (b i.val)) := by
    simp only [Q, WickForm.poly_eq, WickForm.quadraticPart, zero_apply, add_zero, hB,
      ← Finset.mul_sum]
    ring
  have hLPoly (z w : E) (n : ℕ) (x : Fin n → ℝ) :
      (L z w).poly b n x = 3 * C (d z) (d w) (assemble b x) := by
    dsimp only [L]
    rw [stationWickLinear_poly, hB]
  have hQMap (z w : E) (a e : ℝ) : q (a • z + e • w) = a • q z + e • q w := by
    apply hCombine a e (hQGraph z).1 (hQGraph w).1 (hQGraph _).1
    intro n x
    simp only [hQPoly, C, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hLMap₁ (z u w : E) (a e : ℝ) :
      l (a • z + e • u) w = a • l z w + e • l u w := by
    apply hCombine a e (hLGraph z w).1 (hLGraph u w).1 (hLGraph _ w).1
    intro n x
    simp only [hLPoly, C, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul]
    ring
  have hLMap₂ (z u w : E) (a e : ℝ) :
      l z (a • u + e • w) = a • l z u + e • l z w := by
    apply hCombine a e (hLGraph z u).1 (hLGraph z w).1 (hLGraph z _).1
    intro n x
    simp only [hLPoly, C, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul]
    ring
  let Y₁ : E →ₗ[ℝ] H.E :=
    { toFun := q
      map_add' := fun z w => by simpa only [one_smul] using hQMap z w 1 1
      map_smul' := fun a z => by
        simpa only [zero_smul, add_zero, RingHom.id_apply] using hQMap z z a 0 }
  let Y₂ : E →ₗ[ℝ] E →ₗ[ℝ] H.E := LinearMap.mk₂ ℝ l
    (fun z u w => by simpa only [one_smul] using hLMap₁ z u w 1 1)
    (fun a z w => by simpa only [zero_smul, add_zero] using hLMap₁ z z w a 0)
    (fun z u w => by simpa only [one_smul] using hLMap₂ z u w 1 1)
    (fun a z w => by simpa only [zero_smul, add_zero] using hLMap₂ z w w a 0)
  let scalarMap (z w : E) : E →ₗ[ℝ] H.E :=
    (((C (d z) (d w)).toLinearMap.comp d).smulRight v)
  let Y₃ : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] H.E := LinearMap.mk₂ ℝ scalarMap
    (fun z u w => by
      ext t
      change C (d (z + u)) (d w) (d t) • v = C (d z) (d w) (d t) • v + C (d u) (d w) (d t) • v
      rw [← add_smul]
      congr 1
      simp only [C, map_add, sub_apply, add_apply]
      ring)
    (fun a z w => by
      ext t
      change C (d (a • z)) (d w) (d t) • v = a • (C (d z) (d w) (d t) • v)
      simp only [C, map_smul, sub_apply, smul_apply, smul_eq_mul, ← mul_sub, mul_smul])
    (fun z u w => by
      ext t
      change C (d z) (d (u + w)) (d t) • v = C (d z) (d u) (d t) • v + C (d z) (d w) (d t) • v
      rw [← add_smul]
      congr 1
      simp only [C, map_add, sub_apply, add_apply]
      ring)
    (fun a z w => by
      ext t
      change C (d z) (d (a • w)) (d t) • v = a • (C (d z) (d w) (d t) • v)
      simp only [C, map_smul, sub_apply, smul_apply, smul_eq_mul, ← mul_sub, mul_smul])
  let Y : StationWickColumn E H.E := ⟨Y₁, Y₂, Y₃⟩
  refine ⟨Y, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro z
    exact (hQGraph z).2.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · intro z w
    exact (hLGraph z w).2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) (norm_nonneg _))
  · intro z w t
    change ‖C (d z) (d w) (d t) • v‖ ≤ 4 * K * ‖z‖ * ‖w‖ * ‖t‖
    have hScalar := (hPolar z).2.2 w t
    rw [hB, mul_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at hScalar
    calc
      _ ≤ 3 * ‖C (d z) (d w) (d t) • v‖ :=
        le_mul_of_one_le_left (norm_nonneg _) (by norm_num)
      _ ≤ _ := hScalar.trans_eq (by ring)
  · intro z
    change G (P z) (q z + l z z + C (d z) (d z) (d z) • v)
    rw [← hR]
    let U := (P z).withoutScalar
    let R := affinePart 0 (P z).r
    have hUV (n : ℕ) (x : Fin n → ℝ) :
        U.poly b n x = (1 : ℝ) * (Q z).poly b n x + (1 : ℝ) * (L z z).poly b n x := by
      rw [hLPoly]
      simp only [U, Q, WickForm.poly_eq, WickForm.withoutScalar, WickForm.quadraticPart,
        zero_apply, add_zero, hL, hB, one_mul]
      ring
    have hRPoly (n : ℕ) (x : Fin n → ℝ) : R.poly b n x = (P z).r := by
      simp only [R, affine_poly, zero_apply, zero_add]
    have hFull (n : ℕ) (x : Fin n → ℝ) :
        (P z).poly b n x = (1 : ℝ) * U.poly b n x + (1 : ℝ) * R.poly b n x := by
      rw [hRPoly]
      simp only [U, WickForm.poly_eq, WickForm.withoutScalar, add_zero, one_mul]
      ring
    have hU := stationWickStone_pair S b (Q z) (L z z) U _ _ hUV
      (hQGraph z).1 (hLGraph z z).1
    have hScalar := stationWickStone_scalar S b R (P z).r hRPoly v
    simpa only [one_smul] using stationWickStone_pair S b U R (P z) _ _ hFull hU hScalar

end QG.Scalar.Measurements.Stations
