import QG.Scalar.Geometry.Spacetime.ScalarDivergence
import QG.Canonical.ProperChange

/-! ADM components of the scalar current on a general regular marked slice. -/

noncomputable section

open Matrix QG.ScalarModel
open QG.Geometry (densInv divergence)
open QG.Scalar.Geometry.ADM (scalarCurrent)

namespace QG.Scalar.Integration

private theorem spatial_shift_mulVec (g : Tensor) (hh : (spatialBlock g).PosDef) :
    spatialBlock g *ᵥ shiftOf g = fun i => g 0 i.succ := by
  change spatialBlock g *ᵥ ((spatialBlock g)⁻¹ *ᵥ fun i => g 0 i.succ) = _
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr hh.det_pos.ne'), one_mulVec]

private theorem spatial_solve (g : Tensor) (hg : g.IsSymm) (hh : (spatialBlock g).PosDef)
    {w : Form4} (d : Axis → ℝ) (hw : ∀ i : Axis, (g *ᵥ w) i.succ = d i) :
    (fun i : Axis => w i.succ) = (spatialBlock g)⁻¹ *ᵥ d - w 0 • shiftOf g := by
  let h := spatialBlock g
  let v := fun i : Axis => w i.succ
  have he : h *ᵥ (v + w 0 • shiftOf g) = d := by
    rw [mulVec_add, mulVec_smul, spatial_shift_mulVec g hh]
    funext i
    have hi := hw i
    rw [mulVec, dotProduct, Fin.sum_univ_succ, hg.apply 0 i.succ] at hi
    exact (add_comm _ _).trans (by
      change w 0 * g 0 i.succ + (h *ᵥ v) i = d i
      rw [mul_comm (w 0)]
      exact hi)
  have he' := congrArg (fun u => h⁻¹ *ᵥ u) he
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hh.det_pos.ne'), one_mulVec] at he'
  exact eq_sub_of_add_eq he'

private theorem inverse_time_row (g : Tensor) (hg : g.IsSymm)
    (hh : (spatialBlock g).PosDef) (hdet : g.det < 0) (i : Axis) :
    g⁻¹ 0 i.succ = -(g⁻¹ 0 0 * shiftOf g i) := by
  let w := g⁻¹ *ᵥ Pi.single (0 : Index) 1
  have hw : g *ᵥ w = Pi.single 0 1 := by
    rw [show w = g⁻¹ *ᵥ Pi.single (0 : Index) 1 by rfl, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet.ne), one_mulVec]
  have he := congrFun (spatial_solve g hg hh (w := w) (0 : Axis → ℝ)
    (fun j => by rw [hw]; simp [Fin.succ_ne_zero])) i
  rw [← hg.inv.apply 0 i.succ]
  simpa only [w, mulVec_single_one, col_apply, mulVec_zero, Pi.sub_apply,
    Pi.zero_apply, Pi.smul_apply, smul_eq_mul, zero_sub] using he

private theorem inv_time_det (g : Tensor) :
    g⁻¹ 0 0 = (spatialBlock g).det / g.det := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp [Fin.succAbove_zero, spatialBlock, div_eq_mul_inv, mul_comm]

/-- The scalar current has time component minus the canonical scalar
momentum and spatial component equal to the ADM scalar flux. -/
theorem scalarCurrent_split_at (Z : Development) (p : Four)
    (hg : (Z.1 p).IsSymm) (hh : (spatialBlock (Z.1 p)).PosDef) (hdet : (Z.1 p).det < 0) :
    scalarCurrent Z.1 Z.2 0 p = -scalarPi Z p ∧ ∀ i : Axis,
    scalarCurrent Z.1 Z.2 i.succ p =
      lapseOf (Z.1 p) * (∑ j, densInv (fun r => spatialBlock (Z.1 (p.1, r))) p.2 i j *
        d4 Z.2 j.succ p) + shiftOf (Z.1 p) i * scalarPi Z p := by
  let g := Z.1 p
  let h := spatialBlock g
  let m := massElement g
  let s := Real.sqrt h.det
  let N := lapseOf g
  let d : Form4 := fun i => d4 Z.2 i p
  let w := g⁻¹ *ᵥ d
  have hm : 0 < m := Real.sqrt_pos_of_pos (neg_pos.mpr hdet)
  have hs : 0 < s := Real.sqrt_pos_of_pos hh.det_pos
  have hN : N = m / s := by
    dsimp only [N, m, s, h]
    rw [lapseOf, inv_time_det, inv_div, ← neg_div, Real.sqrt_div (neg_nonneg.mpr hdet.le),
      massElement]
  have hNm : N * s = m := by rw [hN, div_mul_cancel₀ _ hs.ne']
  have hSqM : m ^ 2 = -g.det := Real.sq_sqrt (neg_nonneg.mpr hdet.le)
  have hSqS : s ^ 2 = h.det := Real.sq_sqrt hh.det_pos.le
  have hWt : w 0 = g⁻¹ 0 0 * (d 0 - ∑ i, shiftOf g i * d i.succ) := by
    rw [show w = g⁻¹ *ᵥ d from rfl, mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [inverse_time_row g hg hh hdet, neg_mul, Finset.sum_neg_distrib, mul_assoc,
      ← Finset.mul_sum, sub_eq_add_neg]
    ring
  have hπ : m * w 0 = -scalarPi Z p := by
    change m * w 0 = -(s / N * (d 0 - ∑ i, shiftOf g i * d i.succ))
    have hGdet : g.det = -(m ^ 2) := by linear_combination hSqM
    rw [hWt, inv_time_det, ← hSqS, hGdet, hN]
    field_simp
  have hw : g *ᵥ w = d := by
    rw [show w = g⁻¹ *ᵥ d by rfl, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet.ne), one_mulVec]
  refine ⟨hπ, fun i => ?_⟩
  have hWi := congrFun (spatial_solve g hg hh (fun i => d i.succ)
    (fun i => congrFun hw i.succ)) i
  change m * w i.succ = N * (∑ j, s * h⁻¹ i j * d j.succ) + shiftOf g i * scalarPi Z p
  rw [hWi, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, ← mul_assoc m (w 0), hπ]
  simp only [mulVec, dotProduct, mul_assoc, ← Finset.mul_sum]
  rw [← mul_assoc N s, hNm]
  ring

/-- For a conserved vector density, the negative variation of its time
component under the marked velocity is a spatial divergence. -/
theorem negative_timeCurrent_variation_eq_divergence {J : Index → Function4} {X : Space3 → Four}
    {t : ℝ} {r : Space3} (hJ : ∀ i, DifferentiableAt ℝ (J i) (t, r))
    (hX : DifferentiableAt ℝ X r) (hDiv : ∑ i, d4 (J i) i (t, r) = 0) :
    -(fderiv ℝ (J 0) (t, r) (X r) +
        J 0 (t, r) * (∑ i, partialD (fun y => (X y).2 i) i r) -
        ∑ i, J i.succ (t, r) * partialD (fun y => (X y).1) i r) =
      divergence (fun i y => (X y).1 * J i.succ (t, y) - (X y).2 i * J 0 (t, y)) r := by
  have hT : DifferentiableAt ℝ (fun y : Space3 => (t, y)) r :=
    ((hasFDerivAt_const t r).prodMk (hasFDerivAt_id r)).differentiableAt
  have hJ' (i : Index) : DifferentiableAt ℝ (fun y : Space3 => J i (t, y)) r :=
    (hJ i).comp r hT
  have hX₀ : DifferentiableAt ℝ (fun y => (X y).1) r := hX.fst
  have hXᵢ (i : Axis) : DifferentiableAt ℝ (fun y => (X y).2 i) r := by
    let L : Space3 →L[ℝ] ℝ := EuclideanSpace.proj i
    exact L.differentiableAt.comp r hX.snd
  have hD₀ : d4 (J 0) 0 (t, r) = -(∑ i : Axis, d4 (J i.succ) i.succ (t, r)) := by
    rw [Fin.sum_univ_succ] at hDiv
    exact eq_neg_of_add_eq_zero_left hDiv
  have hP (i : Axis) :
      partialD (fun y => (X y).1 * J i.succ (t, y) - (X y).2 i * J 0 (t, y)) i r =
        ((X r).1 * d4 (J i.succ) i.succ (t, r) +
          J i.succ (t, r) * partialD (fun y => (X y).1) i r) -
        ((X r).2 i * d4 (J 0) i.succ (t, r) +
          J 0 (t, r) * partialD (fun y => (X y).2 i) i r) := by
    let f : Function3 := fun y => (X y).1 * J i.succ (t, y)
    let g : Function3 := fun y => (X y).2 i * J 0 (t, y)
    have hf : DifferentiableAt ℝ f r := hX₀.mul (hJ' _)
    have hg : DifferentiableAt ℝ g r := (hXᵢ i).mul (hJ' _)
    have hSub : partialD (fun y => f y - g y) i r = partialD f i r - partialD g i r :=
      congrArg (fun L : Space3 →L[ℝ] ℝ => L (axis i)) (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
    rw [hSub]
    dsimp only [f, g]
    rw [QG.Geometry.partialD_mul hX₀ (hJ' _) i, QG.Geometry.partialD_mul (hXᵢ i) (hJ' _) i,
      ← QG.Scalar.Geometry.ADM.d4_space (hJ i.succ) i,
      ← QG.Scalar.Geometry.ADM.d4_space (hJ 0) i]
  have hF' (i : Index) : fderiv ℝ (J 0) (t, r) (unit4 i) = d4 (J 0) i (t, r) := rfl
  rw [QG.Scalar.Geometry.Gauge.linear_expansion, Fin.sum_univ_succ, divergence]
  simp only [at4, Fin.cases_zero, Fin.cases_succ, smul_eq_mul, hF', hD₀, hP,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end QG.Scalar.Integration
