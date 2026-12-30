import QG.Scalar.Measurements.NullFaces.Operators.FaceWickCubic
import QG.Scalar.Fields.Returns.Closing.RareReturnWickStone
import QG.Spectral.SparseDisplacement
import QG.Cutoffs.Differentiate

/-! The Weyl along an affine line of native Wick cubics has a fixed Stone insertion. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Scalar.Laboratory QG.Recognition QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

set_option maxSynthPendingDepth 4 in
private def stationWickLine_trilinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : RealTrilinear E) (s : ℝ) : RealTrilinear E :=
  B + s • (A - B : RealTrilinear E)

private theorem stationWickLine_trilinear_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : RealTrilinear E) (s : ℝ) (u v w : E) :
    stationWickLine_trilinear A B s u v w = B u v w + s * (A u v w - B u v w) := rfl

private theorem stationWickLine_hs (A B : FaceWickCubic) (s : ℝ) (b : WhiteBasis)
    (u : realFrameSpace) :
    let p (ij : ℕ × ℕ) := (B.A u (b ij.1) (b ij.2) +
      s * (A.A u (b ij.1) (b ij.2) - B.A u (b ij.1) (b ij.2))) ^ 2
    Summable p ∧ (∑' ij, p ij) ≤ 2 * (s ^ 2 * A.cost + (1 - s) ^ 2 * B.cost) * ‖u‖ ^ 2 := by
  let a (ij : ℕ × ℕ) := A.A u (b ij.1) (b ij.2)
  let g (ij : ℕ × ℕ) := B.A u (b ij.1) (b ij.2)
  let p (ij : ℕ × ℕ) := (g ij + s * (a ij - g ij)) ^ 2
  change Summable p ∧ (∑' ij, p ij) ≤ _
  have hDom (ij : ℕ × ℕ) : p ij ≤ 2 * (s ^ 2 * a ij ^ 2 + (1 - s) ^ 2 * g ij ^ 2) := by
    change (g ij + s * (a ij - g ij)) ^ 2 ≤ 2 * (s ^ 2 * a ij ^ 2 + (1 - s) ^ 2 * g ij ^ 2)
    nlinarith only [sq_nonneg (s * a ij - (1 - s) * g ij)]
  have ha : Summable (fun ij => s ^ 2 * a ij ^ 2) := (A.hs b u).1.mul_left _
  have hg : Summable (fun ij => (1 - s) ^ 2 * g ij ^ 2) := (B.hs b u).1.mul_left _
  have hSum := (ha.add hg).mul_left 2
  have hp := Summable.of_nonneg_of_le (fun ij => sq_nonneg (g ij + s * (a ij - g ij))) hDom hSum
  refine ⟨hp, (hp.tsum_le_tsum hDom hSum).trans ?_⟩
  rw [tsum_mul_left, ha.tsum_add hg, tsum_mul_left, tsum_mul_left]
  calc
    _ ≤ 2 * (s ^ 2 * (A.cost * ‖u‖ ^ 2) + (1 - s) ^ 2 * (B.cost * ‖u‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (A.hs b u).2 (sq_nonneg s))
        (mul_le_mul_of_nonneg_left (B.hs b u).2 (sq_nonneg (1 - s)))) (by norm_num)
    _ = _ := by ring

/-- Interpolate the symmetric white trilinear forms with a contraction-square bound. -/
def stationWickLine (A B : FaceWickCubic) (s : ℝ) : FaceWickCubic where
  A := stationWickLine_trilinear A.A B.A s
  swap₁ u v w := by
    simp only [stationWickLine_trilinear_eval]
    exact congrArg₂ (fun a b : ℝ => b + s * (a - b)) (A.swap₁ u v w) (B.swap₁ u v w)
  swap₂ u v w := by
    simp only [stationWickLine_trilinear_eval]
    exact congrArg₂ (fun a b : ℝ => b + s * (a - b)) (A.swap₂ u v w) (B.swap₂ u v w)
  cost := 2 * (s ^ 2 * A.cost + (1 - s) ^ 2 * B.cost)
  hs b u := by
    simp only [stationWickLine_trilinear_eval]
    exact stationWickLine_hs A B s b u

theorem stationWickLine_eval (A B : FaceWickCubic) (s : ℝ) (u v w : realFrameSpace) :
    (stationWickLine A B s).A u v w = B.A u v w + s * (A.A u v w - B.A u v w) :=
  stationWickLine_trilinear_eval A.A B.A s u v w

private theorem stationWickLine_poly (A B : FaceWickCubic) (s : ℝ) (d : realFrameSpace)
    (b : WhiteBasis) {n : ℕ} (x : Fin n → ℝ) :
    ((stationWickLine A B s).form d).poly b n x =
      (B.form d).poly b n x + s * ((A.form d).sub (B.form d)).poly b n x := by
  rw [WickForm.poly_sub]
  simp only [WickForm.poly_eq, FaceWickCubic.form_B, FaceWickCubic.form_L,
    FaceWickCubic.form_r, stationWickLine_eval, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_left_comm (3 : ℝ) s, ← Finset.mul_sum]
  ring

private theorem stationWickLine_action {H : Hilbert} (A B : FaceWickCubic) (S : Sectors H)
    (b : WhiteBasis) (s t : ℝ) (d : realFrameSpace) (v : H.E) :
    ((stationWickLine A B s).form d).action S b t v =
      (B.form d).action S b t (((A.form d).sub (B.form d)).action S b (t * s) v) := by
  let R := (stationWickLine A B s).form d
  let Q := B.form d
  let P := (A.form d).sub Q
  refine tendsto_nhds_unique (R.tendsto S b t v)
    ((unitary_tendsto_apply (Q.tendsto S b t) (P.tendsto S b (t * s) v)).congr ?_)
  intro n
  simp only [WickForm.step, S.cylinder_apply]
  rw [boundedMul _ (bb_comp (waveBB t) (Q.measurable b n))
    (bb_comp (waveBB (t * s)) (P.measurable b n))]
  congr 2
  funext x
  simp only [Pi.mul_apply, Function.comp_apply, wave, ← Complex.exp_add]
  rw [show R.poly b n x = Q.poly b n x + s * P.poly b n x from stationWickLine_poly A B s d b x]
  congr 1
  push_cast
  ring

theorem stationWickLine_weyl_zero {H : Hilbert} (A B : FaceWickCubic) (hbar : ℝ)
    (S : Sectors H) (white : WhiteBasis) (f : Amp) :
    (stationWickLine A B 0).weyl hbar S white f = B.weyl hbar S white f := by
  apply LinearIsometryEquiv.ext
  intro v
  simp only [FaceWickCubic.weyl, FaceWickCubic.twist, LinearIsometryEquiv.trans_apply,
    stationWickLine_action, mul_zero, WickForm.action_zero]

theorem stationWickLine_weyl_one {H : Hilbert} (A B : FaceWickCubic) (hbar : ℝ)
    (S : Sectors H) (white : WhiteBasis) (f : Amp) :
    (stationWickLine A B 1).weyl hbar S white f = A.weyl hbar S white f := by
  apply LinearIsometryEquiv.ext
  intro v
  simp only [FaceWickCubic.weyl, FaceWickCubic.twist, LinearIsometryEquiv.trans_apply,
    stationWickLine_action, mul_one]
  apply congrArg (fun w => S.displacement f w)
  apply WickForm.action_add
  intro n x
  rw [WickForm.poly_sub]
  ring

/-- On the maximal graph of the difference form, the interpolated Weyl is
strongly differentiable with the difference generator on its input. -/
theorem stationWickLine_hasDerivAt {H : Hilbert} (A B : FaceWickCubic) (hbar : ℝ)
    (S : Sectors H) (white : WhiteBasis) (f : Amp) (s : ℝ) {v y : H.E}
    (hy : Graph (((A.form (shift f)).sub (B.form (shift f))).stoneSpectrum S white).operator v y) :
    HasDerivAt (fun r : ℝ => (stationWickLine A B r).weyl hbar S white f v)
      ((-1 / hbar : ℝ) • (Complex.I • (stationWickLine A B s).weyl hbar S white f y)) s := by
  let t := -1 / hbar
  let P := (A.form (shift f)).sub (B.form (shift f))
  let F := unitaryOp (((B.form (shift f)).action S white t).trans (S.displacement f))
  have hFactor (r : ℝ) (z : H.E) : (stationWickLine A B r).weyl hbar S white f z =
      F (P.action S white (t * r) z) :=
    congrArg (fun w => S.displacement f w) (stationWickLine_action A B S white r t (shift f) z)
  have hDate : HasDerivAt (fun r : ℝ => t * r) t s := by
    simpa only [id, mul_one] using (hasDerivAt_id s).const_mul t
  have hWick := (stoneAlong (P.stone_action S white) hy (t * s)).2.scomp s hDate
  simpa only [Function.comp_apply, F.map_smul_of_tower, map_smul, ← hFactor] using
    Cutoffs.fixedDerivative F hWick

end QG.Scalar.Measurements.Stations
