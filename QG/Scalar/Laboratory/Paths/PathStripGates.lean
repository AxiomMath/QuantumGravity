import QG.Scalar.Laboratory.Paths.PathExport
import QG.Recognition.Operators
import QG.ScalarModel.LabelChecks

/-! Sharp strip matrix units and the frozen fractional encoding turns. -/

noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Paths Boson Recognition Witness
open private scaled scaled_mul leg leg_eq leg_pair_zero wave_shift leg_shift
  from QG.Scalar.Laboratory.Paths.PathExport
open private scaledW_adjoint from QG.Scalar.Laboratory.Paths.PathOrthogonality
open private adjoint_unitary_mul spectral_add from QG.Scalar.Laboratory.Paths.PathChannels

variable {c : Constants} {x : Realized c} {l : Layout} {r L : ℝ}
  {w : Field x} {R : Reset l r c}

private theorem pathMeter_bounded_shift (hL : 0 < L) (side : Bool) (z : Label)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
    (pathMeter w R L side).bounded f * unitaryOp (w.W (scaled c L z)) =
      unitaryOp (w.W (scaled c L z)) *
        (pathMeter w R L side).bounded (f ∘ fun y => y + PathOrthogonality.translation R z (side, 1)) := by
  let M := pathMeter w R L side
  let U := w.W (scaled c L z)
  let d := PathOrthogonality.translation R z (side, 1)
  let shift (y : ℝ) := y + d
  have hm : Measurable shift := by dsimp only [shift]; fun_prop
  have hl (v : x.H.E) : M.law (U v) = (M.law v).map shift := by
    let := M.finite v
    let := M.finite (U v)
    apply waveDetermines
    intro t
    rw [← boundedDiag M (waveBB t), integral_map hm.aemeasurable (waveBB t).1.aestronglyMeasurable]
    have hv := DFunLike.congr_fun (wave_shift (w := w) (R := R) hL side t z) v
    change M.bounded (wave t) (U v) = wave t d • U (M.bounded (wave t) v) at hv
    rw [hv, inner_smul_right, U.inner_map_map, boundedDiag M (waveBB t), ← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    simp only [shift, wave, mul_add, Complex.ofReal_add, Complex.exp_add]
    rw [mul_comm]
  apply ContinuousLinearMap.ext
  intro v
  have h := transferBounded (B := (marginal M hm).spectral) (L := M) (U := U) hl hf v
  rw [marginalBounded _ hm hf] at h
  exact h

private def pathCollar (L : ℝ) : Set ℝ := {z | |z / L| < 1 / 4}

private theorem pathCollar_measurable (L : ℝ) : MeasurableSet (pathCollar L) :=
  measurableSet_lt (measurable_id.div_const L).abs measurable_const

private theorem pathCollar_disjoint (hL : 0 < L) :
    pathCollar L ∩ (fun y : ℝ => y + L) ⁻¹' pathCollar L = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y h
  obtain ⟨hy, hz⟩ := h
  change |y / L| < 1 / 4 at hy
  change |(y + L) / L| < 1 / 4 at hz
  rw [add_div, div_self hL.ne'] at hz
  linarith [(abs_lt.mp hy).1, (abs_lt.mp hz).2]

private theorem moveTo_one_eq (hL : 0 < L) (side : Bool) :
    moveTo w l r L side 1 = unitaryOp (w.W (scaled c L
      (L • legLoad l r (side, 1) + -(L • legLoad l r (side, 0))))) := by
  let z₀ := L • legLoad l r (side, 0)
  let z₁ := L • legLoad l r (side, 1)
  have h := scaledW_adjoint (w := w) hL z₀
  change (unitaryOp (w.W (scaled c L z₀))).adjoint = unitaryOp (w.W (scaled c L (-z₀))) at h
  have hh : sigma z₁ (-z₀) = 0 := by
    rw [sigmaSkew, ← neg_one_smul ℝ z₀, QG.Recognition.sigmaScale]
    exact neg_eq_zero.mpr (by rw [leg_pair_zero, mul_zero])
  rw [moveTo, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  change leg (l := l) (r := r) w L (side, 1) * (leg (l := l) (r := r) w L (side, 0)).adjoint = _
  rw [leg_eq, leg_eq, h, scaled_mul hL, hh]
  simp [QG.phase, z₀]

private theorem pathCollar_moveTo (hL : 0 < L) (side : Bool) :
    let P := (pathMeter w R L side).P (pathCollar L)
    P * moveTo w l r L side 1 * P = 0 := by
  intro P
  let M := pathMeter w R L side
  let z := L • legLoad l r (side, 1) + -(L • legLoad l r (side, 0))
  have hz : PathOrthogonality.translation R z (side, 1) = L := by
    dsimp only [z, PathOrthogonality.translation]
    rw [QG.ScalarModel.sigmaAdd, ← neg_one_smul ℝ (L • legLoad l r (side, 0)),
      QG.Recognition.sigmaScale (-1), QG.Recognition.sigmaScale L, QG.Recognition.sigmaScale L,
      PathOrthogonality.reset_leg_pair, PathOrthogonality.reset_leg_pair]
    simp [c.quantum.ne']
  have h := pathMeter_bounded_shift (w := w) (R := R) hL side z (indBB (pathCollar_measurable L))
  rw [hz, boundedInd M (pathCollar_measurable L)] at h
  let q (y : ℝ) := y + L
  have hq : Measurable q := by dsimp only [q]; fun_prop
  have he : ind (pathCollar L) ∘ q = ind (q ⁻¹' pathCollar L) := rfl
  change P * unitaryOp (w.W (scaled c L z)) =
    unitaryOp (w.W (scaled c L z)) * M.bounded (ind (pathCollar L) ∘ q) at h
  rw [he, boundedInd M (hq (pathCollar_measurable L))] at h
  rw [moveTo_one_eq hL, h, mul_assoc, ← M.inter _ _ (hq (pathCollar_measurable L)) (pathCollar_measurable L)]
  have hd : q ⁻¹' pathCollar L ∩ pathCollar L = ∅ := by
    rw [Set.inter_comm]
    exact pathCollar_disjoint hL
  rw [hd]
  rw [← boundedInd M MeasurableSet.empty]
  simp only [ind, Set.indicator_empty]
  have hzero : M.bounded (fun _ => 0) = 0 := by
    apply operatorDiag
    intro v
    rw [boundedDiag M (bbConst 0), integral_zero, zero_apply, inner_zero_right]
  rw [hzero, mul_zero]

private theorem pathCollar_compressed_move (hL : 0 < L) (side : Bool) (i j : Fin 2) :
    let P := (pathMeter w R L side).P (pathCollar L)
    let U := moveTo w l r L side
    P * (U i).adjoint * U j * P = if i = j then P else 0 := by
  intro P U
  have hP : P.adjoint = P := ((pathMeter w R L side).symm _ (pathCollar_measurable L)).adjoint_eq
  have hp : P * P = P := by
    change (pathMeter w R L side).P _ * (pathMeter w R L side).P _ = _
    rw [← (pathMeter w R L side).inter _ _ (pathCollar_measurable L) (pathCollar_measurable L),
      Set.inter_self]
  have hU₀ : U 0 = 1 := by simp [U, moveTo]
  have hU₁ : (U 1).adjoint * U 1 = 1 := by
    change (moveTo w l r L side 1).adjoint * moveTo w l r L side 1 = 1
    rw [moveTo_one_eq hL]
    exact adjoint_unitary_mul _
  have h01 : P * U 1 * P = 0 := pathCollar_moveTo hL side
  have h10 : P * (U 1).adjoint * P = 0 := by
    simpa only [ContinuousLinearMap.star_eq_adjoint, star_mul, mul_assoc, hP, star_zero]
      using congrArg star h01
  have hOne : (1 : Op x.H).adjoint = 1 := ContinuousLinearMap.adjoint_id
  fin_cases i <;> fin_cases j
  · simp [hU₀, hOne, hp]
  · simp [hU₀, hOne, h01]
  · simp [hU₀, h10]
  · simp [mul_assoc, hU₁, hp]

private theorem pathStripUnits (hL : 0 < L) (side : Bool) (i j k p : Fin 2) :
    let E := stripUnit w R L side
    (E i j).adjoint = E j i ∧ E i j * E k p = if j = k then E i p else 0 := by
  intro E
  let P := (pathMeter w R L side).P (pathCollar L)
  let U := moveTo w l r L side
  have hP : P.adjoint = P := ((pathMeter w R L side).symm _ (pathCollar_measurable L)).adjoint_eq
  constructor
  · change (U i * P * (U j).adjoint).adjoint = U j * P * (U i).adjoint
    simp only [← ContinuousLinearMap.star_eq_adjoint, star_mul, star_star, mul_assoc]
    rw [ContinuousLinearMap.star_eq_adjoint, hP]
  · change U i * P * (U j).adjoint * (U k * P * (U p).adjoint) =
      if j = k then U i * P * (U p).adjoint else 0
    calc
      _ = U i * (P * (U j).adjoint * U k * P) * (U p).adjoint := by noncomm_ring
      _ = _ := by rw [pathCollar_compressed_move hL side j k]; split <;> first | rfl | simp only [mul_zero, zero_mul]

private def pathTurnSymbol (R : Reset l r c) (L t y : ℝ) : ℂ :=
  (cis (-2 * t * R.α (y / L)) - 1) / 2

private theorem pathTurnSymbol_borel (R : Reset l r c) (L t : ℝ) :
    IsBoundedBorel (pathTurnSymbol R L t) := by
  have hα : Continuous R.α := (R.collar.1 0).continuous
  refine ⟨by unfold pathTurnSymbol cis; fun_prop, 1, fun y => ?_⟩
  have he : ‖cis (-2 * t * R.α (y / L))‖ = 1 := by
    simpa only [wave, cis, one_mul] using waveNorm 1 (-2 * t * R.α (y / L))
  rw [pathTurnSymbol, norm_div, div_le_iff₀ (by norm_num : 0 < ‖(2 : ℂ)‖)]
  exact (norm_sub_le _ _).trans (by rw [he, norm_one]; norm_num)

private theorem pathTurnSymbol_off (R : Reset l r c) (L t y : ℝ) (hy : y ∉ pathCollar L) :
    pathTurnSymbol R L t y = 0 := by
  rw [pathTurnSymbol, (R.collar.2 _).2.2 (le_of_not_gt hy)]
  simp [cis]

private theorem pathCollar_support (M : Spectrum x.H) {f : ℝ → ℂ} (hf : IsBoundedBorel f)
    (h : ∀ y ∉ pathCollar L, f y = 0) :
    let P := M.P (pathCollar L)
    P * M.bounded f = M.bounded f ∧ M.bounded f * P = M.bounded f := by
  intro P
  have hB := indBB (pathCollar_measurable L)
  have he : f * ind (pathCollar L) = f := by
    funext y
    by_cases hy : y ∈ pathCollar L
    · simp [ind, hy]
    · simp [ind, hy, h y hy]
  have he' : ind (pathCollar L) * f = f := (mul_comm _ _).trans he
  constructor <;> apply ContinuousLinearMap.ext <;> intro v
  · change M.P (pathCollar L) (M.bounded f v) = _
    rw [← boundedInd M (pathCollar_measurable L), boundedMul M hB hf, he']
  · change M.bounded f (M.P (pathCollar L) v) = _
    rw [← boundedInd M (pathCollar_measurable L), boundedMul M hf hB, he]

private def pathTurnBlock {H : Hilbert} (U : Fin 2 → Op H) (A : Op H) (i j : Fin 2) : Op H :=
  U i * A * (U j).adjoint

private theorem pathTurnBlock_mul (hL : 0 < L) (side : Bool) (A B : Op x.H)
    (hA : A * (pathMeter w R L side).P (pathCollar L) = A)
    (hB : (pathMeter w R L side).P (pathCollar L) * B = B) (i j k p : Fin 2) :
    let U := moveTo w l r L side
    pathTurnBlock U A i j * pathTurnBlock U B k p =
      if j = k then pathTurnBlock U (A * B) i p else 0 := by
  intro U
  let P := (pathMeter w R L side).P (pathCollar L)
  calc
    _ = (U i * (A * P) * (U j).adjoint) * (U k * (P * B) * (U p).adjoint) := by
      rw [hA, hB]
      rfl
    _ = U i * (A * (P * (U j).adjoint * U k * P) * B) * (U p).adjoint := by noncomm_ring
    _ = _ := by
      rw [pathCollar_compressed_move hL side j k]
      split
      · rw [hA]
        rfl
      · simp only [mul_zero, zero_mul]

private theorem pathTurn_entry (t : ℝ) (side : Bool) (a i : Fin 2) :
    let U := moveTo w l r L side
    let A := (pathMeter w R L side).bounded (pathTurnSymbol R L t)
    let F := pathTurnBlock U A
    turn w R L t side a i =
      if a = i then 1 + (if a = 0 then F 1 1 else F 0 0) else -F i a := by
  have he : pathTurnSymbol R L t = fun y => (cis (-(2 * t * R.α (y / L))) - 1) / 2 := by
    funext y
    simp [pathTurnSymbol]
  fin_cases a <;> fin_cases i <;> simp [turn, Fin.sum_univ_two, pathTurnBlock, he]

private theorem pathTurn_operator_identity (M : Spectrum x.H) (R : Reset l r c) (L t : ℝ) :
    let f := pathTurnSymbol R L t
    let A := M.bounded f
    let B := M.bounded (star f)
    A + B + B * A + B * A = 0 := by
  intro f A B
  have hf : IsBoundedBorel f := pathTurnSymbol_borel R L t
  have hg : IsBoundedBorel (star f) := bbStar hf
  have hq := bbMul hg hf
  have he : f + star f + star f * f + star f * f = 0 := by
    funext y
    let z := cis (-2 * t * R.α (y / L))
    have hz : ‖z‖ = 1 := by
      simpa only [z, wave, cis, one_mul] using waveNorm 1 (-2 * t * R.α (y / L))
    have hUnit : star z * z = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hz]
      norm_num
    change (z - 1) / 2 + star ((z - 1) / 2) + star ((z - 1) / 2) * ((z - 1) / 2) +
      star ((z - 1) / 2) * ((z - 1) / 2) = 0
    simp only [star_div₀, star_sub, star_one, star_ofNat]
    linear_combination (1 / 2 : ℂ) * hUnit
  have hBA : B * A = M.bounded (star f * f) := ContinuousLinearMap.ext (boundedMul M hg hf)
  rw [hBA, spectral_add M hf hg, spectral_add M (bbAdd hf hg) hq,
    spectral_add M (bbAdd (bbAdd hf hg) hq) hq, he]
  change M.bounded (fun _ => 0) = 0
  apply operatorDiag
  intro v
  rw [boundedDiag M (bbConst 0), integral_zero, zero_apply, inner_zero_right]

private theorem pathTurn_unitary (hL : 0 < L) (t : ℝ) (side : Bool) (i j : Fin 2) :
    let T := turn w R L t side
    (∑ a, (T a i).adjoint * T a j) = (if i = j then 1 else 0) ∧
      (∑ a, T i a * (T j a).adjoint) = if i = j then 1 else 0 := by
  intro T
  let M := pathMeter w R L side
  let U := moveTo w l r L side
  let f := pathTurnSymbol R L t
  let A := M.bounded f
  let B := M.bounded (star f)
  let F := pathTurnBlock U A
  let G := pathTurnBlock U B
  let H := pathTurnBlock U (B * A)
  have hF : IsBoundedBorel f := pathTurnSymbol_borel R L t
  have hG : IsBoundedBorel (star f) := bbStar hF
  have hFs := pathCollar_support M hF (pathTurnSymbol_off R L t)
  have hGs := pathCollar_support M hG (fun y hy => by
    change star (pathTurnSymbol R L t y) = _
    rw [pathTurnSymbol_off R L t y hy, star_zero])
  have hAdj (i j : Fin 2) : star (F i j) = G j i := by
    have hBA : star A = B := boundedAdj M hF
    simp only [F, G, pathTurnBlock, star_mul, ← ContinuousLinearMap.star_eq_adjoint,
      star_star, hBA, mul_assoc]
  have hGF (i j k p : Fin 2) : G i j * F k p = if j = k then H i p else 0 :=
    pathTurnBlock_mul hL side B A hGs.2 hFs.1 i j k p
  have hComm : A * B = B * A := by
    apply ContinuousLinearMap.ext
    intro v
    exact (boundedMul M hF hG v).trans
      ((congrArg (fun g => M.bounded g v) (mul_comm f (star f))).trans (boundedMul M hG hF v).symm)
  have hFG (i j k p : Fin 2) : F i j * G k p = if j = k then H i p else 0 := by
    have h := pathTurnBlock_mul (w := w) (R := R) hL side A B hFs.2 hGs.1 i j k p
    dsimp only at h
    rw [hComm] at h
    exact h
  have hZ (i j : Fin 2) : F i j + G i j + H i j + H i j = 0 := by
    change U i * A * (U j).adjoint + U i * B * (U j).adjoint +
      U i * (B * A) * (U j).adjoint + U i * (B * A) * (U j).adjoint = 0
    calc
      _ = U i * (A + B + B * A + B * A) * (U j).adjoint := by noncomm_ring
      _ = _ := by rw [pathTurn_operator_identity M R L t, mul_zero, zero_mul]
  have hT (a i : Fin 2) : T a i =
      if a = i then 1 + (if a = 0 then F 1 1 else F 0 0) else -F i a := pathTurn_entry t side a i
  fin_cases i <;> fin_cases j <;> constructor <;>
    simp [Fin.sum_univ_two, hT, ← ContinuousLinearMap.star_eq_adjoint, star_add, star_neg,
      hAdj, add_mul, mul_add, hGF, hFG]
  · linear_combination (norm := abel) hZ 1 1
  · linear_combination (norm := abel) hZ 1 1
  · linear_combination (norm := abel) -hZ 1 0
  · linear_combination (norm := abel) -hZ 1 0
  · linear_combination (norm := abel) -hZ 0 1
  · linear_combination (norm := abel) -hZ 0 1
  · linear_combination (norm := abel) hZ 0 0
  · linear_combination (norm := abel) hZ 0 0

/-- The matrix-unit and two-sided fractional-turn identities for the
original path gates on the actual physical field. -/
theorem pathGates (hL : 0 < L) : gates w R L := by
  intro side
  exact ⟨pathStripUnits hL side, fun t _ i j => pathTurn_unitary hL t side i j⟩

end QG.Scalar.Laboratory
