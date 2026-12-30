import QG.Scalar.Laboratory.Paths.PathStripGates

/-! Exact writer-side endpoint on the original stored blank. -/

noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory
open ScalarModel hiding scaled
open ScalarModel.Paths Boson Recognition Witness
open private pathCollar pathCollar_measurable pathCollar_compressed_move pathTurnSymbol
  pathTurnSymbol_borel pathTurnSymbol_off pathCollar_support pathTurnBlock pathTurn_entry from QG.Scalar.Laboratory.Paths.PathStripGates
open private left_mul bounded_constant_on_strip strip_near strip_measurable leg leg_eq
  leg_pair_zero scaled scaled_mul shiftedBlank shifted_strip leg_shift load_product
  from QG.Scalar.Laboratory.Paths.PathExport
open private adjoint_unitary_mul from QG.Scalar.Laboratory.Paths.PathChannels

variable {c : Constants} {x : Realized c} {l : Layout} {r L : ℝ}
  {w : Field x} {R : Reset l r c}

private theorem pathTurn_on_zero_strip (s : Canonical.Paths.Stored w R L) (hL : 8 < L)
    (side : Bool) (a i : Fin 2) {u : s.H.E}
    (hu : s.J.left.pull ((pathMeter w R L side).P (PathExport.strip L 0)) u = u) :
    s.J.left.pull (turn w R L 1 side a i) u =
      if a = 0 then s.J.left.pull (moveTo w l r L side i) u else 0 := by
  let M := pathMeter w R L side
  let P := M.P (pathCollar L)
  let U := moveTo w l r L side
  let f := pathTurnSymbol R L 1
  let A := M.bounded f
  let F := pathTurnBlock U A
  have hU₀ : U 0 = 1 := by simp [U, moveTo]
  have hf : IsBoundedBorel f := pathTurnSymbol_borel R L 1
  have hA : s.J.left.pull A u = -u := by
    have h := bounded_constant_on_strip s M (strip_measurable L 0) hf
      (d := -1) (fun y hy => ?_) hu
    · simpa only [neg_one_smul] using h
    have hNear : |y / L| ≤ 1 / 8 := by simpa using strip_near hL hy
    have hPi : cis (-Real.pi) = -1 := by
      rw [cis, Complex.ofReal_neg, mul_neg, Complex.exp_neg, mul_comm Complex.I, Complex.exp_pi_mul_I]
      norm_num
    change (cis (-2 * (1 : ℝ) * R.α (y / L)) - 1) / 2 = -1
    rw [(R.collar.2 _).2.1 hNear,
      show -2 * (1 : ℝ) * (Real.pi / 2) = -Real.pi by ring, hPi]
    norm_num
  have hP : s.J.left.pull P u = u := by
    change s.J.left.pull (M.P (pathCollar L)) u = u
    rw [← boundedInd M (pathCollar_measurable L)]
    have h := bounded_constant_on_strip s M (strip_measurable L 0) (indBB (pathCollar_measurable L))
      (d := 1) (fun y hy => ?_) hu
    · simpa only [one_smul] using h
    have hNear : |y / L| ≤ 1 / 8 := by simpa using strip_near hL hy
    have hy' : y ∈ pathCollar L := hNear.trans_lt (by norm_num)
    simp [ind, hy']
  have hRight : A * P = A :=
    (pathCollar_support (L := L) M hf (pathTurnSymbol_off R L 1)).2
  have hCross : P * (U 1).adjoint * P = 0 := by
    have h := pathCollar_compressed_move (w := w) (R := R) (by linarith : 0 < L) side 1 0
    change P * (U 1).adjoint * U 0 * P = (if (1 : Fin 2) = 0 then P else 0) at h
    rw [hU₀, mul_one, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] at h
    exact h
  have hZero : A * (U 1).adjoint * P = 0 := calc
    _ = A * P * (U 1).adjoint * P := by rw [hRight]
    _ = A * (P * (U 1).adjoint * P) := by noncomm_ring
    _ = _ := by rw [hCross, mul_zero]
  have hF1 (j : Fin 2) : s.J.left.pull (F j 1) u = 0 := calc
    _ = s.J.left.pull (F j 1 * P) u := by rw [left_mul, mul_apply_eq_comp, hP]
    _ = s.J.left.pull (U j * (A * (U 1).adjoint * P)) u := by congr 2
    _ = 0 := by rw [hZero, mul_zero, map_zero, zero_apply]
  have hF0 (j : Fin 2) : s.J.left.pull (F j 0) u = -s.J.left.pull (U j) u := by
    change s.J.left.pull (U j * A * (U 0).adjoint) u = _
    rw [hU₀, show (1 : Op x.H).adjoint = 1 from ContinuousLinearMap.adjoint_id,
      mul_one, left_mul, mul_apply_eq_comp, hA, map_neg]
  have hT := pathTurn_entry (w := w) (R := R) (L := L) 1 side a i
  change turn w R L 1 side a i =
    if a = i then 1 + (if a = 0 then F 1 1 else F 0 0) else -F i a at hT
  change s.J.left.pull (turn w R L 1 side a i) u =
    if a = 0 then s.J.left.pull (U i) u else 0
  rw [hT]
  fin_cases a <;> fin_cases i <;>
    simp [hF0, hF1, hU₀, s.J.left.total, one_apply_eq_self, add_apply, neg_apply]

private theorem moveTo_mul_first (side : Bool) (i : Fin 2) :
    moveTo w l r L side i * leg (l := l) (r := r) w L (side, 0) =
      leg (l := l) (r := r) w L (side, i) := by
  fin_cases i
  · simp [moveTo]
  · change moveTo w l r L side 1 * leg (l := l) (r := r) w L (side, 0) =
      leg (l := l) (r := r) w L (side, 1)
    rw [moveTo, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    change leg (l := l) (r := r) w L (side, 1) * (leg (l := l) (r := r) w L (side, 0)).adjoint *
      leg (l := l) (r := r) w L (side, 0) = _
    rw [mul_assoc]
    have h := adjoint_unitary_mul (pathOp (l := l) (r := r) w L 1 (side, 0))
    change (leg (l := l) (r := r) w L (side, 0)).adjoint *
      leg (l := l) (r := r) w L (side, 0) = 1 at h
    rw [h, mul_one]

private theorem load_false_first (hL : 0 < L) (i : Path) :
    unitaryOp (load w l r L 0 i) =
      leg (l := l) (r := r) w L (false, i.1) * leg (l := l) (r := r) w L (true, i.2) := by
  rw [load_product hL]
  simp only [leg_eq]
  rw [scaled_mul hL, scaled_mul hL,
    leg_pair_zero, leg_pair_zero, add_comm (L • legLoad l r (true, i.2))]

private theorem load_first_strips (s : Canonical.Paths.Stored w R L) (hL : 0 < L) (i : Path) (n : ℕ) :
    let v := s.J.left.pull (unitaryOp (load w l r L 0 i)) (s.blank.vec n)
    s.J.left.pull ((pathMeter w R L false).P (PathExport.strip L i.1)) v = v := by
  intro v
  have hz : PathOrthogonality.translation R (L • jointLoad l r i) (false, 1) = L * (i.1.val : ℝ) := by
    have hlegs : jointLoad l r i = legLoad l r (false, i.1) + legLoad l r (true, i.2) := by
      simp [jointLoad, legLoad, momentumPulse, smul_add]
    rw [hlegs, smul_add]
    change sigma ((L • legLoad l r (false, i.1)) + (L • legLoad l r (true, i.2))) (R.q (false, 1)) /
      c.hbar = _
    rw [QG.ScalarModel.sigmaAdd, add_div]
    change PathOrthogonality.translation R (L • legLoad l r (false, i.1)) (false, 1) +
      PathOrthogonality.translation R (L • legLoad l r (true, i.2)) (false, 1) = _
    rw [leg_shift, leg_shift]
    rcases i with ⟨i, j⟩
    fin_cases i <;> simp
  have hh := shifted_strip s hL false (L • jointLoad l r i) i.1 hz n
  have he : unitaryOp (load w l r L 0 i) = unitaryOp (w.W (scaled c L (L • jointLoad l r i))) := by
    simp [load, scaled, show momentumPulse 0 = (0 : Label) from rfl]
  simpa only [shiftedBlank, ← he] using hh

/-- The original encoding at the full turn transfers the two input labels
to the exact noiseless load, returns both logical controls to zero, and
annihilates every other output column on the same stored blank. -/
theorem pathEncoding_endpoint (s : Canonical.Paths.Stored w R L) (hL : 8 < L)
    (i a : Path) (n : ℕ) :
    Canonical.Paths.encoding s 1 i a (s.blank.vec n) =
      if a = (0, 0) then s.J.left.pull (unitaryOp (load w l r L 0 i)) (s.blank.vec n) else 0 := by
  let u := s.blank.vec n
  let first := s.J.left.pull (unitaryOp (load w l r L 0 (0, 0))) u
  let mid := s.J.left.pull (unitaryOp (load w l r L 0 (0, i.2))) u
  have hPos : 0 < L := by linarith
  have hFirst : s.J.left.pull ((pathMeter w R L true).P (PathExport.strip L 0)) first = first :=
    (PathExport.strips_of_reset s hPos (0, 0) n).1
  have hMid : s.J.left.pull ((pathMeter w R L false).P (PathExport.strip L 0)) mid = mid :=
    load_first_strips s hPos (0, i.2) n
  have hMoveT : s.J.left.pull (moveTo w l r L true i.2) first = mid := by
    change s.J.left.pull (moveTo w l r L true i.2)
      (s.J.left.pull (unitaryOp (load w l r L 0 (0, 0))) u) =
      s.J.left.pull (unitaryOp (load w l r L 0 (0, i.2))) u
    rw [← mul_apply_eq_comp, ← left_mul, load_product hPos (0, 0), ← mul_assoc, moveTo_mul_first,
      load_product hPos (0, i.2)]
  have hMoveF : s.J.left.pull (moveTo w l r L false i.1) mid =
      s.J.left.pull (unitaryOp (load w l r L 0 i)) u := by
    change s.J.left.pull (moveTo w l r L false i.1)
      (s.J.left.pull (unitaryOp (load w l r L 0 (0, i.2))) u) = _
    rw [← mul_apply_eq_comp, ← left_mul, load_false_first hPos (0, i.2), ← mul_assoc,
      moveTo_mul_first, load_false_first hPos i]
  change s.J.left.pull (turn w R L 1 false a.1 i.1 * turn w R L 1 true a.2 i.2 *
      leg (l := l) (r := r) w L (false, 0) * leg (l := l) (r := r) w L (true, 0)) u = _
  rw [mul_assoc (turn w R L 1 false a.1 i.1 * turn w R L 1 true a.2 i.2),
    ← load_false_first hPos (0, 0), mul_assoc, left_mul, left_mul, mul_apply_eq_comp, mul_apply_eq_comp]
  change s.J.left.pull (turn w R L 1 false a.1 i.1)
    (s.J.left.pull (turn w R L 1 true a.2 i.2) first) = _
  rw [pathTurn_on_zero_strip s hL true a.2 i.2 hFirst, hMoveT]
  by_cases ht : a.2 = 0
  · rw [ite_eq_left ht, pathTurn_on_zero_strip s hL false a.1 i.1 hMid, hMoveF]
    have he : a = (0, 0) ↔ a.1 = 0 := ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h ht⟩
    by_cases hf : a.1 = 0
    · rw [ite_eq_left hf, ite_eq_left (he.mpr hf)]
    · rw [ite_eq_right hf, ite_eq_right (fun ha => hf (he.mp ha))]
  · rw [ite_eq_right ht, map_zero, ite_eq_right (fun h => ht (congrArg Prod.snd h))]

end QG.Scalar.Laboratory
